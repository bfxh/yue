//! `yue` 命令行：内容哈希、WAV 信息、正弦渲染、重采样、链路诊断演示、本地 CAS。

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::io::Read;
use std::process::ExitCode;

use yue_bank::{
    hex, parse_hex, HttpRemote, LocalStore, Manifest, ManifestSignature, RemoteStore, Sha256,
};
use yue_codec::{read_wav, write_wav, Wav};
use yue_core::UnknownReason;
use yue_doctor::{diagnose, explain, Hop};
use yue_resample::{
    design_certificate, ContinuousCertificate, DesignCertificate, DesignError, DesignSpec,
    ResampleError, ResampleQuality, Resampler, ResponseAudit, SpecCheck, StopbandSpec,
    MAX_AUDIT_GRID, MAX_HALF_LEN,
};

fn usage() -> ExitCode {
    eprintln!(
        "yue 0.1.0\n\
         usage:\n  \
         yue hash <file>\n  \
         yue info <file.wav>\n  \
         yue render <out.wav> [--rate N] [--freq HZ] [--secs S] [--amp A]\n  \
         yue resample <in.wav> <out.wav> --rate N [--quality draft|standard|high|ultra] [--half-len N]\n  \
         yue design --up N --down N --pass CYC --ripple R [--complex R] [--stop CYC --stop-gain G] [--grid N] [--half-len N | --min-half-len] [--require-verified] [--explain-verified] [--suggest-verified]\n  \
         yue doctor\n  \
         yue store put <root> <file>\n  \
         yue store get <root> <hash> <out>\n  \
         yue store check <root>\n  \
         yue store verify <root> <manifest>\n  \
         yue sign <manifest> <key-id> <key-file> <sig-out>\n  \
         yue verify-signature <manifest> <sig-file> <key-file>\n  \
         yue remote push <root> <url> <manifest>\n  \
         yue remote pull <root> <url> <manifest>\n  \
         yue remote check <url> <manifest>\n  \
         yue phys render <manifest.json> <events.jsonl> <out.wav>\n  \
         yue phys compare <ref.wav> <cand.wav> [--delay-ref N] [--delay-cand N]\n"
    );
    ExitCode::from(2)
}

/// CLI 整文件读入的默认上限（256 MiB），与 `yue-codec::MAX_WAV_BYTES` 一致。
const MAX_CLI_INPUT_BYTES: u64 = 256 * 1024 * 1024;

fn size_limit_error(limit: u64) -> String {
    format!("file exceeds size limit of {limit} bytes")
}

fn check_regular_file(path: &str, limit: u64) -> Result<u64, String> {
    // 先检查路径元数据再 open：Unix 上直接 open FIFO 会阻塞到有写端。
    let meta = fs::metadata(path).map_err(|e| e.to_string())?;
    if !meta.is_file() {
        return Err("not a regular file".to_string());
    }
    if meta.len() > limit {
        return Err(size_limit_error(limit));
    }
    Ok(meta.len())
}

fn read_file_limited(path: &str, limit: u64) -> Result<Vec<u8>, String> {
    check_regular_file(path, limit)?;
    let file = fs::File::open(path).map_err(|e| e.to_string())?;
    let meta = file.metadata().map_err(|e| e.to_string())?;
    if !meta.is_file() {
        return Err("not a regular file".to_string());
    }
    if meta.len() > limit {
        return Err(size_limit_error(limit));
    }
    let initial = usize::try_from(meta.len()).map_err(|_| size_limit_error(limit))?;
    let mut bytes = Vec::new();
    bytes
        .try_reserve_exact(initial)
        .map_err(|_| "out of memory".to_string())?;
    let mut limited = file.take(limit + 1);
    let mut chunk = [0u8; 64 * 1024];
    loop {
        let n = limited.read(&mut chunk).map_err(|e| e.to_string())?;
        if n == 0 {
            break;
        }
        if bytes.len() as u64 + n as u64 > limit {
            return Err(size_limit_error(limit));
        }
        bytes
            .try_reserve(n)
            .map_err(|_| "out of memory".to_string())?;
        bytes.extend_from_slice(&chunk[..n]);
    }
    Ok(bytes)
}

fn read_text_limited(path: &str) -> Result<String, String> {
    let bytes = read_file_limited(path, MAX_CLI_INPUT_BYTES)?;
    String::from_utf8(bytes).map_err(|_| "file is not valid UTF-8".to_string())
}

fn cmd_hash(path: &str) -> ExitCode {
    let result = (|| -> Result<[u8; 32], String> {
        check_regular_file(path, u64::MAX)?;
        let mut file = fs::File::open(path).map_err(|e| e.to_string())?;
        let meta = file.metadata().map_err(|e| e.to_string())?;
        if !meta.is_file() {
            return Err("not a regular file".to_string());
        }
        let mut hasher = Sha256::new();
        let mut buf = [0u8; 64 * 1024];
        loop {
            let n = file.read(&mut buf).map_err(|e| e.to_string())?;
            if n == 0 {
                break;
            }
            hasher.update(&buf[..n]);
        }
        Ok(hasher.finalize())
    })();
    match result {
        Ok(digest) => {
            println!("{}", hex(&digest));
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("yue: {e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_info(path: &str) -> ExitCode {
    match read_wav(path) {
        Ok(w) => {
            println!(
                "rate={} channels={} frames={} secs={:.3}",
                w.sample_rate,
                w.channels,
                w.frames(),
                w.duration_secs()
            );
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("yue: {e}");
            ExitCode::FAILURE
        }
    }
}

fn flag(args: &[String], name: &str) -> Option<String> {
    args.iter()
        .position(|a| a == name)
        .and_then(|i| args.get(i + 1))
        .cloned()
}

fn cmd_render(path: &str, args: &[String]) -> ExitCode {
    let rate = flag(args, "--rate")
        .and_then(|s| s.parse::<u32>().ok())
        .unwrap_or(48_000);
    let freq = flag(args, "--freq")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(440.0);
    let secs = flag(args, "--secs")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(1.0);
    let amp = flag(args, "--amp")
        .and_then(|s| s.parse::<f64>().ok())
        .unwrap_or(0.5)
        .clamp(0.0, 1.0);

    if rate == 0 {
        eprintln!("yue: rate must be greater than zero");
        return ExitCode::FAILURE;
    }
    let frames_f = f64::from(rate) * secs;
    if !frames_f.is_finite() || frames_f < 0.0 {
        eprintln!("yue: render duration must be finite and non-negative");
        return ExitCode::FAILURE;
    }
    let frames_rounded = frames_f.round();
    if frames_rounded > 10_000_000.0 {
        eprintln!("yue: render too large (limit 10000000 frames)");
        return ExitCode::FAILURE;
    }
    let frames = frames_rounded as usize;
    let mut samples = Vec::with_capacity(frames);
    for i in 0..frames {
        let t = i as f64 / f64::from(rate);
        let v = (std::f64::consts::TAU * freq * t).sin() * amp;
        samples.push((v * 32767.0).round() as i16);
    }
    let wav = Wav {
        sample_rate: rate,
        channels: 1,
        samples,
    };
    match write_wav(path, &wav) {
        Ok(()) => {
            println!("wrote {path} frames={}", wav.frames());
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("yue: {e}");
            ExitCode::FAILURE
        }
    }
}

const RESAMPLE_CHUNK_FRAMES: usize = 4096;

struct ResampleArgs {
    rate: u32,
    quality: ResampleQuality,
    half_len: Option<usize>,
}

fn parse_resample_args(args: &[String]) -> Result<ResampleArgs, String> {
    let mut rate = None;
    let mut quality = None;
    let mut half_len = None;
    let mut i = 0;
    while i < args.len() {
        let name = args[i].as_str();
        if !matches!(name, "--rate" | "--quality" | "--half-len") {
            return Err(format!("unknown option: {name}"));
        }
        let value = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {name}"))?;
        match name {
            "--rate" => {
                if rate.is_some() {
                    return Err("duplicate --rate".to_string());
                }
                let parsed = value
                    .parse::<u32>()
                    .map_err(|_| "invalid --rate".to_string())?;
                if parsed == 0 {
                    return Err("rate must be greater than zero".to_string());
                }
                rate = Some(parsed);
            }
            "--quality" => {
                if quality.is_some() {
                    return Err("duplicate --quality".to_string());
                }
                let parsed = ResampleQuality::parse(value)
                    .ok_or_else(|| format!("unknown quality: {value}"))?;
                quality = Some(parsed);
            }
            "--half-len" => {
                if half_len.is_some() {
                    return Err("duplicate --half-len".to_string());
                }
                let parsed = value
                    .parse::<usize>()
                    .map_err(|_| "invalid --half-len".to_string())?;
                if parsed == 0 || parsed > MAX_HALF_LEN {
                    return Err(format!("half-len must be in 1..={MAX_HALF_LEN}"));
                }
                half_len = Some(parsed);
            }
            _ => unreachable!(),
        }
        i += 2;
    }
    if quality.is_some() && half_len.is_some() {
        return Err("use either --quality or --half-len, not both".to_string());
    }
    let rate = rate.ok_or_else(|| "missing --rate".to_string())?;
    Ok(ResampleArgs {
        rate,
        quality: quality.unwrap_or(ResampleQuality::Standard),
        half_len,
    })
}

fn pcm16_to_q31(x: i16) -> i32 {
    i32::from(x) << 15
}

fn q31_to_pcm16(x: i32) -> i16 {
    ((i64::from(x) + 16_384) >> 15).clamp(-32_768, 32_767) as i16
}

fn resample_wav(wav: &Wav, opts: &ResampleArgs) -> Result<(Wav, usize, usize), String> {
    let channels = usize::from(wav.channels);
    let frames = wav.frames();
    if channels == 0 || wav.samples.len() != frames * channels {
        return Err("ragged WAV sample buffer".to_string());
    }
    if wav.sample_rate == 0 {
        return Err("input sample rate must be greater than zero".to_string());
    }
    let make = || -> Result<Resampler, ResampleError> { make_resampler(opts, wav.sample_rate) };
    let mut resamplers = Vec::new();
    resamplers
        .try_reserve_exact(channels)
        .map_err(|_| "out of memory".to_string())?;
    for _ in 0..channels {
        resamplers.push(make().map_err(|e| e.to_string())?);
    }
    let up = resamplers[0].up();
    let down = resamplers[0].down();
    let out_frames_u128 = (frames as u128 * u128::from(up)).div_ceil(u128::from(down));
    let out_frames =
        usize::try_from(out_frames_u128).map_err(|_| "output is too large".to_string())?;
    let out_sample_count = out_frames
        .checked_mul(channels)
        .ok_or_else(|| "output is too large".to_string())?;
    let mut out_samples = Vec::new();
    out_samples
        .try_reserve_exact(out_sample_count)
        .map_err(|_| "out of memory".to_string())?;
    out_samples.resize(out_sample_count, 0i16);

    let max_chunk_frames = RESAMPLE_CHUNK_FRAMES.min(frames);
    let out_capacity = if max_chunk_frames == 0 {
        0
    } else {
        let cap = (max_chunk_frames as u128 * u128::from(up)).div_ceil(u128::from(down)) + 1;
        usize::try_from(cap).map_err(|_| "output is too large".to_string())?
    };
    let mut in_q = Vec::new();
    in_q.try_reserve_exact(max_chunk_frames)
        .map_err(|_| "out of memory".to_string())?;
    in_q.resize(max_chunk_frames, 0i32);
    let mut out_q = Vec::new();
    out_q
        .try_reserve_exact(out_capacity)
        .map_err(|_| "out of memory".to_string())?;
    out_q.resize(out_capacity, 0i32);

    let mut produced = Vec::new();
    produced
        .try_reserve_exact(channels)
        .map_err(|_| "out of memory".to_string())?;
    produced.resize(channels, 0usize);
    let mut frame_start = 0usize;
    while frame_start < frames {
        let len = RESAMPLE_CHUNK_FRAMES.min(frames - frame_start);
        for (c, resampler) in resamplers.iter_mut().enumerate() {
            for (i, slot) in in_q[..len].iter_mut().enumerate() {
                let src = (frame_start + i) * channels + c;
                *slot = pcm16_to_q31(wav.samples[src]);
            }
            let capacity = resampler.output_capacity(len).map_err(|e| e.to_string())?;
            if capacity > out_q.len() {
                return Err("internal resample buffer bound exceeded".to_string());
            }
            let written = resampler
                .process_into(&in_q[..len], &mut out_q[..capacity])
                .map_err(|e| e.to_string())?;
            if written != capacity {
                return Err("internal resampler capacity mismatch".to_string());
            }
            let next = produced[c]
                .checked_add(written)
                .ok_or_else(|| "output index overflow".to_string())?;
            for (k, &sample) in out_q[..written].iter().enumerate() {
                let dst = (produced[c] + k) * channels + c;
                out_samples[dst] = q31_to_pcm16(sample);
            }
            produced[c] = next;
        }
        frame_start += len;
    }
    for (c, resampler) in resamplers.iter_mut().enumerate() {
        let remaining = out_frames
            .checked_sub(produced[c])
            .ok_or_else(|| "internal output length mismatch".to_string())?;
        let mut tail = Vec::new();
        tail.try_reserve_exact(remaining)
            .map_err(|_| "out of memory".to_string())?;
        tail.resize(remaining, 0i32);
        let written = resampler.flush_into(&mut tail).map_err(|e| e.to_string())?;
        if written != remaining {
            return Err("internal flush length mismatch".to_string());
        }
        for (k, &sample) in tail[..written].iter().enumerate() {
            let dst = (produced[c] + k) * channels + c;
            out_samples[dst] = q31_to_pcm16(sample);
        }
    }
    let half_len = resamplers[0].half_len();
    let taps = resamplers[0].taps();
    Ok((
        Wav {
            sample_rate: opts.rate,
            channels: wav.channels,
            samples: out_samples,
        },
        half_len,
        taps,
    ))
}

fn describe_certificate(cert: &DesignCertificate, input_rate: u32) -> String {
    let mut text = format!(
        "certified: {}; passband 0..{:.0} Hz ripple<={} complex<={}",
        cert.name,
        cert.passband_high_hz(input_rate),
        cert.passband_ripple_bound,
        cert.passband_complex_error_bound
    );
    if let Some(derivative) = cert.passband_derivative_bound {
        text.push_str(&format!(" derivative<={derivative}"));
    }
    if let Some(stopband) = cert.guarded_stopband {
        let low = stopband.low_cycles_per_sample.scaled(input_rate);
        let high = stopband.high_cycles_per_sample.scaled(input_rate);
        text.push_str(&format!(
            "; guarded stopband {low:.0}..{high:.0} Hz amp<={}",
            stopband.amplitude_bound
        ));
    }
    text
}

fn describe_continuous_certificate_cycles(cert: &ContinuousCertificate) -> String {
    let mut text = format!(
        "verified: continuous {}/{} passband 0..{} cycles/sample ripple<={} complex<={} derivative<={}",
        cert.up,
        cert.down,
        cert.passband_high_cycles_per_sample,
        cert.passband_ripple_bound,
        cert.passband_complex_error_bound,
        cert.passband_derivative_bound,
    );
    if let Some(stopband) = cert.stopband {
        text.push_str(&format!(
            "; guarded stopband {}..{} cycles/sample amp<={}",
            stopband.low_cycles_per_sample,
            stopband.high_cycles_per_sample,
            stopband.amplitude_bound
        ));
    }
    text
}

fn describe_continuous_certificate(cert: &ContinuousCertificate, input_rate: u32) -> String {
    let mut text = format!(
        "verified: continuous {}/{} passband 0..{:.0} Hz ({}) ripple<={} complex<={} derivative<={}",
        cert.up,
        cert.down,
        cert.passband_high_hz(input_rate),
        cert.passband_high_cycles_per_sample,
        cert.passband_ripple_bound,
        cert.passband_complex_error_bound,
        cert.passband_derivative_bound,
    );
    if let Some(stopband) = cert.stopband {
        let low = stopband.low_cycles_per_sample.scaled(input_rate);
        let high = stopband.high_cycles_per_sample.scaled(input_rate);
        text.push_str(&format!(
            "; guarded stopband {low:.0}..{high:.0} Hz ({}..{}) amp<={}",
            stopband.low_cycles_per_sample,
            stopband.high_cycles_per_sample,
            stopband.amplitude_bound
        ));
    }
    text
}

fn make_resampler(opts: &ResampleArgs, source_rate: u32) -> Result<Resampler, ResampleError> {
    if let Some(half_len) = opts.half_len {
        Resampler::with_half_len(opts.rate, source_rate, half_len)
    } else {
        Resampler::with_quality(opts.rate, source_rate, opts.quality)
    }
}

fn cmd_resample(input: &str, output: &str, args: &[String]) -> ExitCode {
    let result = (|| -> Result<String, String> {
        let opts = parse_resample_args(args)?;
        let wav = read_wav(input).map_err(|e| e.to_string())?;
        let (out, half_len, taps) = resample_wav(&wav, &opts)?;
        write_wav(output, &out).map_err(|e| e.to_string())?;
        let mode = if opts.half_len.is_some() {
            "custom"
        } else {
            opts.quality.as_str()
        };
        let mut message = format!(
            "wrote {output} rate={} channels={} frames={} half_len={half_len} taps={taps} quality={mode}",
            out.sample_rate,
            out.channels,
            out.frames()
        );
        if let Some(cert) = design_certificate(out.sample_rate, wav.sample_rate, half_len) {
            message.push('\n');
            message.push_str(&describe_certificate(cert, wav.sample_rate));
            let passband = cert.passband_high_cycles_per_sample.value();
            let stopband = cert
                .guarded_stopband
                .map(|band| band.low_cycles_per_sample.value());
            let resampler = make_resampler(&opts, wav.sample_rate).map_err(|e| e.to_string())?;
            match resampler
                .continuous_certificate(passband, stopband)
                .map_err(|e| e.to_string())?
            {
                Some(continuous) => {
                    message.push('\n');
                    message.push_str(&describe_continuous_certificate(
                        &continuous,
                        wav.sample_rate,
                    ));
                }
                None => {
                    message.push_str(
                        "\naudited: generic continuous certificate unavailable (static certificate above remains valid)",
                    );
                }
            }
        }
        Ok(message)
    })();
    match result {
        Ok(message) => {
            println!("{message}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("yue: {e}");
            ExitCode::FAILURE
        }
    }
}

const DESIGN_DEFAULT_GRID: usize = 128;

struct DesignArgs {
    spec: DesignSpec,
    half_len: Option<usize>,
    min_half_len: bool,
    require_verified: bool,
    explain_verified: bool,
    suggest_verified: bool,
}

fn parse_design_args(args: &[String]) -> Result<DesignArgs, String> {
    let mut up = None;
    let mut down = None;
    let mut pass = None;
    let mut ripple = None;
    let mut complex = None;
    let mut stop = None;
    let mut stop_gain = None;
    let mut grid = None;
    let mut half_len = None;
    let mut min_half_len = false;
    let mut require_verified = false;
    let mut explain_verified = false;
    let mut suggest_verified = false;
    let mut i = 0;
    while i < args.len() {
        let name = args[i].as_str();
        if matches!(
            name,
            "--require-verified" | "--explain-verified" | "--suggest-verified" | "--min-half-len"
        ) {
            let slot = match name {
                "--require-verified" => &mut require_verified,
                "--explain-verified" => &mut explain_verified,
                "--suggest-verified" => &mut suggest_verified,
                _ => &mut min_half_len,
            };
            if *slot {
                return Err(format!("duplicate {name}"));
            }
            *slot = true;
            i += 1;
            continue;
        }
        if !matches!(
            name,
            "--up"
                | "--down"
                | "--pass"
                | "--ripple"
                | "--complex"
                | "--stop"
                | "--stop-gain"
                | "--grid"
                | "--half-len"
        ) {
            return Err(format!("unknown option: {name}"));
        }
        let value = args
            .get(i + 1)
            .ok_or_else(|| format!("missing value for {name}"))?;
        match name {
            "--up" => {
                if up.is_some() {
                    return Err("duplicate --up".to_string());
                }
                let parsed = value
                    .parse::<u32>()
                    .map_err(|_| "invalid --up".to_string())?;
                if parsed == 0 {
                    return Err("up must be greater than zero".to_string());
                }
                up = Some(parsed);
            }
            "--down" => {
                if down.is_some() {
                    return Err("duplicate --down".to_string());
                }
                let parsed = value
                    .parse::<u32>()
                    .map_err(|_| "invalid --down".to_string())?;
                if parsed == 0 {
                    return Err("down must be greater than zero".to_string());
                }
                down = Some(parsed);
            }
            "--pass" | "--ripple" | "--complex" | "--stop" | "--stop-gain" => {
                let slot = match name {
                    "--pass" => &mut pass,
                    "--ripple" => &mut ripple,
                    "--complex" => &mut complex,
                    "--stop" => &mut stop,
                    _ => &mut stop_gain,
                };
                if slot.is_some() {
                    return Err(format!("duplicate {name}"));
                }
                let parsed = value
                    .parse::<f64>()
                    .map_err(|_| format!("invalid {name}"))?;
                if !parsed.is_finite() {
                    return Err(format!("{name} must be finite"));
                }
                *slot = Some(parsed);
            }
            "--grid" => {
                if grid.is_some() {
                    return Err("duplicate --grid".to_string());
                }
                let parsed = value
                    .parse::<usize>()
                    .map_err(|_| "invalid --grid".to_string())?;
                if !(2..=MAX_AUDIT_GRID).contains(&parsed) {
                    return Err(format!("grid must be in 2..={MAX_AUDIT_GRID}"));
                }
                grid = Some(parsed);
            }
            "--half-len" => {
                if half_len.is_some() {
                    return Err("duplicate --half-len".to_string());
                }
                let parsed = value
                    .parse::<usize>()
                    .map_err(|_| "invalid --half-len".to_string())?;
                if !(1..=MAX_HALF_LEN).contains(&parsed) {
                    return Err(format!("half-len must be in 1..={MAX_HALF_LEN}"));
                }
                half_len = Some(parsed);
            }
            _ => unreachable!(),
        }
        i += 2;
    }
    if half_len.is_some() && min_half_len {
        return Err("use either --half-len or --min-half-len, not both".to_string());
    }
    let stopband = match (stop, stop_gain) {
        (Some(cycles_per_sample), Some(max_gain)) => Some(StopbandSpec {
            cycles_per_sample,
            max_gain,
        }),
        (None, None) => None,
        _ => return Err("use --stop and --stop-gain together".to_string()),
    };
    Ok(DesignArgs {
        spec: DesignSpec {
            up: up.ok_or_else(|| "missing --up".to_string())?,
            down: down.ok_or_else(|| "missing --down".to_string())?,
            passband_cycles_per_sample: pass.ok_or_else(|| "missing --pass".to_string())?,
            max_passband_ripple: ripple.ok_or_else(|| "missing --ripple".to_string())?,
            max_passband_complex_error: complex,
            stopband,
            grid_points: grid.unwrap_or(DESIGN_DEFAULT_GRID),
        },
        half_len,
        min_half_len,
        require_verified,
        explain_verified,
        suggest_verified,
    })
}

fn print_diagnosis_line(
    quality: &str,
    half_len: usize,
    accepted: bool,
    certificate: Option<&ContinuousCertificate>,
    check: Option<&SpecCheck>,
) {
    match (certificate, check) {
        (Some(cert), Some(check)) => eprintln!(
            "diagnose quality={quality} half_len={half_len} accepted={accepted} {}/{} passband={} ripple={} complex={} stop={} checks passband={} ripple={} complex={} stopband_band={} stopband_amp={}",
            cert.up,
            cert.down,
            cert.passband_high_cycles_per_sample,
            cert.passband_ripple_bound,
            cert.passband_complex_error_bound,
            cert.stopband.map_or_else(
                || "none".to_string(),
                |band| format!(
                    "{}..{} amp<={}",
                    band.low_cycles_per_sample,
                    band.high_cycles_per_sample,
                    band.amplitude_bound
                )
            ),
            check.passband_covered,
            check.ripple_ok,
            check.complex_ok,
            check.stopband_covered,
            check.stopband_amplitude_ok,
        ),
        _ => eprintln!(
            "diagnose quality={quality} half_len={half_len} accepted={accepted} certificate=none"
        ),
    }
}

fn print_suggested_line(
    quality: &str,
    half_len: usize,
    spec: &DesignSpec,
    certificate: Option<&ContinuousCertificate>,
) {
    let Some(certificate) = certificate else {
        eprintln!("suggest quality={quality} half_len={half_len} certificate=none");
        return;
    };
    let tolerances = certificate.suggested_tolerances();
    let stopband = spec.stopband.map(|requested| StopbandSpec {
        cycles_per_sample: requested.cycles_per_sample,
        max_gain: tolerances.max_stopband_gain.unwrap_or(requested.max_gain),
    });
    let suggested = DesignSpec {
        max_passband_ripple: tolerances.max_passband_ripple,
        max_passband_complex_error: Some(tolerances.max_passband_complex_error),
        stopband,
        ..*spec
    };
    // 向上取整后的 f64 应精确满足证书；若证书/边界组合无法表达则明确报出。
    if !certificate.check_spec(&suggested).all_ok() {
        eprintln!("suggest quality={quality} half_len={half_len} certificate=unrepresentable");
        return;
    }
    let mut line = format!(
        "suggest quality={quality} half_len={half_len} pass={} ripple={} complex={}",
        spec.passband_cycles_per_sample,
        tolerances.max_passband_ripple,
        tolerances.max_passband_complex_error,
    );
    if let (Some(requested), Some(max_gain)) = (spec.stopband, stopband) {
        line.push_str(&format!(
            " stop={} stop_gain={}",
            requested.cycles_per_sample, max_gain.max_gain
        ));
    }
    eprintln!("{line}");
}

fn format_custom_design(
    audit: &ResponseAudit,
    work_samples: usize,
    accepted: bool,
    certificate: Option<&ContinuousCertificate>,
) -> String {
    let static_certificate = audit.certificate.map_or("none", |cert| cert.name);
    let stop_gain = audit
        .stopband_max_gain
        .map_or_else(|| "none".to_string(), |value| format!("{value:.6e}"));
    let stop_db = audit
        .stopband_rejection_db()
        .map_or_else(|| "none".to_string(), |value| format!("{value:.2}"));
    let (status, verification) = if accepted {
        match certificate {
            Some(cert) => ("verified", describe_continuous_certificate_cycles(cert)),
            None => (
                "audited",
                "audited: finite-grid measurements only; no continuous certificate".to_string(),
            ),
        }
    } else if certificate.is_some() {
        (
            "audited",
            "audited: continuous certificate does not satisfy requested limits".to_string(),
        )
    } else {
        (
            "audited",
            "audited: finite-grid measurements only; no continuous certificate".to_string(),
        )
    };
    format!(
        "design up={} down={} quality=custom half_len={} taps={} work={} \
         pass_ripple={:.6e} pass_complex={:.6e} stop_gain={stop_gain} stop_db={stop_db} certificate={static_certificate} status={status}\n{verification}",
        audit.up,
        audit.down,
        audit.half_len,
        audit.taps,
        work_samples,
        audit.passband_max_ripple,
        audit.passband_max_complex_error,
    )
}

fn cmd_design(args: &[String]) -> ExitCode {
    let result = (|| -> Result<String, String> {
        let DesignArgs {
            spec,
            half_len,
            min_half_len,
            require_verified,
            explain_verified,
            suggest_verified,
        } = parse_design_args(args)?;
        if min_half_len {
            let choice = spec.min_verified_half_len().map_err(|e| e.to_string())?;
            let check = choice.continuous_certificate.check_spec(&spec);
            if explain_verified {
                print_diagnosis_line(
                    "custom",
                    choice.half_len,
                    true,
                    Some(&choice.continuous_certificate),
                    Some(&check),
                );
                eprintln!("diagnose accepted=true attempts=1");
            }
            if suggest_verified {
                print_suggested_line(
                    "custom",
                    choice.half_len,
                    &spec,
                    Some(&choice.continuous_certificate),
                );
            }
            return Ok(format_custom_design(
                &choice.audit,
                choice.work_samples,
                true,
                Some(&choice.continuous_certificate),
            ));
        }
        if let Some(half_len) = half_len {
            let resampler = Resampler::with_half_len(spec.up, spec.down, half_len)
                .map_err(|e| e.to_string())?;
            let verification = resampler.verify_spec(&spec).map_err(|e| e.to_string())?;
            if explain_verified {
                print_diagnosis_line(
                    "custom",
                    half_len,
                    verification.accepted(),
                    verification.certificate.as_ref(),
                    verification.check.as_ref(),
                );
                eprintln!("diagnose accepted={} attempts=1", verification.accepted());
            }
            if suggest_verified {
                print_suggested_line("custom", half_len, &spec, verification.certificate.as_ref());
            }
            if require_verified && !verification.accepted() {
                return Err(DesignError::NoCertifiedCustomDesign.to_string());
            }
            let audit = resampler
                .audit(
                    spec.passband_cycles_per_sample,
                    spec.stopband.map(|stop| stop.cycles_per_sample),
                    spec.grid_points,
                )
                .map_err(|e| e.to_string())?;
            return Ok(format_custom_design(
                &audit,
                resampler.work_samples(),
                verification.accepted(),
                verification.certificate.as_ref(),
            ));
        }
        if explain_verified || suggest_verified {
            let diagnosis = spec.diagnose_verified().map_err(|e| e.to_string())?;
            for attempt in &diagnosis.attempts {
                if explain_verified {
                    print_diagnosis_line(
                        attempt.quality.as_str(),
                        attempt.half_len,
                        attempt.accepted(),
                        attempt.certificate.as_ref(),
                        attempt.check.as_ref(),
                    );
                }
                if suggest_verified {
                    print_suggested_line(
                        attempt.quality.as_str(),
                        attempt.half_len,
                        &spec,
                        attempt.certificate.as_ref(),
                    );
                }
            }
            if explain_verified {
                eprintln!(
                    "diagnose accepted={} attempts={}",
                    diagnosis.accepted,
                    diagnosis.attempts.len()
                );
            }
        }
        let choice = if require_verified {
            spec.design_verified()
        } else {
            spec.design()
        }
        .map_err(|e| e.to_string())?;
        let audit = choice.audit;
        let certificate = audit.certificate.map_or("none", |cert| cert.name);
        let stop_gain = audit
            .stopband_max_gain
            .map_or_else(|| "none".to_string(), |value| format!("{value:.6e}"));
        let stop_db = audit
            .stopband_rejection_db()
            .map_or_else(|| "none".to_string(), |value| format!("{value:.2}"));
        let (status, verification) = match choice.continuous_certificate {
            Some(cert) if cert.covers_spec(&spec) => {
                ("verified", describe_continuous_certificate_cycles(&cert))
            }
            Some(_) => (
                "audited",
                "audited: continuous certificate covers only a quantized subset or misses requested limits"
                    .to_string(),
            ),
            None => (
                "audited",
                "audited: finite-grid measurements only; no continuous certificate".to_string(),
            ),
        };
        Ok(format!(
            "design up={} down={} quality={} half_len={} taps={} work={} \
             pass_ripple={:.6e} pass_complex={:.6e} stop_gain={stop_gain} stop_db={stop_db} certificate={certificate} status={status}\n{verification}",
            audit.up,
            audit.down,
            choice.quality.as_str(),
            audit.half_len,
            audit.taps,
            choice.work_samples,
            audit.passband_max_ripple,
            audit.passband_max_complex_error,
        ))
    })();
    match result {
        Ok(message) => {
            println!("{message}");
            ExitCode::SUCCESS
        }
        Err(e) => {
            eprintln!("yue: {e}");
            ExitCode::FAILURE
        }
    }
}

fn cmd_doctor() -> ExitCode {
    let chain = vec![
        Hop::active("event:ui/click"),
        Hop::active("action:play"),
        Hop::unknown("bank:ui", UnknownReason::BankNotLoaded),
        Hop::inactive("bus:sfx"),
    ];
    let v = diagnose(&chain);
    println!("{}", explain(&v));
    match v {
        yue_doctor::Verdict::Silent { hop, why } => {
            println!("first non-active hop: {hop} ({why:?})");
            ExitCode::SUCCESS
        }
        _ => ExitCode::SUCCESS,
    }
}

fn cmd_store(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some("put") => match (args.get(1), args.get(2)) {
            (Some(root), Some(file)) => {
                let store = match LocalStore::open(root) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match read_file_limited(file, MAX_CLI_INPUT_BYTES)
                    .and_then(|b| store.put(&b).map_err(|e| e.to_string()))
                {
                    Ok(hash) => {
                        println!("{}", hex(&hash));
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("get") => match (args.get(1), args.get(2), args.get(3)) {
            (Some(root), Some(hash), Some(out)) => {
                let some_hash = match parse_hex(hash) {
                    Some(h) => h,
                    None => {
                        eprintln!("yue: bad hash");
                        return ExitCode::FAILURE;
                    }
                };
                let store = match LocalStore::open(root) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match store
                    .get(&some_hash)
                    .map_err(|e| e.to_string())
                    .and_then(|b| {
                        fs::write(out, &b)
                            .map(|()| b.len())
                            .map_err(|e| e.to_string())
                    }) {
                    Ok(len) => {
                        println!("wrote {len} bytes");
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("check") => match args.get(1) {
            Some(root) => match LocalStore::open(root)
                .map_err(|e| e.to_string())
                .and_then(|s| s.verify_all().map_err(|e| e.to_string()))
            {
                Ok(objects) => {
                    let bytes: u64 = objects.iter().map(|o| o.bytes).sum();
                    println!("objects={} bytes={bytes}", objects.len());
                    ExitCode::SUCCESS
                }
                Err(e) => {
                    eprintln!("yue: {e}");
                    ExitCode::FAILURE
                }
            },
            None => usage(),
        },
        Some("verify") => match (args.get(1), args.get(2)) {
            (Some(root), Some(manifest)) => {
                let text = match read_text_limited(manifest) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let parsed = match Manifest::parse(&text) {
                    Ok(m) => m,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let result = LocalStore::open(root)
                    .map_err(|e| e.to_string())
                    .and_then(|s| s.verify_manifest(&parsed).map_err(|e| e.to_string()));
                match result {
                    Ok(()) => {
                        println!("ok cues={}", parsed.cues.len());
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        _ => usage(),
    }
}

fn read_manifest(path: &str) -> Result<Manifest, String> {
    let text = read_text_limited(path)?;
    Manifest::parse(&text).map_err(|e| e.to_string())
}

fn cmd_sign(manifest: &str, key_id: &str, key_file: &str, sig_out: &str) -> ExitCode {
    let parsed = match read_manifest(manifest) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let key = match read_file_limited(key_file, MAX_CLI_INPUT_BYTES) {
        Ok(k) => k,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let sig = match ManifestSignature::sign(key_id, &key, &parsed) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    if let Err(e) = fs::write(sig_out, sig.to_text()) {
        eprintln!("yue: {e}");
        return ExitCode::FAILURE;
    }
    println!("signed key-id={} tag={}", sig.key_id, hex(&sig.tag));
    ExitCode::SUCCESS
}

fn cmd_verify_signature(manifest: &str, sig_file: &str, key_file: &str) -> ExitCode {
    let parsed = match read_manifest(manifest) {
        Ok(m) => m,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let sig_text = match read_text_limited(sig_file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let sig = match ManifestSignature::parse(&sig_text) {
        Ok(s) => s,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let key = match read_file_limited(key_file, MAX_CLI_INPUT_BYTES) {
        Ok(k) => k,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    if sig.verify(&key, &parsed) {
        println!("ok key-id={} cues={}", sig.key_id, parsed.cues.len());
        ExitCode::SUCCESS
    } else {
        eprintln!("yue: signature mismatch or invalid key");
        ExitCode::FAILURE
    }
}

fn open_remote(url: &str) -> Result<HttpRemote, String> {
    let rest = url.strip_prefix("http://").ok_or_else(|| {
        "only http:// object store URLs are supported (TLS is not implemented)".to_string()
    })?;
    let (address, prefix) = match rest.split_once('/') {
        Some((host, path)) => (host, format!("/{path}")),
        None => (rest, String::new()),
    };
    if address.is_empty() {
        return Err("missing host in remote URL".into());
    }
    let mut remote = HttpRemote::new(address, prefix).map_err(|e| e.to_string())?;
    if let Ok(token) = env::var("YUE_REMOTE_TOKEN") {
        if !token.is_empty() {
            remote = remote.with_token(token).map_err(|e| e.to_string())?;
        }
    }
    Ok(remote)
}

fn cmd_remote(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some(action @ ("push" | "pull")) => match (args.get(1), args.get(2), args.get(3)) {
            (Some(root), Some(url), Some(manifest)) => {
                let parsed = match read_manifest(manifest) {
                    Ok(m) => m,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let local = match LocalStore::open(root) {
                    Ok(s) => s,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let http = match open_remote(url) {
                    Ok(h) => h,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let remote = RemoteStore::new(http);
                let result = if action == "push" {
                    remote.push_manifest(&local, &parsed)
                } else {
                    remote.pull_manifest(&local, &parsed)
                };
                match result {
                    Ok(r) => {
                        println!(
                            "ok objects={} transferred={} skipped={} bytes={}",
                            r.objects, r.transferred, r.skipped, r.bytes
                        );
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("check") => match (args.get(1), args.get(2)) {
            (Some(url), Some(manifest)) => {
                let parsed = match read_manifest(manifest) {
                    Ok(m) => m,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let http = match open_remote(url) {
                    Ok(h) => h,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match RemoteStore::new(http).verify_remote_manifest(&parsed) {
                    Ok(bytes) => {
                        println!("ok cues={} bytes={bytes}", parsed.cues.len());
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        _ => usage(),
    }
}

fn parse_optional_u64(args: &[String], name: &str) -> Result<u64, String> {
    match flag(args, name) {
        Some(text) => text
            .parse::<u64>()
            .map_err(|_| format!("invalid value for {name}: {text}")),
        None => Ok(0),
    }
}

fn cmd_phys(args: &[String]) -> ExitCode {
    match args.first().map(String::as_str) {
        Some("render") => match (args.get(1), args.get(2), args.get(3)) {
            (Some(manifest), Some(events), Some(out)) => {
                let manifest_text = match read_text_limited(manifest) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let events_text = match read_text_limited(events) {
                    Ok(t) => t,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let (parsed, impulses) = match yue_phys::parse_bundle(&manifest_text, &events_text)
                {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let wav = match yue_phys::render_impulses(&parsed, &impulses) {
                    Ok(w) => w,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                match write_wav(out, &wav) {
                    Ok(()) => {
                        println!(
                            "wrote {out} frames={} sample_rate={}",
                            wav.frames(),
                            wav.sample_rate
                        );
                        ExitCode::SUCCESS
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        Some("compare") => match (args.get(1), args.get(2)) {
            (Some(reference), Some(candidate)) => {
                let reference_wav = match read_wav(reference) {
                    Ok(w) => w,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let candidate_wav = match read_wav(candidate) {
                    Ok(w) => w,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let delay_ref = match parse_optional_u64(args, "--delay-ref") {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let delay_cand = match parse_optional_u64(args, "--delay-cand") {
                    Ok(v) => v,
                    Err(e) => {
                        eprintln!("yue: {e}");
                        return ExitCode::FAILURE;
                    }
                };
                let tolerance = match flag(args, "--snr-db") {
                    Some(text) => match text.parse::<f64>() {
                        Ok(v) => yue_phys::CompareTolerance {
                            min_snr_db: v,
                            ..yue_phys::CompareTolerance::default()
                        },
                        Err(_) => {
                            eprintln!("yue: invalid value for --snr-db: {text}");
                            return ExitCode::FAILURE;
                        }
                    },
                    None => yue_phys::CompareTolerance::default(),
                };
                let tolerance = match flag(args, "--rel") {
                    Some(text) => match text.parse::<f64>() {
                        Ok(v) => yue_phys::CompareTolerance {
                            max_relative_error: v,
                            ..tolerance
                        },
                        Err(_) => {
                            eprintln!("yue: invalid value for --rel: {text}");
                            return ExitCode::FAILURE;
                        }
                    },
                    None => tolerance,
                };
                match yue_phys::compare_wav(
                    &reference_wav,
                    &candidate_wav,
                    delay_ref,
                    delay_cand,
                    tolerance,
                ) {
                    Ok(report) => {
                        let snr = match report.snr_db {
                            None => "inf".to_string(),
                            Some(v) => format!("{v:.2}"),
                        };
                        println!(
                            "{} frames={} max_abs={:.1} max_rel={:.6} snr_db={}",
                            if report.passed { "ok" } else { "fail" },
                            report.compared_frames,
                            report.max_abs_diff,
                            report.max_relative_error,
                            snr
                        );
                        if report.passed {
                            ExitCode::SUCCESS
                        } else {
                            ExitCode::FAILURE
                        }
                    }
                    Err(e) => {
                        eprintln!("yue: {e}");
                        ExitCode::FAILURE
                    }
                }
            }
            _ => usage(),
        },
        _ => usage(),
    }
}

fn main() -> ExitCode {
    let args: Vec<String> = env::args().skip(1).collect();
    match args.first().map(String::as_str) {
        Some("hash") => args.get(1).map_or_else(usage, |p| cmd_hash(p)),
        Some("info") => args.get(1).map_or_else(usage, |p| cmd_info(p)),
        Some("render") => {
            if let Some(p) = args.get(1) {
                cmd_render(p, &args[2..])
            } else {
                usage()
            }
        }
        Some("resample") => match (args.get(1), args.get(2)) {
            (Some(input), Some(output)) => cmd_resample(input, output, &args[3..]),
            _ => usage(),
        },
        Some("design") => cmd_design(&args[1..]),
        Some("doctor") => cmd_doctor(),
        Some("store") => cmd_store(&args[1..]),
        Some("remote") => cmd_remote(&args[1..]),
        Some("phys") => cmd_phys(&args[1..]),
        Some("sign") => match (args.get(1), args.get(2), args.get(3), args.get(4)) {
            (Some(m), Some(id), Some(k), Some(o)) => cmd_sign(m, id, k, o),
            _ => usage(),
        },
        Some("verify-signature") => match (args.get(1), args.get(2), args.get(3)) {
            (Some(m), Some(s), Some(k)) => cmd_verify_signature(m, s, k),
            _ => usage(),
        },
        Some("help" | "--help" | "-h") => usage(),
        _ => usage(),
    }
}
