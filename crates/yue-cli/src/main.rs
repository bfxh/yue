//! `yue` 命令行：内容哈希、WAV 信息、正弦渲染、链路诊断演示、本地 CAS。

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

fn usage() -> ExitCode {
    eprintln!(
        "yue 0.1.0\n\
         usage:\n  \
         yue hash <file>\n  \
         yue info <file.wav>\n  \
         yue render <out.wav> [--rate N] [--freq HZ] [--secs S] [--amp A]\n  \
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
