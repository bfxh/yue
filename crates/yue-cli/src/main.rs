//! `yue` 命令行：内容哈希、WAV 信息、正弦渲染、链路诊断演示、本地 CAS。

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process::ExitCode;

use yue_bank::{
    hex, parse_hex, sha256, HttpRemote, LocalStore, Manifest, ManifestSignature, RemoteStore,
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
         yue remote check <url> <manifest>\n"
    );
    ExitCode::from(2)
}

fn cmd_hash(path: &str) -> ExitCode {
    match fs::read(path) {
        Ok(bytes) => {
            println!("{}", hex(&sha256(&bytes)));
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

    let frames = (f64::from(rate) * secs).round().max(0.0) as usize;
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
                match fs::read(file)
                    .map_err(|e| e.to_string())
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
                let text = match fs::read_to_string(manifest) {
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
    let text = fs::read_to_string(path).map_err(|e| e.to_string())?;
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
    let key = match fs::read(key_file) {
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
    match fs::read_to_string(sig_file) {
        Ok(t) => t,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let sig = match fs::read_to_string(sig_file)
        .map_err(|e| e.to_string())
        .and_then(|t| ManifestSignature::parse(&t).map_err(|e| e.to_string()))
    {
        Ok(s) => s,
        Err(e) => {
            eprintln!("yue: {e}");
            return ExitCode::FAILURE;
        }
    };
    let key = match fs::read(key_file) {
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
