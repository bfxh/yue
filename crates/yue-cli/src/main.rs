//! `yue` 命令行（M0）：内容哈希、WAV 信息、正弦渲染、链路诊断演示。

#![forbid(unsafe_code)]

use std::env;
use std::fs;
use std::process::ExitCode;

use yue_bank::{hex, sha256};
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
         yue doctor\n"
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
        Some("help" | "--help" | "-h") => usage(),
        _ => usage(),
    }
}
