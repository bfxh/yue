//! `yue` 二进制的端到端测试：真实进程、真实文件。

#![forbid(unsafe_code)]

use std::fs;
use std::path::PathBuf;
use std::process::Command;

fn bin() -> &'static str {
    env!("CARGO_BIN_EXE_yue")
}

fn tmp(tag: &str) -> PathBuf {
    let mut p = std::env::temp_dir();
    p.push(format!("yue-cli-{}-{tag}", std::process::id()));
    p
}

fn run(args: &[&str]) -> std::process::Output {
    Command::new(bin()).args(args).output().expect("spawn yue")
}

#[test]
fn hash_matches_library() {
    let path = tmp("hash.bin");
    fs::write(&path, b"yue audio foundation").unwrap();
    let out = run(&["hash", path.to_str().unwrap()]);
    assert!(out.status.success());
    let printed = String::from_utf8(out.stdout).unwrap();
    let want = yue_bank::hex(&yue_bank::sha256(b"yue audio foundation"));
    assert_eq!(printed.trim(), want);
    let _ = fs::remove_file(path);
}

#[test]
fn render_then_info_roundtrip() {
    let path = tmp("tone.wav");
    let out = run(&[
        "render",
        path.to_str().unwrap(),
        "--rate",
        "8000",
        "--secs",
        "0.5",
        "--freq",
        "440",
        "--amp",
        "0.4",
    ]);
    assert!(out.status.success());
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("frames=4000"), "{printed}");

    let out = run(&["info", path.to_str().unwrap()]);
    assert!(out.status.success());
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("rate=8000"), "{printed}");
    assert!(printed.contains("channels=1"), "{printed}");
    assert!(printed.contains("frames=4000"), "{printed}");
    let _ = fs::remove_file(path);
}

#[test]
fn doctor_finds_first_bad_hop() {
    let out = run(&["doctor"]);
    assert!(out.status.success());
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("bank:ui"), "{printed}");
}

#[test]
fn unknown_command_is_usage_error() {
    let out = run(&["nope"]);
    assert_eq!(out.status.code(), Some(2));
    assert!(String::from_utf8(out.stderr).unwrap().contains("usage"));
}

#[test]
fn missing_file_fails() {
    let out = run(&["info", "definitely-not-here.wav"]);
    assert_eq!(out.status.code(), Some(1));
}

#[test]
fn bad_wav_fails() {
    let path = tmp("bad.wav");
    fs::write(&path, b"not a wav").unwrap();
    let out = run(&["info", path.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    let _ = fs::remove_file(path);
}
