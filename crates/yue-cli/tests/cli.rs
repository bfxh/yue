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

#[test]
fn store_put_get_check_roundtrip() {
    let root = tmp("store-root");
    let input = tmp("store-input.bin");
    let output = tmp("store-output.bin");
    let _ = fs::remove_dir_all(&root);
    fs::write(&input, b"pcm payload without extension").unwrap();

    let out = run(&[
        "store",
        "put",
        root.to_str().unwrap(),
        input.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    let hash = String::from_utf8(out.stdout).unwrap().trim().to_string();
    assert_eq!(hash.len(), 64);

    let out = run(&[
        "store",
        "get",
        root.to_str().unwrap(),
        &hash,
        output.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    assert_eq!(fs::read(&output).unwrap(), b"pcm payload without extension");

    let out = run(&["store", "check", root.to_str().unwrap()]);
    assert!(out.status.success(), "{:?}", out);
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("objects=1"), "{printed}");

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(output);
}

#[test]
fn store_verify_manifest_rejects_wrong_size() {
    let root = tmp("store-manifest-root");
    let input = tmp("store-manifest.bin");
    let manifest = tmp("store-manifest.txt");
    let _ = fs::remove_dir_all(&root);
    fs::write(&input, b"click").unwrap();
    let out = run(&[
        "store",
        "put",
        root.to_str().unwrap(),
        input.to_str().unwrap(),
    ]);
    assert!(out.status.success());
    let hash = String::from_utf8(out.stdout).unwrap().trim().to_string();
    fs::write(&manifest, format!("cue ui/click {hash} 5\n")).unwrap();
    let out = run(&[
        "store",
        "verify",
        root.to_str().unwrap(),
        manifest.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    assert!(String::from_utf8(out.stdout).unwrap().contains("cues=1"));

    fs::write(&manifest, format!("cue ui/click {hash} 6\n")).unwrap();
    let out = run(&[
        "store",
        "verify",
        root.to_str().unwrap(),
        manifest.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(manifest);
}

#[test]
fn sign_then_verify_signature_roundtrip() {
    let manifest = tmp("sig-manifest.txt");
    let key = tmp("sig-key.bin");
    let sig = tmp("sig.txt");
    let payload = tmp("sig-payload.bin");
    fs::write(&payload, b"click").unwrap();
    let hash = yue_bank::hex(&yue_bank::sha256(b"click"));
    fs::write(&manifest, format!("cue ui/click {hash} 5\n")).unwrap();
    fs::write(&key, b"0123456789abcdef").unwrap();

    let out = run(&[
        "sign",
        manifest.to_str().unwrap(),
        "release-2026",
        key.to_str().unwrap(),
        sig.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("key-id=release-2026"), "{printed}");
    let sig_text = fs::read_to_string(&sig).unwrap();
    assert!(sig_text.starts_with("yue-manifest-signature-v1\n"));

    let out = run(&[
        "verify-signature",
        manifest.to_str().unwrap(),
        sig.to_str().unwrap(),
        key.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains("ok key-id=release-2026"));

    let _ = fs::remove_file(manifest);
    let _ = fs::remove_file(key);
    let _ = fs::remove_file(sig);
    let _ = fs::remove_file(payload);
}

#[test]
fn verify_signature_rejects_tampered_manifest_and_bad_key() {
    let manifest = tmp("sig2-manifest.txt");
    let key = tmp("sig2-key.bin");
    let sig = tmp("sig2.txt");
    let hash = yue_bank::hex(&yue_bank::sha256(b"click"));
    fs::write(&manifest, format!("cue ui/click {hash} 5\n")).unwrap();
    fs::write(&key, b"secret-key").unwrap();
    let out = run(&[
        "sign",
        manifest.to_str().unwrap(),
        "prod",
        key.to_str().unwrap(),
        sig.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);

    // 改清单字节数后签名必须失效。
    fs::write(&manifest, format!("cue ui/click {hash} 6\n")).unwrap();
    let out = run(&[
        "verify-signature",
        manifest.to_str().unwrap(),
        sig.to_str().unwrap(),
        key.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));

    // 换密钥同样失败。
    fs::write(&manifest, format!("cue ui/click {hash} 5\n")).unwrap();
    fs::write(&key, b"wrong-key").unwrap();
    let out = run(&[
        "verify-signature",
        manifest.to_str().unwrap(),
        sig.to_str().unwrap(),
        key.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));

    let _ = fs::remove_file(manifest);
    let _ = fs::remove_file(key);
    let _ = fs::remove_file(sig);
}
