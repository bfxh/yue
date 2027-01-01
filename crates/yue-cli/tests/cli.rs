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
fn hash_streams_multi_chunk_file() {
    let path = tmp("hash-large.bin");
    let data: Vec<u8> = (0..200_000u32).map(|i| (i % 251) as u8).collect();
    fs::write(&path, &data).unwrap();
    let out = run(&["hash", path.to_str().unwrap()]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert_eq!(printed.trim(), yue_bank::hex(&yue_bank::sha256(&data)));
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
fn render_rejects_oversized_or_invalid_inputs() {
    let path = tmp("bad-render.wav");
    let path_str = path.to_str().unwrap();
    for extra in [
        &["--secs", "1e300"][..],
        &["--secs", "inf"][..],
        &["--secs", "-1"][..],
        &["--rate", "0"][..],
        &["--rate", "4294967295", "--secs", "0"][..],
    ] {
        let mut args = vec!["render", path_str];
        args.extend_from_slice(extra);
        let out = run(&args);
        assert_eq!(out.status.code(), Some(1), "args {extra:?}: {out:?}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(!stderr.contains("panicked"), "args {extra:?}: {stderr}");
    }
    let _ = fs::remove_file(path);
}

#[test]
fn resample_wav_preserves_stereo_and_scales_quality() {
    let input = tmp("resample-stereo-in.wav");
    let output = tmp("resample-stereo-out.wav");
    let frames = 9000usize;
    let mut samples = Vec::with_capacity(frames * 2);
    for i in 0..frames {
        let t = i as f64 / 16_000.0;
        let left = ((std::f64::consts::TAU * 440.0 * t).sin() * 9000.0).round() as i16;
        let right = ((std::f64::consts::TAU * 880.0 * t).sin() * 6000.0).round() as i16;
        samples.push(left);
        samples.push(right);
    }
    yue_codec::write_wav(
        &input,
        &yue_codec::Wav {
            sample_rate: 16_000,
            channels: 2,
            samples,
        },
    )
    .unwrap();

    let out = run(&[
        "resample",
        input.to_str().unwrap(),
        output.to_str().unwrap(),
        "--rate",
        "12000",
        "--quality",
        "high",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("rate=12000 channels=2 frames=6750 half_len=64 taps=129 quality=high"),
        "{printed}"
    );
    let wav = yue_codec::read_wav(&output).unwrap();
    assert_eq!(wav.sample_rate, 12_000);
    assert_eq!(wav.channels, 2);
    assert_eq!(wav.frames(), 6750);
    let left_rms: f64 = wav
        .samples
        .iter()
        .step_by(2)
        .skip(128)
        .map(|&x| f64::from(x).powi(2))
        .sum::<f64>()
        .sqrt();
    let right_rms: f64 = wav
        .samples
        .iter()
        .skip(1)
        .step_by(2)
        .skip(128)
        .map(|&x| f64::from(x).powi(2))
        .sum::<f64>()
        .sqrt();
    assert!(left_rms > 1_000.0, "left rms {left_rms}");
    assert!(right_rms > 1_000.0, "right rms {right_rms}");
    assert!(left_rms > right_rms);

    let out = run(&[
        "resample",
        input.to_str().unwrap(),
        output.to_str().unwrap(),
        "--rate",
        "12000",
        "--half-len",
        "8",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("frames=6750 half_len=8 taps=17 quality=custom"),
        "{printed}"
    );
    let custom = yue_codec::read_wav(&output).unwrap();
    assert_eq!(custom.frames(), 6750);
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(output);
}

#[test]
fn resample_cli_reports_certificates_for_proven_default_designs() {
    let input = tmp("resample-cert-in.wav");
    let output = tmp("resample-cert-out.wav");
    let cases = [
        (
            48_000u32,
            44_100u32,
            "certified: 147/160 downsampling (48 kHz -> 44.1 kHz); passband 0..18000 Hz ripple<=1/3900 complex<=1/80 derivative<=1/225; guarded stopband 23625..24000 Hz amp<=1/100",
            "verified: continuous 147/160 passband 0..18000 Hz (3/8) ripple<=1/5087 complex<=39767/4000000 derivative<=1/237; guarded stopband 23625..24000 Hz (63/128..1/2) amp<=1/175",
        ),
        (
            44_100,
            48_000,
            "certified: 160/147 upsampling (44.1 kHz -> 48 kHz); passband 0..18375 Hz ripple<=1/1100 complex<=1/24 derivative<=1/70",
            "verified: continuous 160/147 passband 0..18368 Hz (853/2048) ripple<=1/1191 complex<=46731633/1000000000 derivative<=1/56",
        ),
        (
            48_000,
            24_000,
            "certified: 1/2 halfband downsampling (48 kHz -> 24 kHz); passband 0..9000 Hz ripple<=1/3000 complex<=1/3000; guarded stopband 15000..24000 Hz amp<=1/3000",
            "verified: continuous 1/2 passband 0..9000 Hz (3/16) ripple<=1/3051 complex<=1/3051 derivative<=1/174; guarded stopband 15000..24000 Hz (5/16..1/2) amp<=1/4813",
        ),
    ];
    for (source_rate, target_rate, expected_line, expected_verified) in cases {
        yue_codec::write_wav(
            &input,
            &yue_codec::Wav {
                sample_rate: source_rate,
                channels: 1,
                samples: vec![0; 300],
            },
        )
        .unwrap();
        let target = target_rate.to_string();
        let out = run(&[
            "resample",
            input.to_str().unwrap(),
            output.to_str().unwrap(),
            "--rate",
            &target,
        ]);
        assert!(
            out.status.success(),
            "{source_rate}->{target_rate}: {out:?}"
        );
        let printed = String::from_utf8(out.stdout).unwrap();
        assert!(printed.contains(expected_line), "{printed}");
        assert!(printed.contains(expected_verified), "{printed}");
        if target_rate == 44_100 || target_rate == 24_000 {
            assert!(printed.contains("guarded stopband"), "{printed}");
        } else {
            assert!(!printed.contains("guarded stopband"), "{printed}");
        }
        let certified_line = printed
            .lines()
            .find(|line| line.starts_with("certified:"))
            .unwrap();
        if target_rate == 24_000 {
            assert!(!certified_line.contains("derivative"), "{certified_line}");
        }
    }
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(output);
}

#[test]
fn resample_cli_omits_certificate_for_uncertified_taps() {
    let input = tmp("resample-uncert-in.wav");
    let output = tmp("resample-uncert-out.wav");
    yue_codec::write_wav(
        &input,
        &yue_codec::Wav {
            sample_rate: 48_000,
            channels: 1,
            samples: vec![0; 300],
        },
    )
    .unwrap();
    for extra in [
        &["--rate", "44100", "--quality", "high"][..],
        &["--rate", "44100", "--half-len", "16"][..],
    ] {
        let mut args = vec![
            "resample",
            input.to_str().unwrap(),
            output.to_str().unwrap(),
        ];
        args.extend_from_slice(extra);
        let out = run(&args);
        assert!(out.status.success(), "{extra:?}: {out:?}");
        let printed = String::from_utf8(out.stdout).unwrap();
        assert!(!printed.contains("certified:"), "{extra:?}: {printed}");
        assert!(!printed.contains("verified:"), "{extra:?}: {printed}");
    }
    let out = run(&[
        "resample",
        input.to_str().unwrap(),
        output.to_str().unwrap(),
        "--rate",
        "44100",
        "--half-len",
        "32",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("certified: 147/160 downsampling"),
        "{printed}"
    );
    assert!(
        printed.contains("verified: continuous 147/160 passband 0..18000 Hz (3/8)"),
        "{printed}"
    );
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(output);
}

#[test]
fn resample_cli_matches_single_block_library_output() {
    let input = tmp("resample-chunk-in.wav");
    let output = tmp("resample-chunk-out.wav");
    let source_rate = 44_100u32;
    let target_rate = 48_000u32;
    let frames = 10_000usize;
    let samples: Vec<i16> = (0..frames)
        .map(|i| (((i * 37) % 2001) as i32 - 1000) as i16)
        .collect();
    yue_codec::write_wav(
        &input,
        &yue_codec::Wav {
            sample_rate: source_rate,
            channels: 1,
            samples: samples.clone(),
        },
    )
    .unwrap();
    let out = run(&[
        "resample",
        input.to_str().unwrap(),
        output.to_str().unwrap(),
        "--rate",
        &target_rate.to_string(),
        "--quality",
        "standard",
    ]);
    assert!(out.status.success(), "{out:?}");

    let mut resampler = yue_resample::Resampler::new(target_rate, source_rate).unwrap();
    let input_q: Vec<i32> = samples.iter().map(|&x| i32::from(x) << 15).collect();
    let cap = resampler.output_capacity(input_q.len()).unwrap();
    let mut expected_q = vec![0i32; cap];
    let n = resampler.process_into(&input_q, &mut expected_q).unwrap();
    expected_q.truncate(n);
    let total = ((frames as u128 * u128::from(resampler.up()))
        .div_ceil(u128::from(resampler.down()))) as usize;
    let mut tail = vec![0i32; total - expected_q.len()];
    let m = resampler.flush_into(&mut tail).unwrap();
    expected_q.extend_from_slice(&tail[..m]);
    let expected: Vec<i16> = expected_q
        .iter()
        .map(|&x| ((i64::from(x) + 16_384) >> 15).clamp(-32_768, 32_767) as i16)
        .collect();

    let wav = yue_codec::read_wav(&output).unwrap();
    assert_eq!(wav.sample_rate, target_rate);
    assert_eq!(wav.channels, 1);
    assert_eq!(wav.samples, expected);
    let _ = fs::remove_file(input);
    let _ = fs::remove_file(output);
}

#[test]
fn resample_cli_rejects_bad_options_without_panicking() {
    let input = tmp("resample-bad-in.wav");
    let output = tmp("resample-bad-out.wav");
    let wav = yue_codec::Wav {
        sample_rate: 48_000,
        channels: 1,
        samples: vec![0; 64],
    };
    yue_codec::write_wav(&input, &wav).unwrap();
    let input = input.to_str().unwrap();
    let output = output.to_str().unwrap();
    for extra in [
        &[][..],
        &["--rate", "0"][..],
        &["--rate", "abc"][..],
        &["--rate", "24000", "--quality", "max"][..],
        &["--rate", "24000", "--quality", "high", "--half-len", "16"][..],
        &["--rate", "24000", "--half-len", "0"][..],
        &["--rate", "24000", "--bogus", "1"][..],
        &["--rate", "48001"][..],
    ] {
        let mut args = vec!["resample", input, output];
        args.extend_from_slice(extra);
        let out = run(&args);
        assert_eq!(out.status.code(), Some(1), "args {extra:?}: {out:?}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(!stderr.contains("panicked"), "args {extra:?}: {stderr}");
        assert!(!stderr.is_empty(), "args {extra:?}");
    }
    let _ = fs::remove_file(output);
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
fn cli_reads_reject_special_and_oversized_inputs() {
    let root = tmp("bounded-root");
    let _ = fs::remove_dir_all(&root);
    fs::create_dir(&root).unwrap();
    let manifest = tmp("bounded-manifest.txt");
    let sig = tmp("bounded.sig");
    let wav_out = tmp("bounded-out.wav");
    let oversized = tmp("bounded-oversized.bin");
    let _ = fs::remove_file(&oversized);
    let file = fs::File::create(&oversized).unwrap();
    file.set_len(256 * 1024 * 1024 + 1).unwrap();
    drop(file);
    let zero_hash = "0".repeat(64);
    fs::write(&manifest, format!("cue ui/click {zero_hash} 0\n")).unwrap();

    for args in [
        vec![
            "store",
            "put",
            root.to_str().unwrap(),
            oversized.to_str().unwrap(),
        ],
        vec![
            "store",
            "verify",
            root.to_str().unwrap(),
            oversized.to_str().unwrap(),
        ],
        vec![
            "sign",
            manifest.to_str().unwrap(),
            "id",
            oversized.to_str().unwrap(),
            sig.to_str().unwrap(),
        ],
        vec![
            "phys",
            "render",
            oversized.to_str().unwrap(),
            manifest.to_str().unwrap(),
            wav_out.to_str().unwrap(),
        ],
    ] {
        let out = run(&args);
        assert_eq!(out.status.code(), Some(1), "args {args:?}: {out:?}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(stderr.contains("size limit"), "args {args:?}: {stderr}");
        assert!(!stderr.contains("panicked"), "args {args:?}: {stderr}");
    }

    let out = run(&["hash", root.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stderr)
        .unwrap()
        .contains("not a regular file"));
    let out = run(&[
        "store",
        "put",
        root.to_str().unwrap(),
        root.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stderr)
        .unwrap()
        .contains("not a regular file"));

    #[cfg(unix)]
    {
        let fifo = tmp("bounded-fifo");
        let _ = fs::remove_file(&fifo);
        let status = std::process::Command::new("mkfifo")
            .arg(&fifo)
            .status()
            .expect("run mkfifo");
        assert!(status.success());
        for args in [
            vec!["hash", fifo.to_str().unwrap()],
            vec![
                "store",
                "put",
                root.to_str().unwrap(),
                fifo.to_str().unwrap(),
            ],
        ] {
            let out = run(&args);
            assert_eq!(out.status.code(), Some(1), "args {args:?}: {out:?}");
            assert!(String::from_utf8(out.stderr)
                .unwrap()
                .contains("not a regular file"));
        }
        let _ = fs::remove_file(&fifo);
    }

    let _ = fs::remove_dir_all(&root);
    let _ = fs::remove_file(&manifest);
    let _ = fs::remove_file(&oversized);
    let _ = fs::remove_file(&sig);
    let _ = fs::remove_file(&wav_out);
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

#[test]
fn remote_push_pull_and_check_roundtrip() {
    let root_a = tmp("remote-root-a");
    let root_b = tmp("remote-root-b");
    let manifest = tmp("remote-manifest.txt");
    let click = tmp("remote-click.bin");
    let hover = tmp("remote-hover.bin");
    let _ = fs::remove_dir_all(&root_a);
    let _ = fs::remove_dir_all(&root_b);
    fs::write(&click, b"click").unwrap();
    fs::write(&hover, b"hover").unwrap();

    let mut hashes = Vec::new();
    for input in [&click, &hover] {
        let out = run(&[
            "store",
            "put",
            root_a.to_str().unwrap(),
            input.to_str().unwrap(),
        ]);
        assert!(out.status.success(), "{:?}", out);
        hashes.push(String::from_utf8(out.stdout).unwrap().trim().to_string());
    }
    fs::write(
        &manifest,
        format!(
            "cue ui/click {} 5\ncue ui/hover {} 5\n",
            hashes[0], hashes[1]
        ),
    )
    .unwrap();

    let server = StubServer::start();
    let url = format!("http://{}/bucket", server.addr);

    let out = run(&[
        "remote",
        "push",
        root_a.to_str().unwrap(),
        &url,
        manifest.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("transferred=2"), "{printed}");
    assert_eq!(server.objects.lock().unwrap().len(), 2);

    let out = run(&["remote", "check", &url, manifest.to_str().unwrap()]);
    assert!(out.status.success(), "{:?}", out);
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("cues=2"), "{printed}");
    assert!(printed.contains("bytes=10"), "{printed}");

    let out = run(&[
        "remote",
        "pull",
        root_b.to_str().unwrap(),
        &url,
        manifest.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    assert!(String::from_utf8(out.stdout)
        .unwrap()
        .contains("transferred=2"));
    let out = run(&[
        "store",
        "verify",
        root_b.to_str().unwrap(),
        manifest.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);

    let out = run(&[
        "remote",
        "pull",
        root_b.to_str().unwrap(),
        &url,
        manifest.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{:?}", out);
    assert!(String::from_utf8(out.stdout).unwrap().contains("skipped=2"));

    server
        .objects
        .lock()
        .unwrap()
        .insert(hashes[0].clone(), b"evil!".to_vec());
    let out = run(&["remote", "check", &url, manifest.to_str().unwrap()]);
    assert_eq!(out.status.code(), Some(1));

    drop(server);
    let _ = fs::remove_dir_all(&root_a);
    let _ = fs::remove_dir_all(&root_b);
    let _ = fs::remove_file(&manifest);
    let _ = fs::remove_file(&click);
    let _ = fs::remove_file(&hover);
}

#[test]
fn remote_rejects_non_http_url_and_missing_manifest() {
    let manifest = tmp("remote-bad-manifest.txt");
    let hash = yue_bank::hex(&yue_bank::sha256(b"click"));
    fs::write(&manifest, format!("cue ui/click {hash} 5\n")).unwrap();
    let out = run(&[
        "remote",
        "check",
        "ftp://127.0.0.1:1/bucket",
        manifest.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
    assert!(String::from_utf8(out.stderr).unwrap().contains("http://"));
    let _ = fs::remove_file(&manifest);

    let missing = tmp("remote-does-not-exist.txt");
    let _ = fs::remove_file(&missing);
    let out = run(&[
        "remote",
        "check",
        "http://127.0.0.1:1",
        missing.to_str().unwrap(),
    ]);
    assert_eq!(out.status.code(), Some(1));
}

struct StubServer {
    addr: String,
    objects: std::sync::Arc<std::sync::Mutex<std::collections::HashMap<String, Vec<u8>>>>,
    stop: std::sync::Arc<std::sync::atomic::AtomicBool>,
    join: Option<std::thread::JoinHandle<()>>,
}

#[test]
fn phys_render_and_compare_roundtrip() {
    let events = concat!(
        "{\"v\":1,\"frame\":0,\"position\":[0,0,1],\"normal\":[0,0,-1],",
        "\"energy\":1,\"material\":\"reference\"}"
    );
    let checksum = yue_bank::hex(&yue_bank::sha256(events.as_bytes()));
    let manifest = format!(
        "{{\"v\":1,\"sample_rate\":48000,\"channels\":1,\"frame_count\":48000,\
         \"source\":\"phys-audio\",\"checksum\":\"{checksum}\"}}"
    );
    let manifest_path = tmp("phys-manifest.json");
    let events_path = tmp("phys-events.jsonl");
    let out_path = tmp("phys-render.wav");
    let bad_path = tmp("phys-bad.wav");
    fs::write(&manifest_path, manifest).unwrap();
    fs::write(&events_path, events).unwrap();

    let out = run(&[
        "phys",
        "render",
        manifest_path.to_str().unwrap(),
        events_path.to_str().unwrap(),
        out_path.to_str().unwrap(),
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("frames=48000"), "{printed}");
    let wav = yue_codec::read_wav(&out_path).unwrap();
    assert_eq!(wav.samples.len(), 48_000);
    assert_eq!(wav.samples[0], 8192);
    assert!(wav.samples[1..].iter().all(|&x| x == 0));

    let same = run(&[
        "phys",
        "compare",
        out_path.to_str().unwrap(),
        out_path.to_str().unwrap(),
    ]);
    assert!(same.status.success(), "{same:?}");
    assert!(String::from_utf8(same.stdout).unwrap().contains("ok"));

    let mut bad = wav;
    bad.samples[0] += 100;
    yue_codec::write_wav(&bad_path, &bad).unwrap();
    let diff = run(&[
        "phys",
        "compare",
        out_path.to_str().unwrap(),
        bad_path.to_str().unwrap(),
    ]);
    assert_eq!(diff.status.code(), Some(1));
    assert!(String::from_utf8(diff.stdout).unwrap().contains("fail"));

    let _ = fs::remove_file(manifest_path);
    let _ = fs::remove_file(events_path);
    let _ = fs::remove_file(out_path);
    let _ = fs::remove_file(bad_path);
}

impl StubServer {
    fn start() -> Self {
        use std::sync::atomic::{AtomicBool, Ordering};
        use std::sync::{Arc, Mutex};
        let listener = std::net::TcpListener::bind("127.0.0.1:0").unwrap();
        let addr = listener.local_addr().unwrap().to_string();
        let objects = Arc::new(Mutex::new(std::collections::HashMap::new()));
        let stop = Arc::new(AtomicBool::new(false));
        let server_objects = Arc::clone(&objects);
        let server_stop = Arc::clone(&stop);
        let join = std::thread::spawn(move || {
            for stream in listener.incoming() {
                if server_stop.load(Ordering::SeqCst) {
                    break;
                }
                let Ok(mut stream) = stream else { break };
                let _ = stream.set_read_timeout(Some(std::time::Duration::from_secs(5)));
                let _ = serve_stub(&mut stream, &server_objects);
            }
        });
        Self {
            addr,
            objects,
            stop,
            join: Some(join),
        }
    }
}

impl Drop for StubServer {
    fn drop(&mut self) {
        use std::sync::atomic::Ordering;
        self.stop.store(true, Ordering::SeqCst);
        let _ = std::net::TcpStream::connect(&self.addr);
        if let Some(join) = self.join.take() {
            let _ = join.join();
        }
    }
}

fn serve_stub(
    stream: &mut std::net::TcpStream,
    objects: &std::sync::Arc<std::sync::Mutex<std::collections::HashMap<String, Vec<u8>>>>,
) -> std::io::Result<()> {
    use std::io::Read;
    let mut head = Vec::new();
    let mut byte = [0u8; 1];
    loop {
        let n = stream.read(&mut byte)?;
        if n == 0 {
            return Ok(());
        }
        head.push(byte[0]);
        if head.ends_with(b"\r\n\r\n") {
            break;
        }
        if head.len() > 64 * 1024 {
            return Ok(());
        }
    }
    let text = String::from_utf8_lossy(&head).into_owned();
    let mut lines = text.split("\r\n");
    let mut parts = lines.next().unwrap_or("").split_whitespace();
    let method = parts.next().unwrap_or("").to_string();
    let path = parts.next().unwrap_or("").to_string();
    let mut content_length = 0usize;
    for line in lines {
        if line.is_empty() {
            break;
        }
        if let Some((name, value)) = line.split_once(':') {
            if name.eq_ignore_ascii_case("content-length") {
                content_length = value.trim().parse().unwrap_or(0);
            }
        }
    }
    let mut body = vec![0u8; content_length];
    if content_length > 0 {
        stream.read_exact(&mut body)?;
    }
    let key = path
        .split_once("/objects/")
        .map(|(_, rest)| rest.replace('/', ""));
    let Some(key) = key else {
        return stub_response(stream, 404, "Not Found", &[], true);
    };
    match method.as_str() {
        "GET" | "HEAD" => {
            let found = objects.lock().unwrap().get(&key).cloned();
            match found {
                Some(bytes) => stub_response(stream, 200, "OK", &bytes, method == "GET"),
                None => stub_response(stream, 404, "Not Found", &[], method == "GET"),
            }
        }
        "PUT" => {
            objects.lock().unwrap().insert(key, body);
            stub_response(stream, 201, "Created", &[], true)
        }
        _ => stub_response(stream, 405, "Method Not Allowed", &[], true),
    }
}

fn stub_response(
    stream: &mut std::net::TcpStream,
    status: u16,
    reason: &str,
    body: &[u8],
    include_body: bool,
) -> std::io::Result<()> {
    use std::io::Write;
    let head = format!(
        "HTTP/1.1 {status} {reason}\r\nContent-Length: {}\r\nConnection: close\r\n\r\n",
        body.len()
    );
    stream.write_all(head.as_bytes())?;
    if include_body && !body.is_empty() {
        stream.write_all(body)?;
    }
    stream.flush()
}

#[test]
fn design_cli_selects_quality_and_reports_certificate() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.00034",
        "--complex",
        "0.00034",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.00034",
        "--grid",
        "65",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=standard half_len=32"),
        "{printed}"
    );
    assert!(printed.contains("certificate=1/2 halfband"), "{printed}");
    assert!(printed.contains("status=verified"), "{printed}");
    assert!(
        printed.contains(
            "verified: continuous 1/2 passband 0..369/2048 cycles/sample ripple<=1/5157 complex<=1/5157 derivative<=1/179"
        ),
        "{printed}"
    );
    assert!(
        !printed.contains("covers only a quantized subset"),
        "{printed}"
    );
    assert!(printed.contains("stop_gain="), "{printed}");
    assert!(printed.contains("stop_db="), "{printed}");
}

#[test]
fn design_cli_reports_uncertified_and_rejects_bad_options() {
    let out = run(&[
        "design",
        "--up",
        "3",
        "--down",
        "2",
        "--pass",
        "0.05",
        "--ripple",
        "0.2",
        "--complex",
        "0.2",
        "--grid",
        "33",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("quality=draft"), "{printed}");
    assert!(printed.contains("stop_gain=none stop_db=none"), "{printed}");
    assert!(printed.contains("certificate=none"), "{printed}");
    assert!(printed.contains("status=verified"), "{printed}");
    assert!(
        printed.contains(
            "verified: continuous 3/2 passband 0..205/4096 cycles/sample ripple<=1/1887 complex<=347861/500000000 derivative<=1/452"
        ),
        "{printed}"
    );

    let valid = [
        "design", "--up", "1", "--down", "2", "--pass", "0.18", "--ripple", "0.001",
    ];
    let bad: Vec<Vec<&str>> = vec![
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--bogus", "1"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--up", "2"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--pass", "nan"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--ripple", "-0.1"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--complex", "-0.1"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--grid", "1"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--stop", "0.35"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--stop", "0.18", "--stop-gain", "0.1"]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&[
                "--ripple",
                "1e-12",
                "--complex",
                "1e-12",
                "--stop",
                "0.35",
                "--stop-gain",
                "1e-12",
            ]);
            v
        },
        {
            let mut v = valid.to_vec();
            v.extend_from_slice(&["--up", "0"]);
            v
        },
    ];
    for args in bad {
        let out = run(&args);
        assert_eq!(out.status.code(), Some(1), "args {args:?}: {out:?}");
        let stderr = String::from_utf8(out.stderr).unwrap();
        assert!(!stderr.contains("panicked"), "args {args:?}: {stderr}");
    }
    let out = run(&["design", "--up"]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn design_cli_reports_audited_when_continuous_certificate_fails() {
    let out = run(&[
        "design",
        "--up",
        "2",
        "--down",
        "1",
        "--pass",
        "0.4999",
        "--ripple",
        "100",
        "--complex",
        "100",
        "--grid",
        "8",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(printed.contains("certificate=none"), "{printed}");
    assert!(printed.contains("status=audited"), "{printed}");
    assert!(
        printed.contains("audited: finite-grid measurements only; no continuous certificate"),
        "{printed}"
    );
    assert!(!printed.contains("verified:"), "{printed}");
}

#[test]
fn design_cli_require_verified_only_accepts_full_band_certificate() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--require-verified",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=standard half_len=32"),
        "{printed}"
    );
    assert!(printed.contains("status=verified"), "{printed}");
    assert!(
        printed.contains("verified: continuous 1/2 passband 0..369/2048 cycles/sample"),
        "{printed}"
    );
    assert!(
        printed.contains("guarded stopband 1433/4096..1/2 cycles/sample"),
        "{printed}"
    );

    // 同样的频带但容差过紧：没有覆盖完整请求的证书，命令应失败而不是标为 verified。
    let tight = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "1e-9",
        "--complex",
        "1e-9",
        "--grid",
        "65",
        "--require-verified",
    ]);
    assert_eq!(tight.status.code(), Some(1), "{tight:?}");
    let stderr = String::from_utf8(tight.stderr).unwrap();
    assert!(
        stderr.contains("continuous certificate covering the full requested limits"),
        "{stderr}"
    );
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn design_cli_explain_verified_reports_per_tier_checks() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--require-verified",
        "--explain-verified",
    ]);
    assert!(out.status.success(), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("diagnose quality=standard half_len=32 accepted=true"),
        "{stderr}"
    );
    assert!(
        stderr.contains("checks passband=true ripple=true complex=true"),
        "{stderr}"
    );
    assert!(
        stderr.contains("diagnose accepted=true attempts=4"),
        "{stderr}"
    );
    assert!(!stderr.contains("certificate=none"), "{stderr}");

    let tight = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "1e-9",
        "--complex",
        "1e-9",
        "--grid",
        "65",
        "--require-verified",
        "--explain-verified",
    ]);
    assert_eq!(tight.status.code(), Some(1), "{tight:?}");
    let stderr = String::from_utf8(tight.stderr).unwrap();
    assert!(
        stderr.contains("diagnose accepted=false attempts=4"),
        "{stderr}"
    );
    assert!(
        stderr.contains("checks passband=true ripple=false complex=false"),
        "{stderr}"
    );
    assert!(
        stderr.contains("continuous certificate covering the full requested limits"),
        "{stderr}"
    );
    assert!(!stderr.contains("panicked"), "{stderr}");
}

#[test]
fn design_cli_half_len_verifies_custom_resampler() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--half-len",
        "32",
        "--require-verified",
        "--explain-verified",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=custom half_len=32 taps=65"),
        "{printed}"
    );
    assert!(printed.contains("status=verified"), "{printed}");
    assert!(
        printed.contains("verified: continuous 1/2 passband 0..369/2048 cycles/sample"),
        "{printed}"
    );
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("diagnose quality=custom half_len=32 accepted=true"),
        "{stderr}"
    );
    assert!(
        stderr.contains("diagnose accepted=true attempts=1"),
        "{stderr}"
    );

    // 自定义 short half_len 未达到请求规格：默认降级为 audited，严格模式失败。
    let audited = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--half-len",
        "16",
    ]);
    assert!(audited.status.success(), "{audited:?}");
    let printed = String::from_utf8(audited.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=custom half_len=16"),
        "{printed}"
    );
    assert!(printed.contains("status=audited"), "{printed}");
    assert!(!printed.contains("status=verified"), "{printed}");

    let rejected = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--half-len",
        "16",
        "--require-verified",
    ]);
    assert_eq!(rejected.status.code(), Some(1), "{rejected:?}");
    let stderr = String::from_utf8(rejected.stderr).unwrap();
    assert!(
        stderr.contains("continuous certificate covering the full requested limits"),
        "{stderr}"
    );

    let bad = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--half-len",
        "0",
    ]);
    assert_eq!(bad.status.code(), Some(1), "{bad:?}");
    let stderr = String::from_utf8(bad.stderr).unwrap();
    assert!(stderr.contains("half-len must be in 1..=128"), "{stderr}");
}

#[test]
fn design_cli_suggest_verified_roundtrips_tight_spec() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "1e-9",
        "--complex",
        "1e-9",
        "--stop",
        "0.35",
        "--stop-gain",
        "1e-9",
        "--grid",
        "65",
        "--require-verified",
        "--suggest-verified",
    ]);
    assert_eq!(out.status.code(), Some(1), "{out:?}");
    let stderr = String::from_utf8(out.stderr).unwrap();
    let line = stderr
        .lines()
        .find(|line| line.starts_with("suggest quality=standard "))
        .unwrap_or_else(|| panic!("missing standard suggestion: {stderr}"));
    let mut fields = std::collections::HashMap::new();
    for pair in line.split_whitespace().skip(1) {
        let (key, value) = pair.split_once('=').unwrap();
        fields.insert(key.to_string(), value.to_string());
    }
    assert_eq!(fields.get("half_len").map(String::as_str), Some("32"));
    assert_eq!(fields.get("pass").map(String::as_str), Some("0.18"));
    assert_eq!(fields.get("stop").map(String::as_str), Some("0.35"));
    assert!(
        fields.contains_key("ripple")
            && fields.contains_key("complex")
            && fields.contains_key("stop_gain"),
        "{line}"
    );

    // 建议值可直接作为新的 --ripple/--complex/--stop-gain 输入并严格通过。
    let rerun = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        fields["pass"].as_str(),
        "--ripple",
        fields["ripple"].as_str(),
        "--complex",
        fields["complex"].as_str(),
        "--stop",
        fields["stop"].as_str(),
        "--stop-gain",
        fields["stop_gain"].as_str(),
        "--grid",
        "65",
        "--require-verified",
    ]);
    assert!(rerun.status.success(), "{rerun:?}");
    let printed = String::from_utf8(rerun.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=standard half_len=32"),
        "{printed}"
    );
    assert!(printed.contains("status=verified"), "{printed}");

    // 自定义 half_len 也输出单条 custom 建议。
    let custom = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--half-len",
        "32",
        "--require-verified",
        "--suggest-verified",
    ]);
    assert!(custom.status.success(), "{custom:?}");
    let stderr = String::from_utf8(custom.stderr).unwrap();
    assert!(
        stderr.contains("suggest quality=custom half_len=32 pass=0.18 ripple="),
        "{stderr}"
    );
    assert!(stderr.contains("stop=0.35 stop_gain="), "{stderr}");
    assert!(!stderr.contains("certificate=none"), "{stderr}");
}

#[test]
fn design_cli_min_half_len_finds_smallest_strictly_verifiable_taps() {
    let out = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--min-half-len",
        "--require-verified",
        "--explain-verified",
        "--suggest-verified",
    ]);
    assert!(out.status.success(), "{out:?}");
    let printed = String::from_utf8(out.stdout).unwrap();
    assert!(
        printed.contains("design up=1 down=2 quality=custom half_len=18 taps=37"),
        "{printed}"
    );
    assert!(printed.contains("status=verified"), "{printed}");
    assert!(
        printed.contains("verified: continuous 1/2 passband 0..369/2048 cycles/sample"),
        "{printed}"
    );
    let stderr = String::from_utf8(out.stderr).unwrap();
    assert!(
        stderr.contains("diagnose quality=custom half_len=18 accepted=true"),
        "{stderr}"
    );
    assert!(
        stderr.contains("diagnose accepted=true attempts=1"),
        "{stderr}"
    );
    assert!(
        stderr.contains("suggest quality=custom half_len=18 pass=0.18 ripple="),
        "{stderr}"
    );

    // 少一个抽头严格模式应失败，证明搜索结果是最小可行值。
    let smaller = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--complex",
        "0.02",
        "--stop",
        "0.35",
        "--stop-gain",
        "0.001",
        "--grid",
        "65",
        "--half-len",
        "17",
        "--require-verified",
    ]);
    assert_eq!(smaller.status.code(), Some(1), "{smaller:?}");
    let stderr = String::from_utf8(smaller.stderr).unwrap();
    assert!(
        stderr.contains(
            "no custom half_len has a continuous certificate covering the full requested limits"
        ),
        "{stderr}"
    );

    let conflict = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.18",
        "--ripple",
        "0.001",
        "--half-len",
        "16",
        "--min-half-len",
    ]);
    assert_eq!(conflict.status.code(), Some(1), "{conflict:?}");
    let stderr = String::from_utf8(conflict.stderr).unwrap();
    assert!(
        stderr.contains("use either --half-len or --min-half-len, not both"),
        "{stderr}"
    );

    // 无法覆盖请求频带时所有抽头都失败。
    let impossible = run(&[
        "design",
        "--up",
        "1",
        "--down",
        "2",
        "--pass",
        "0.4999",
        "--ripple",
        "100",
        "--complex",
        "100",
        "--grid",
        "8",
        "--min-half-len",
    ]);
    assert_eq!(impossible.status.code(), Some(1), "{impossible:?}");
    let stderr = String::from_utf8(impossible.stderr).unwrap();
    assert!(
        stderr.contains(
            "no custom half_len has a continuous certificate covering the full requested limits"
        ),
        "{stderr}"
    );
}
