//! 编解码一致性：RLE 可逆、WAV 读写可逆。

use std::fs;

use yue_codec::{decode_rle, encode_rle, read_wav, write_wav, CodecError, Wav};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

fn tmp(name: &str) -> std::path::PathBuf {
    let mut p = std::env::temp_dir();
    p.push(format!("yue-conf-{}-{name}", std::process::id()));
    p
}

#[test]
fn rle_is_lossless_for_random_runs() {
    let mut seed = 3u64;
    for case in 0..500 {
        let len = (lcg(&mut seed) % 512) as usize;
        let alphabet = 1 + (lcg(&mut seed) % 32);
        let xs: Vec<i16> = (0..len)
            .map(|_| (lcg(&mut seed) % alphabet) as i16 - 8)
            .collect();
        let back = decode_rle(&encode_rle(&xs)).unwrap();
        assert_eq!(back, xs, "case {case}");
    }
}

#[test]
fn rle_long_runs_split_at_65535_with_exact_record_count() {
    for (run_len, expect_records) in [
        (65_534usize, 1usize),
        (65_535, 1),
        (65_536, 2),
        (131_070, 2),
        (131_071, 3),
    ] {
        let xs = vec![1234i16; run_len];
        let encoded = encode_rle(&xs);
        assert_eq!(&encoded[0..4], b"YRL1");
        assert_eq!(
            u32::from_le_bytes([encoded[4], encoded[5], encoded[6], encoded[7]]) as usize,
            run_len
        );
        assert_eq!(encoded.len(), 8 + 4 * expect_records, "len {run_len}");
        let mut total = 0usize;
        for (index, rec) in encoded[8..].as_chunks::<4>().0.iter().enumerate() {
            let run = usize::from(u16::from_le_bytes([rec[0], rec[1]]));
            assert!((1..=65_535).contains(&run), "len {run_len} rec {index}");
            assert_eq!(i16::from_le_bytes([rec[2], rec[3]]), 1234);
            total += run;
        }
        assert_eq!(total, run_len);
        assert_eq!(decode_rle(&encoded).unwrap(), xs, "len {run_len}");
        let mut trailing = encoded.clone();
        trailing.push(0);
        assert!(decode_rle(&trailing).is_err(), "len {run_len}");
    }
}

#[test]
fn rle_rejects_adversarial_headers_and_records() {
    let golden = encode_rle(&[4, 4, 4, -1, -1]);
    let mut bad_magic = golden.clone();
    bad_magic[3] = b'2';
    assert_eq!(decode_rle(&bad_magic), Err(CodecError::BadMagic));

    for short in 0..8 {
        assert_eq!(
            decode_rle(&golden[..short]),
            Err(CodecError::BadMagic),
            "short {short}"
        );
    }

    let mut bad_count = golden.clone();
    bad_count[4..8].copy_from_slice(&u32::MAX.to_le_bytes());
    assert_eq!(decode_rle(&bad_count), Err(CodecError::BadLength));

    let mut zero_run = golden.clone();
    zero_run[8..10].copy_from_slice(&0u16.to_le_bytes());
    assert_eq!(decode_rle(&zero_run), Err(CodecError::BadLength));

    for extra in 1..=3 {
        let mut residue = golden.clone();
        residue.extend(std::iter::repeat_n(0x5a, extra));
        assert_eq!(
            decode_rle(&residue),
            Err(CodecError::BadLength),
            "extra {extra}"
        );
    }

    let mut max_header = Vec::new();
    max_header.extend_from_slice(b"YRL1");
    max_header.extend_from_slice(&131_070u32.to_le_bytes());
    for _ in 0..2 {
        max_header.extend_from_slice(&65_535u16.to_le_bytes());
        max_header.extend_from_slice(&0i16.to_le_bytes());
    }
    assert_eq!(decode_rle(&max_header).unwrap().len(), 131_070);
}

#[test]
fn wav_roundtrip_for_random_buffers() {
    let mut seed = 5u64;
    for case in 0..20 {
        let channels = if case % 2 == 0 { 1 } else { 2 };
        let frames = 1 + (lcg(&mut seed) % 400) as usize;
        let wav = Wav {
            sample_rate: [44_100, 48_000, 96_000][case % 3],
            channels,
            samples: (0..frames * usize::from(channels))
                .map(|_| lcg(&mut seed) as i16)
                .collect(),
        };
        let path = tmp(&format!("{case}.wav"));
        write_wav(&path, &wav).unwrap();
        let back = read_wav(&path).unwrap();
        let _ = fs::remove_file(&path);
        assert_eq!(back, wav, "case {case}");
    }
}
