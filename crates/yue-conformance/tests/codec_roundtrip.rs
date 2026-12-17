//! 编解码一致性：RLE 可逆、WAV 读写可逆。

use std::fs;

use yue_codec::{decode_rle, encode_rle, read_wav, write_wav, Wav};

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
        for (index, rec) in encoded[8..].chunks_exact(4).enumerate() {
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
