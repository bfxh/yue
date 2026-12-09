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
