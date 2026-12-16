//! 重采样器随机化一致性：任意合法比例、任意分块方式与整块处理逐样本一致。

use yue_core::ONE;
use yue_resample::Resampler;

fn next(state: &mut u64) -> u64 {
    *state = state
        .wrapping_mul(6364136223846793005)
        .wrapping_add(1442695040888963407);
    *state >> 16
}

#[test]
fn chunked_matches_whole_for_random_ratios_and_signals() {
    let mut state = 0x5eed_1234_5678_9abc_u64;
    let mut cases = 0usize;
    for up in 1..=6u32 {
        for down in 1..=6u32 {
            let half = 2 + (next(&mut state) % 7) as usize;
            let len = 20 + (next(&mut state) % 180) as usize;
            let input: Vec<i32> = (0..len)
                .map(|_| {
                    let span = 2 * i64::from(ONE) + 1;
                    ((next(&mut state) % span as u64) as i64 - i64::from(ONE)) as i32
                })
                .collect();

            let mut whole = Resampler::with_half_len(up, down, half).unwrap();
            let cap = whole.output_capacity(len).unwrap();
            let mut whole_out = vec![0; cap + 4];
            let n1 = whole.process_into(&input, &mut whole_out).unwrap();
            let mut tail = vec![0; 64];
            let n2 = whole.flush_into(&mut tail).unwrap();
            whole_out.truncate(n1);
            whole_out.extend_from_slice(&tail[..n2]);

            let mut chunked = Resampler::with_half_len(up, down, half).unwrap();
            let mut got = Vec::new();
            let mut pos = 0usize;
            while pos < len {
                let chunk = 1 + (next(&mut state) % 23) as usize;
                let end = (pos + chunk).min(len);
                let need = chunked.output_capacity(end - pos).unwrap();
                let mut buf = vec![0; need];
                let n = chunked.process_into(&input[pos..end], &mut buf).unwrap();
                got.extend_from_slice(&buf[..n]);
                pos = end;
            }
            let mut tail = vec![0; 64];
            let n = chunked.flush_into(&mut tail).unwrap();
            got.extend_from_slice(&tail[..n]);

            assert_eq!(
                got, whole_out,
                "mismatch up={up} down={down} half={half} len={len}"
            );
            let expected = (len as u128 * u128::from(up)).div_ceil(u128::from(down)) as usize;
            assert_eq!(got.len(), expected, "count up={up} down={down} len={len}");
            cases += 1;
        }
    }
    assert_eq!(cases, 36);
}
