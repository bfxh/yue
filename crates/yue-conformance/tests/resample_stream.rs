//! 重采样器随机化一致性：任意合法比例、任意分块方式与整块处理逐样本一致。

use yue_core::ONE;
use yue_resample::{ResampleQuality, Resampler};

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

#[test]
fn quality_presets_are_chunking_invariant() {
    let mut state = 0x71a1_17e5_0bad_c0de_u64;
    let qualities = [
        ResampleQuality::Draft,
        ResampleQuality::Standard,
        ResampleQuality::High,
        ResampleQuality::Ultra,
    ];
    let ratios = [(147u32, 160u32), (160, 147), (1, 2), (3, 4), (7, 5)];
    for (up, down) in ratios {
        for quality in qualities {
            let (u, d, half) = Resampler::plan_quality(up, down, quality).unwrap();
            let taps = 2 * half + 1;
            assert_eq!(
                Resampler::quality_work_samples(up, down, quality).unwrap(),
                u as usize * taps + taps
            );
            let len = 180 + (next(&mut state) % 90) as usize;
            let input: Vec<i32> = (0..len)
                .map(|_| {
                    let span = 2 * i64::from(ONE) + 1;
                    ((next(&mut state) % span as u64) as i64 - i64::from(ONE)) as i32
                })
                .collect();
            let total = (len as u128 * u128::from(u)).div_ceil(u128::from(d)) as usize;

            let mut whole = Resampler::with_quality(up, down, quality).unwrap();
            let cap = whole.output_capacity(len).unwrap();
            let mut whole_out = vec![0; cap];
            let n = whole.process_into(&input, &mut whole_out).unwrap();
            whole_out.truncate(n);
            let mut tail = vec![0; total - whole_out.len()];
            let m = whole.flush_into(&mut tail).unwrap();
            whole_out.extend_from_slice(&tail[..m]);
            assert_eq!(whole_out.len(), total);

            let mut chunked = Resampler::with_quality(up, down, quality).unwrap();
            let mut got = Vec::new();
            let mut pos = 0;
            while pos < len {
                let chunk = 1 + (next(&mut state) % 37) as usize;
                let end = (pos + chunk).min(len);
                let need = chunked.output_capacity(end - pos).unwrap();
                let mut buf = vec![0; need];
                let written = chunked.process_into(&input[pos..end], &mut buf).unwrap();
                assert_eq!(written, need);
                got.extend_from_slice(&buf);
                pos = end;
            }
            let mut tail = vec![0; total - got.len()];
            let written = chunked.flush_into(&mut tail).unwrap();
            assert_eq!(written, tail.len());
            got.extend_from_slice(&tail);
            assert_eq!(
                got, whole_out,
                "mismatch up={up} down={down} quality={quality:?} half={half}"
            );
        }
    }
}

#[test]
fn running_output_counts_match_independent_ready_formula() {
    fn ready(up: u64, down: u64, half: usize, in_count: u64) -> u64 {
        let usable = in_count.saturating_sub(half as u64);
        if usable == 0 {
            0
        } else {
            let numer = u128::from(usable) * u128::from(up);
            let denom = u128::from(down);
            u64::try_from(numer.div_ceil(denom)).unwrap()
        }
    }

    let mut state = 0x0ddc_0ffe_ebad_f00d_u64;
    let ratios = [
        (1u32, 1u32),
        (3, 2),
        (2, 3),
        (5, 4),
        (7, 5),
        (16, 9),
        (13, 11),
        (1, 9),
        (9, 1),
    ];
    for (up, down) in ratios {
        for half in [1usize, 2, 5, 8] {
            let len = 90 + (next(&mut state) % 70) as usize;
            let input: Vec<i32> = (0..len)
                .map(|_| {
                    let span = 2 * i64::from(ONE) + 1;
                    ((next(&mut state) % span as u64) as i64 - i64::from(ONE)) as i32
                })
                .collect();
            let mut r = Resampler::with_half_len(up, down, half).unwrap();
            let (u, d) = (u64::from(r.up()), u64::from(r.down()));
            let mut pos = 0usize;
            while pos < len {
                let chunk = (1 + (next(&mut state) % 19) as usize).min(len - pos);
                let before_in = r.total_input_samples();
                let before_out = r.total_output_samples();
                let after_in = before_in + chunk as u64;
                let expected_total = ready(u, d, half, after_in);
                assert_eq!(
                    r.output_capacity(chunk).unwrap(),
                    (expected_total - before_out) as usize,
                    "capacity up={up} down={down} half={half} at {before_in}"
                );
                let mut buf = vec![0; r.output_capacity(chunk).unwrap()];
                let n = r.process_into(&input[pos..pos + chunk], &mut buf).unwrap();
                assert_eq!(n as u64, expected_total - before_out);
                assert_eq!(r.total_input_samples(), after_in);
                assert_eq!(r.total_output_samples(), expected_total);
                pos += chunk;
            }
            let before_out = r.total_output_samples();
            let mut tail = vec![0; 256];
            let n = r.flush_into(&mut tail).unwrap();
            let expected_final = (len as u128 * u128::from(up)).div_ceil(u128::from(down)) as u64;
            assert_eq!(before_out + n as u64, expected_final);
            assert_eq!(r.total_input_samples(), (len + half) as u64);
            assert_eq!(r.total_output_samples(), expected_final);
            assert_eq!(r.flush_into(&mut tail).unwrap(), 0);
        }
    }
}
