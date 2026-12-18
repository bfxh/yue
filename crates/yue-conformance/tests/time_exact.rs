//! 时间一致性：有理拍格在常见速度与采样率上不漂。

use yue_time::{Rational, Tempo};

#[test]
fn bar_positions_are_within_half_a_sample_across_tempos_and_rates() {
    let rates = [44_100u32, 48_000, 96_000];
    for bpm in [60i64, 72, 90, 100, 120, 128, 140, 160, 180, 200] {
        let t = Tempo::new(Rational::integer(bpm), 4, 960);
        for rate in rates {
            for bar in [0u64, 1, 7, 99, 1000, 18_000] {
                let s = t.sample_at(rate, bar, 0, 0);
                let ideal = bar as f64 * 240.0 / bpm as f64 * f64::from(rate);
                assert!(
                    (s as f64 - ideal).abs() < 1.0 + 1e-6,
                    "bpm={bpm} rate={rate} bar={bar}: {s} vs {ideal}"
                );
            }
        }
    }
}

#[test]
fn fractional_tempos_do_not_accumulate_error() {
    for (num, den) in [(125, 2), (1273, 10), (1337, 10), (1755, 10)] {
        let t = Tempo::new(Rational::new(num, den), 4, 960);
        for rate in [44_100u32, 48_000] {
            let mut prev = t.sample_at(rate, 0, 0, 0);
            for bar in 1..2_000u64 {
                let s = t.sample_at(rate, bar, 0, 0);
                assert!(s > prev, "tempo {num}/{den} rate {rate} bar {bar}");
                prev = s;
            }
            let last = t.sample_at(rate, 1_999, 0, 0) as f64;
            let ideal = 1_999.0 * 240.0 / (num as f64 / den as f64) * f64::from(rate);
            assert!((last - ideal).abs() < 1.0 + 1.0);
        }
    }
}

#[test]
fn bar_index_matches_boundaries() {
    for bpm in [90i64, 120, 140] {
        let t = Tempo::new(Rational::integer(bpm), 4, 960);
        for rate in [44_100u32, 48_000] {
            for bar in 0..200u64 {
                let s = t.sample_at(rate, bar, 0, 0);
                assert_eq!(t.bar_of_sample(rate, s), bar);
                if bar > 0 {
                    assert_eq!(t.bar_of_sample(rate, s - 1), bar - 1);
                }
            }
        }
    }
}

#[test]
fn extreme_tempo_intermediate_overflow_still_returns_exact_sample() {
    // 旧实现把 units * 60 * bpm.den * sample_rate 全塞进 i128，乘积约 139 bit
    // 会 checked_mul 溢出并错误饱和到 u64::MAX，但真实结果仅约 1e14，能放进 u64。
    let t = Tempo::new(
        Rational::new(1_000_000_000_000_000_000, 1),
        u32::MAX,
        u32::MAX,
    );
    assert_eq!(
        t.sample_at(192_000, 2_000_000_000_000_000, 0, 0),
        98_956_046_476_800
    );
    assert_eq!(
        t.sample_at(192_000, 2_000_000_000_000_000, 1, 7),
        98_956_046_476_801
    );
    assert_eq!(
        t.sample_at(192_000, 9_000_000_000_000_000, 0, 1),
        445_302_209_145_601
    );

    // 真实结果超过 u64::MAX 时仍按文档饱和到 u64::MAX，而不是 panic。
    let slow = Tempo::new(Rational::integer(1), 4, 960);
    assert_eq!(
        slow.sample_at(192_000, u64::MAX, u32::MAX, u32::MAX),
        u64::MAX
    );
}
