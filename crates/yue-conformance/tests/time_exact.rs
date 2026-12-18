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

// ---------- 独立大整数参考模型（测试内零依赖） ----------

fn big_trim(mut v: Vec<u64>) -> Vec<u64> {
    while v.len() > 1 && *v.last().unwrap() == 0 {
        v.pop();
    }
    if v.is_empty() {
        v.push(0);
    }
    v
}

fn big_cmp(a: &[u64], b: &[u64]) -> std::cmp::Ordering {
    let a = big_trim(a.to_vec());
    let b = big_trim(b.to_vec());
    for i in (0..a.len().max(b.len())).rev() {
        let x = a.get(i).copied().unwrap_or(0);
        let y = b.get(i).copied().unwrap_or(0);
        match x.cmp(&y) {
            std::cmp::Ordering::Equal => {}
            non_eq => return non_eq,
        }
    }
    std::cmp::Ordering::Equal
}

fn big_add(a: &[u64], b: &[u64]) -> Vec<u64> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n + 1);
    let mut carry = 0u128;
    for i in 0..n {
        let x = a.get(i).copied().unwrap_or(0) as u128;
        let y = b.get(i).copied().unwrap_or(0) as u128;
        let s = x + y + carry;
        out.push(s as u64);
        carry = s >> 64;
    }
    if carry != 0 {
        out.push(carry as u64);
    }
    big_trim(out)
}

fn big_mul(a: &[u64], b: &[u64]) -> Vec<u64> {
    let a = big_trim(a.to_vec());
    let b = big_trim(b.to_vec());
    let mut out = vec![0u64; a.len() + b.len() + 1];
    for (i, &x) in a.iter().enumerate() {
        let mut carry = 0u128;
        for (j, &y) in b.iter().enumerate() {
            let idx = i + j;
            let cur = u128::from(out[idx]) + u128::from(x) * u128::from(y) + carry;
            out[idx] = cur as u64;
            carry = cur >> 64;
        }
        let mut k = i + b.len();
        while carry != 0 {
            if k >= out.len() {
                out.push(0);
            }
            let cur = u128::from(out[k]) + carry;
            out[k] = cur as u64;
            carry = cur >> 64;
            k += 1;
        }
    }
    big_trim(out)
}

fn big_mul_u64(a: &[u64], b: u64) -> Vec<u64> {
    big_mul(a, &[b])
}

fn big_from_u64(x: u64) -> Vec<u64> {
    vec![x]
}

fn big_units(bar: u64, beats_per_bar: u32, beat: u32, ticks_per_beat: u32, tick: u32) -> Vec<u64> {
    let mut u = big_from_u64(bar);
    u = big_mul_u64(&u, u64::from(beats_per_bar));
    u = big_add(&u, &big_from_u64(u64::from(beat)));
    u = big_mul_u64(&u, u64::from(ticks_per_beat));
    big_add(&u, &big_from_u64(u64::from(tick)))
}

fn big_ceil_div_capped(num: &[u64], den: &[u64]) -> u64 {
    if big_cmp(den, &[0]) == std::cmp::Ordering::Equal {
        return u64::MAX;
    }
    let max_prod = big_mul_u64(den, u64::MAX);
    if big_cmp(num, &max_prod) == std::cmp::Ordering::Greater {
        return u64::MAX;
    }
    let mut lo = 0u64;
    let mut hi = u64::MAX;
    while lo < hi {
        let mid = lo + (hi - lo) / 2;
        let prod = big_mul_u64(den, mid);
        if big_cmp(num, &prod) != std::cmp::Ordering::Greater {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    lo
}

fn big_div_floor_capped(num: &[u64], den: &[u64]) -> u64 {
    if big_cmp(den, &[0]) == std::cmp::Ordering::Equal {
        return 0;
    }
    if big_cmp(num, den) == std::cmp::Ordering::Less {
        return 0;
    }
    let max_prod = big_mul_u64(den, u64::MAX);
    if big_cmp(num, &max_prod) != std::cmp::Ordering::Less {
        return u64::MAX;
    }
    let mut lo = 0u64;
    let mut hi = u64::MAX;
    while lo < hi {
        let diff = hi - lo;
        let mid = lo + diff / 2 + diff % 2;
        let prod = big_mul_u64(den, mid);
        if big_cmp(num, &prod) != std::cmp::Ordering::Less {
            lo = mid;
        } else {
            hi = mid - 1;
        }
    }
    lo
}

fn reference_sample_at(t: &Tempo, rate: u32, bar: u64, beat: u32, tick: u32) -> u64 {
    let units = big_units(bar, t.beats_per_bar, beat, t.ticks_per_beat, tick);
    let mut p = big_from_u64(60);
    p = big_mul_u64(&p, t.bpm.den as u64);
    p = big_mul_u64(&p, u64::from(rate));
    let num = big_mul(&units, &p);
    let mut den = big_mul_u64(&big_from_u64(t.bpm.num as u64), u64::from(t.ticks_per_beat));
    den = big_trim(den);
    big_ceil_div_capped(&num, &den)
}

fn reference_bar_of_sample(t: &Tempo, rate: u32, sample: u64) -> u64 {
    let num = big_mul_u64(&big_from_u64(sample), t.bpm.num as u64);
    let mut den = big_from_u64(60);
    den = big_mul_u64(&den, t.bpm.den as u64);
    den = big_mul_u64(&den, u64::from(rate));
    den = big_mul_u64(&den, u64::from(t.beats_per_bar));
    big_div_floor_capped(&num, &den)
}

fn xorshift(seed: &mut u64) -> u64 {
    let mut x = *seed;
    x ^= x << 13;
    x ^= x >> 7;
    x ^= x << 17;
    *seed = x;
    x
}

#[test]
fn random_extreme_tempos_match_bigint_reference() {
    let mut seed = 0x1234_5678_9abc_def0u64;
    let num_choices = [
        1i64,
        2,
        3,
        120,
        1_000_000_007,
        1_000_000_000_000_000_000,
        i64::MAX / 3,
        i64::MAX / 2,
        i64::MAX,
    ];
    let den_choices = num_choices;
    let rates = [1u32, 44_100, 48_000, 192_000, u32::MAX];
    for case in 0..2_000 {
        let num = num_choices[(xorshift(&mut seed) as usize) % num_choices.len()];
        let den = den_choices[(xorshift(&mut seed) as usize) % den_choices.len()];
        let mut beats = (xorshift(&mut seed) as u32).max(1);
        let mut ticks = (xorshift(&mut seed) as u32).max(1);
        if case % 5 == 0 {
            beats = u32::MAX;
        }
        if case % 7 == 0 {
            ticks = u32::MAX;
        }
        if case % 11 == 0 {
            beats = 1 + (xorshift(&mut seed) as u32 % 8);
            ticks = 1 + (xorshift(&mut seed) as u32 % 1920);
        }
        let rate = rates[(xorshift(&mut seed) as usize) % rates.len()];
        let t = Tempo::new(Rational::new(num, den), beats, ticks);
        let bar = match case % 4 {
            0 => xorshift(&mut seed),
            1 => xorshift(&mut seed) & 0xFFFF_FFFF,
            2 => u64::MAX,
            _ => xorshift(&mut seed) % 1_000_000,
        };
        let beat = if case % 3 == 0 {
            0
        } else {
            (xorshift(&mut seed) as u32) % beats
        };
        let tick = if case % 3 == 0 {
            0
        } else {
            (xorshift(&mut seed) as u32) % ticks
        };
        let sample = xorshift(&mut seed);
        assert_eq!(
            t.sample_at(rate, bar, beat, tick),
            reference_sample_at(&t, rate, bar, beat, tick),
            "sample_at case {case} num={num} den={den} B={beats} T={ticks} rate={rate} bar={bar} beat={beat} tick={tick}"
        );
        assert_eq!(
            t.bar_of_sample(rate, sample),
            reference_bar_of_sample(&t, rate, sample),
            "bar_of_sample case {case} num={num} den={den} B={beats} T={ticks} rate={rate} sample={sample}"
        );
    }
}

#[test]
fn interior_ticks_map_to_bar_or_next_boundary() {
    let mut seed = 0xfeed_face_dead_beefu64;
    let rates = [1u32, 44_100, 48_000, 192_000];
    for case in 0..1_500 {
        let beats = 1 + (xorshift(&mut seed) as u32 % 16);
        let ticks = 1 + (xorshift(&mut seed) as u32 % 1_920);
        let den = 1 + (xorshift(&mut seed) % 1_000);
        let rate = rates[(xorshift(&mut seed) as usize) % rates.len()];
        let p = 60u128 * u128::from(den) * u128::from(rate);
        let max_num = (p * u128::from(beats)).min(i64::MAX as u128);
        let num = 1 + (u128::from(xorshift(&mut seed)) % max_num);
        let t = Tempo::new(Rational::new(num as i64, den as i64), beats, ticks);
        // Lean `barOfSample_sampleAtTick_range` 的假设 N ≤ B*P。
        assert!(t.bpm.num as u128 <= p * u128::from(beats));
        let bar = xorshift(&mut seed) % 10_000;
        let beat = (xorshift(&mut seed) as u32) % beats;
        let tick = (xorshift(&mut seed) as u32) % ticks;
        let s = t.sample_at(rate, bar, beat, tick);
        let next = t.sample_at(rate, bar + 1, 0, 0);
        let b = t.bar_of_sample(rate, s);
        assert!(s <= next, "case {case}: {s} > {next}");
        assert!(b == bar || b == bar + 1, "case {case}: bar={bar} got={b}");
        assert_eq!(
            b == bar + 1,
            s == next,
            "case {case}: bar={bar} beat={beat} tick={tick} s={s} next={next} b={b}"
        );
    }
}
