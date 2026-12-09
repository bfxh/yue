//! 时间层：音乐时间不用浮点。
//!
//! 小节 × 拍 × 分拍是天然的混合进制；三连、五连、七连是分母 3/5/7 的有理数。
//! 这里把速度存成有理数 `num/den`，样本位置用 `i128` 整数运算，
//! 保证长跑时小节边界不漂移。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::fmt;

fn gcd(mut a: i64, mut b: i64) -> i64 {
    a = a.abs();
    b = b.abs();
    while b != 0 {
        let t = a % b;
        a = b;
        b = t;
    }
    if a == 0 {
        1
    } else {
        a
    }
}

/// 有理数，`den > 0` 且已约分。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rational {
    /// 分子。
    pub num: i64,
    /// 分母，恒为正。
    pub den: i64,
}

impl Rational {
    /// 构造并约分。`den` 为 0 时 panic（属于调用方错误）。
    #[must_use]
    pub fn new(num: i64, den: i64) -> Self {
        assert!(den != 0, "denominator must be non-zero");
        let g = gcd(num, den);
        let sign = if den < 0 { -1 } else { 1 };
        Self {
            num: sign * num / g,
            den: sign * den / g,
        }
    }

    /// 整数。
    #[must_use]
    pub fn integer(v: i64) -> Self {
        Self { num: v, den: 1 }
    }

    /// 转 f64，仅用于显示与日志，不参与调度。
    #[must_use]
    pub fn to_f64(self) -> f64 {
        self.num as f64 / self.den as f64
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.den == 1 {
            write!(f, "{}", self.num)
        } else {
            write!(f, "{}/{}", self.num, self.den)
        }
    }
}

/// 速度与拍号。`bpm` 是每分钟四分音符数，可以是小数（如 127.5）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Tempo {
    /// 速度。
    pub bpm: Rational,
    /// 每小节拍数。
    pub beats_per_bar: u32,
    /// 每拍分拍数。
    pub ticks_per_beat: u32,
}

impl Default for Tempo {
    fn default() -> Self {
        Self {
            bpm: Rational::integer(120),
            beats_per_bar: 4,
            ticks_per_beat: 960,
        }
    }
}

impl Tempo {
    /// 构造。
    #[must_use]
    pub fn new(bpm: Rational, beats_per_bar: u32, ticks_per_beat: u32) -> Self {
        assert!(beats_per_bar > 0 && ticks_per_beat > 0);
        Self {
            bpm,
            beats_per_bar,
            ticks_per_beat,
        }
    }

    /// 一拍多少样本；不整除时返回 `None`（说明这条速度在样本栅格上不闭合）。
    #[must_use]
    pub fn samples_per_beat(&self, sample_rate: u32) -> Option<u64> {
        let num = 60i128 * i128::from(sample_rate) * i128::from(self.bpm.den);
        let den = i128::from(self.bpm.num);
        if den <= 0 || num % den != 0 {
            None
        } else {
            Some((num / den) as u64)
        }
    }

    /// 一小节多少样本；不整除时返回 `None`。
    #[must_use]
    pub fn samples_per_bar(&self, sample_rate: u32) -> Option<u64> {
        self.samples_per_beat(sample_rate)
            .and_then(|b| b.checked_mul(u64::from(self.beats_per_bar)))
    }

    /// 给定的 (小节, 拍, 分拍) 换算成样本位置：**向上取整**，
    /// 即返回第一个不早于该边界的样本，保证 ``bar_of_sample(sample_at(b)) == b``。
    #[must_use]
    pub fn sample_at(&self, sample_rate: u32, bar: u64, beat: u32, tick: u32) -> u64 {
        let units = (i128::from(bar) * i128::from(self.beats_per_bar) + i128::from(beat))
            * i128::from(self.ticks_per_beat)
            + i128::from(tick);
        let num = units * 60 * i128::from(self.bpm.den) * i128::from(sample_rate);
        let den = i128::from(self.bpm.num) * i128::from(self.ticks_per_beat);
        let q = num / den;
        let r = num % den;
        let ceiled = if r > 0 { q + 1 } else { q };
        ceiled.max(0) as u64
    }

    /// 样本位置落在第几小节（向下取整）。
    #[must_use]
    pub fn bar_of_sample(&self, sample_rate: u32, sample: u64) -> u64 {
        let beats = i128::from(sample) * i128::from(self.bpm.num) * i128::from(self.ticks_per_beat)
            / (60 * i128::from(self.bpm.den) * i128::from(sample_rate));
        (beats / (i128::from(self.beats_per_bar) * i128::from(self.ticks_per_beat))) as u64
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn rational_normalizes() {
        assert_eq!(Rational::new(4, -8), Rational { num: -1, den: 2 });
        assert_eq!(Rational::new(0, 5), Rational { num: 0, den: 1 });
        assert_eq!(Rational::new(6, 3), Rational { num: 2, den: 1 });
    }

    #[test]
    fn one_bar_at_120_bpm_is_exact_at_48k() {
        let t = Tempo::default();
        assert_eq!(t.samples_per_beat(48_000), Some(24_000));
        assert_eq!(t.samples_per_bar(48_000), Some(96_000));
        assert_eq!(t.sample_at(48_000, 1, 0, 0), 96_000);
    }

    #[test]
    fn one_bar_at_120_bpm_is_exact_at_44k1() {
        let t = Tempo::default();
        assert_eq!(t.samples_per_bar(44_100), Some(88_200));
    }

    #[test]
    fn tempo_100_bpm_bar_is_exact() {
        let t = Tempo::new(Rational::integer(100), 4, 960);
        assert_eq!(t.samples_per_bar(48_000), Some(115_200));
    }

    #[test]
    fn fractional_tempo_ceils_but_never_drifts_more_than_one_sample() {
        let t = Tempo::new(Rational::new(1273, 10), 4, 960);
        for bar in 0..1000u64 {
            let s = t.sample_at(48_000, bar, 0, 0);
            let ideal = bar as f64 * 240.0 / 127.3 * 48_000.0;
            assert!(
                (s as f64 - ideal).abs() < 1.0 + 1e-6,
                "bar {bar}: {s} vs {ideal}"
            );
        }
    }

    #[test]
    fn ten_hours_of_bars_stay_exact() {
        let t = Tempo::default();
        for bar in [0u64, 1, 100, 9_000, 18_000] {
            assert_eq!(t.sample_at(48_000, bar, 0, 0), bar * 96_000);
        }
        assert_eq!(t.sample_at(48_000, 18_000, 0, 0), 10 * 3600 * 48_000);
    }

    #[test]
    fn bar_of_sample_is_inverse_at_exact_boundaries() {
        let t = Tempo::default();
        for bar in 0..100u64 {
            assert_eq!(t.bar_of_sample(48_000, t.sample_at(48_000, bar, 0, 0)), bar);
        }
    }

    #[test]
    fn ticks_subdivide_beat() {
        let t = Tempo::default();
        assert_eq!(t.sample_at(48_000, 0, 0, 480), 12_000);
        assert_eq!(t.sample_at(48_000, 0, 1, 0), 24_000);
    }
}
