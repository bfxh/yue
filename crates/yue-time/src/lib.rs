//! 时间层：音乐时间不用浮点。
//!
//! 小节 × 拍 × 分拍是天然的混合进制；三连、五连、七连是分母 3/5/7 的有理数。
//! 这里把速度存成有理数 `num/den`，样本位置用 `i128` 整数运算，
//! 保证长跑时小节边界不漂移。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::fmt;

fn gcd(mut a: i128, mut b: i128) -> i128 {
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
    /// 构造并约分。
    ///
    /// # Panics
    ///
    /// `den` 为 0，或约分后的分子/分母无法用 `i64` 表示（例如
    /// `Rational::new(i64::MIN, -1)`、`Rational::new(1, i64::MIN)`）时 panic。
    /// 使用 `i128` 中间量，不会在 `i64::MIN.abs()` 或符号翻转时静默回绕。
    #[must_use]
    pub fn new(num: i64, den: i64) -> Self {
        assert!(den != 0, "denominator must be non-zero");
        let g = gcd(i128::from(num), i128::from(den));
        let sign = if den < 0 { -1i128 } else { 1i128 };
        let reduced_num = sign * i128::from(num) / g;
        let reduced_den = sign * i128::from(den) / g;
        assert!(
            reduced_num >= i128::from(i64::MIN)
                && reduced_num <= i128::from(i64::MAX)
                && reduced_den > 0
                && reduced_den <= i128::from(i64::MAX),
            "rational out of i64 range"
        );
        Self {
            num: reduced_num as i64,
            den: reduced_den as i64,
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

/// 256 位无符号整数，仅用于 `sample_at` 的精确有理性计算。
///
/// 旧实现把 `units * 60 * bpm.den * sample_rate` 直接塞进 `i128`，即使最终
/// 取整结果很小（例如 `ticks_per_beat` 与 `bpm.num` 约掉后能放进 `u64`），
/// 中间乘积也可能超过 `i128` 而错误饱和。这里先构造精确的 256 位分子，
/// 再用二分求最小的 `q` 使 `q * den >= num`，从而得到准确的上取整。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct Wide256([u64; 4]);

impl Wide256 {
    fn from_u128(value: u128) -> Self {
        Self([value as u64, (value >> 64) as u64, 0, 0])
    }

    fn mul_small(self, factor: u64) -> Option<Self> {
        let mut limbs = [0u64; 4];
        let mut carry = 0u128;
        let mut i = 0;
        while i < 4 {
            let value = u128::from(self.0[i]) * u128::from(factor) + carry;
            limbs[i] = value as u64;
            carry = value >> 64;
            i += 1;
        }
        if carry == 0 {
            Some(Self(limbs))
        } else {
            None
        }
    }

    fn mul_u64_u128(a: u64, b: u128) -> Self {
        let a = u128::from(a);
        let p0 = a * u128::from(b as u64);
        let p1 = a * u128::from((b >> 64) as u64);
        let limb0 = p0 as u64;
        let mid = (p0 >> 64) + u128::from(p1 as u64);
        let limb1 = mid as u64;
        let high = (p1 >> 64) + (mid >> 64);
        let limb2 = high as u64;
        let limb3 = (high >> 64) as u64;
        Self([limb0, limb1, limb2, limb3])
    }

    fn le(self, other: Self) -> bool {
        let mut i = 3;
        loop {
            if self.0[i] != other.0[i] {
                return self.0[i] < other.0[i];
            }
            if i == 0 {
                return true;
            }
            i -= 1;
        }
    }
}

fn ceil_div_u256_capped(num: Wide256, den: u128) -> u64 {
    if den == 0 {
        return u64::MAX;
    }
    let max = u128::from(u64::MAX);
    let mut lo = 0u128;
    let mut hi = max;
    while lo < hi {
        let mid = (lo + hi) / 2;
        let product = Wide256::mul_u64_u128(mid as u64, den);
        if num.le(product) {
            hi = mid;
        } else {
            lo = mid + 1;
        }
    }
    if lo > max {
        return u64::MAX;
    }
    let product = Wide256::mul_u64_u128(lo as u64, den);
    if num.le(product) {
        lo as u64
    } else {
        u64::MAX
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

    /// 一拍多少样本；不整除或结果超出 `u64` 可表示范围时返回 `None`。
    #[must_use]
    pub fn samples_per_beat(&self, sample_rate: u32) -> Option<u64> {
        let num = 60i128 * i128::from(sample_rate) * i128::from(self.bpm.den);
        let den = i128::from(self.bpm.num);
        if den <= 0 || num % den != 0 {
            None
        } else {
            u64::try_from(num / den).ok()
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
    ///
    /// 退化输入（采样率/拍号/分拍/速度为 0 或非正）返回 0；内部用 256 位无符号
    /// 精确乘积计算，不会因 `ticks_per_beat` / `bpm` 的中间放大而误饱和；只有真实
    /// 取整结果超出 `u64` 可表示范围时才饱和到 `u64::MAX`，不 panic。
    #[must_use]
    pub fn sample_at(&self, sample_rate: u32, bar: u64, beat: u32, tick: u32) -> u64 {
        if sample_rate == 0
            || self.beats_per_bar == 0
            || self.ticks_per_beat == 0
            || self.bpm.num <= 0
            || self.bpm.den <= 0
        {
            return 0;
        }
        let compute = || -> Option<u64> {
            let bars = u128::from(bar)
                .checked_mul(u128::from(self.beats_per_bar))?
                .checked_add(u128::from(beat))?;
            let units = bars
                .checked_mul(u128::from(self.ticks_per_beat))?
                .checked_add(u128::from(tick))?;
            if units == 0 {
                return Some(0);
            }
            let den = u128::from(self.ticks_per_beat)
                .checked_mul(u128::from(u64::try_from(self.bpm.num).ok()?))?;
            if den == 0 {
                return Some(0);
            }
            let numerator = Wide256::from_u128(units)
                .mul_small(60)?
                .mul_small(u64::from(sample_rate))?
                .mul_small(u64::try_from(self.bpm.den).ok()?)?;
            Some(ceil_div_u256_capped(numerator, den))
        };
        compute().unwrap_or(u64::MAX)
    }

    /// 样本位置落在第几小节（向下取整）。
    ///
    /// 等价于原公式中先算整拍再除以 `beats_per_bar * ticks_per_beat`；这里约去
    /// `ticks_per_beat` 并用 `u128` 计算，避免极端参数下 `i128` 溢出 panic。
    /// 退化输入返回 0；结果超过 `u64::MAX` 时饱和到 `u64::MAX`。
    #[must_use]
    pub fn bar_of_sample(&self, sample_rate: u32, sample: u64) -> u64 {
        if sample_rate == 0
            || self.beats_per_bar == 0
            || self.ticks_per_beat == 0
            || self.bpm.num <= 0
            || self.bpm.den <= 0
        {
            return 0;
        }
        let num = u128::from(sample) * u128::try_from(self.bpm.num).unwrap_or(0);
        let den = 60u128
            .checked_mul(u128::try_from(self.bpm.den).unwrap_or(0))
            .and_then(|v| v.checked_mul(u128::from(sample_rate)))
            .and_then(|v| v.checked_mul(u128::from(self.beats_per_bar)));
        match den {
            Some(0) => 0,
            Some(d) => u64::try_from(num / d).unwrap_or(u64::MAX),
            None => 0,
        }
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
    fn extremely_slow_tempo_returns_none_instead_of_wrapping() {
        let tiny_bpm = Tempo::new(Rational::new(1, i64::MAX), 4, 960);
        assert_eq!(tiny_bpm.samples_per_beat(48_000), None);
        assert_eq!(tiny_bpm.samples_per_bar(48_000), None);
        let exact_large = Tempo::new(Rational::new(1, 2), 4, 960);
        assert_eq!(exact_large.samples_per_beat(48_000), Some(5_760_000));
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

    #[test]
    fn extreme_rational_and_tempo_inputs_do_not_panic() {
        assert_eq!(
            Rational::new(i64::MIN, 1),
            Rational {
                num: i64::MIN,
                den: 1
            }
        );
        assert_eq!(
            Rational::new(i64::MIN, 2),
            Rational {
                num: i64::MIN / 2,
                den: 1
            }
        );
        let default = Tempo::default();
        assert_eq!(default.bar_of_sample(0, 100), 0);
        let zero_bpm = Tempo {
            bpm: Rational::integer(0),
            beats_per_bar: 4,
            ticks_per_beat: 960,
        };
        assert_eq!(zero_bpm.sample_at(48_000, 1, 0, 0), 0);
        assert_eq!(zero_bpm.bar_of_sample(48_000, 100), 0);
        let zero_fields = Tempo {
            bpm: Rational::integer(120),
            beats_per_bar: 0,
            ticks_per_beat: 0,
        };
        assert_eq!(zero_fields.sample_at(48_000, 1, 0, 0), 0);
        assert_eq!(zero_fields.bar_of_sample(48_000, 100), 0);
        let huge = Tempo {
            bpm: Rational::integer(i64::MAX),
            beats_per_bar: u32::MAX,
            ticks_per_beat: u32::MAX,
        };
        assert_eq!(huge.bar_of_sample(48_000, u64::MAX), u64::MAX);
        let _ = huge.sample_at(48_000, u64::MAX, u32::MAX, u32::MAX);
    }
}
