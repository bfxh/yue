#![forbid(unsafe_code)]

//! 任意多相 FIR 设计的精确整数连续频带证书。
//!
//! 这里实现与 `research/resample-error-bound/Fir/Certificate.lean` 中
//! `passOKG` / `stopOKG` 完全对应的整数判定：所有中间量使用任意精度整数，
//! 不做浮点近似。证书生成器只负责挑选覆盖参数与整数容差；是否成立完全由
//! 精确整数检查决定。

use yue_core::ONE;

use crate::{CertifiedStopband, DesignSpec, Rational, SpecCheck};

/// 证书频带量化分母（2^12）。通带向下、阻带向上取整到该网格。
const BAND_SCALE: u64 = 4096;
/// 通带覆盖参数允许的最大分母。
const MAX_PASS_COVER_DEN: u64 = 128;
/// 阻带覆盖参数允许的最大分母。
const MAX_STOP_COVER_DEN: u64 = 2048;
/// 复误差界的有理分母。
const ERROR_SCALE: u64 = 1_000_000;
/// 纹波与阻带幅度分母的搜索上限。
const MAX_GAIN_DEN: u64 = 1_000_000_000;
/// 证书参数估计的浮点网格点数。
const ESTIMATE_GRID: usize = 65;

/// 一张连续证书在当前请求频带下可证明的最紧容差（以 `f64` 表示）。
///
/// 这三个值都是证书界向上取整到 `f64` 的结果，因此作为
/// [`DesignSpec`] 容差时可保证 [`ContinuousCertificate::check_spec`] 的相应项通过。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SuggestedTolerances {
    /// 可接受的最大通带纹波。
    pub max_passband_ripple: f64,
    /// 可接受的最大通带复误差。
    pub max_passband_complex_error: f64,
    /// 可接受的最大阻带增益；证书未保护阻带时为 `None`。
    pub max_stopband_gain: Option<f64>,
}

/// 给定多相 FIR 表的精确连续频带证书。
///
/// 与 [`crate::DesignCertificate`] 的三套冻结默认设计不同，该证书由
/// [`crate::Resampler::continuous_certificate`] 针对当前实例的整数系数表现场生成：
/// 对每个相位检查 `passOKG`（以及可选的 `stopOKG`）整数谓词。频带以输入采样率
/// 归一化；通带/阻带边界是请求频带内的量化子区间（通带向下、阻带向上取整到
/// `1/4096` 周期/样本），界适用于连续区间内的所有频率，而不是有限网格采样。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ContinuousCertificate {
    /// 约分后的输出/输入速率分子。
    pub up: u32,
    /// 约分后的输出/输入速率分母。
    pub down: u32,
    /// 单边抽头数。
    pub half_len: usize,
    /// 已证通带上界（含），周期/输入样本；不超过请求值。
    pub passband_high_cycles_per_sample: Rational,
    /// 通带幅度纹波上界。
    pub passband_ripple_bound: Rational,
    /// 通带复误差上界。
    pub passband_complex_error_bound: Rational,
    /// 通带去相位响应导数模上界。
    pub passband_derivative_bound: Rational,
    /// 已证保护阻带；未请求或未能证明时为 `None`（后者整体返回 `None`）。
    pub stopband: Option<CertifiedStopband>,
}

impl ContinuousCertificate {
    /// 通带上界在给定输入采样率下对应的 Hz。
    #[must_use]
    pub fn passband_high_hz(&self, input_sample_rate: u32) -> f64 {
        self.passband_high_cycles_per_sample
            .scaled(input_sample_rate)
    }

    /// 保护阻带下界（Hz）。
    #[must_use]
    pub fn stopband_low_hz(&self, input_sample_rate: u32) -> Option<f64> {
        self.stopband
            .map(|band| band.low_cycles_per_sample.scaled(input_sample_rate))
    }

    /// 保护阻带上界（Hz）。
    #[must_use]
    pub fn stopband_high_hz(&self, input_sample_rate: u32) -> Option<f64> {
        self.stopband
            .map(|band| band.high_cycles_per_sample.scaled(input_sample_rate))
    }

    /// 逐项检查该证书是否覆盖并满足 `spec` 的完整请求。
    ///
    /// 比较按 IEEE-754 二进制值展开，不引入新的浮点舍入。这里不重新检查
    /// `up`/`down`/`half_len`，调用方需确保证书与设计匹配。
    #[must_use]
    pub fn check_spec(&self, spec: &DesignSpec) -> SpecCheck {
        let passband_covered = self
            .passband_high_cycles_per_sample
            .ge_f64(spec.passband_cycles_per_sample);
        let ripple_ok = self.passband_ripple_bound.le_f64(spec.max_passband_ripple);
        let complex_ok = spec
            .max_passband_complex_error
            .is_none_or(|limit| self.passband_complex_error_bound.le_f64(limit));
        let (stopband_covered, stopband_amplitude_ok) = match (self.stopband, spec.stopband) {
            (None, None) => (true, true),
            (Some(certified), Some(requested)) => (
                certified
                    .low_cycles_per_sample
                    .le_f64(requested.cycles_per_sample),
                certified.amplitude_bound.le_f64(requested.max_gain),
            ),
            _ => (false, false),
        };
        SpecCheck {
            passband_covered,
            ripple_ok,
            complex_ok,
            stopband_covered,
            stopband_amplitude_ok,
        }
    }

    /// 判断该证书是否覆盖并满足 `spec` 的完整请求。
    ///
    /// 等价于 `self.check_spec(spec).all_ok()`。
    #[must_use]
    pub fn covers_spec(&self, spec: &DesignSpec) -> bool {
        self.check_spec(spec).all_ok()
    }

    /// 返回证书可证明的最紧容差（证书界向上取整到 `f64`）。
    ///
    /// 配合原请求的通带/阻带边界（证书已覆盖这些边界）即可构造一个被该证书
    /// 满足的 [`DesignSpec`]；若想验证实例本身，可把结果填回规格后调用
    /// [`crate::Resampler::verify_spec`]。
    #[must_use]
    pub fn suggested_tolerances(&self) -> SuggestedTolerances {
        SuggestedTolerances {
            max_passband_ripple: self.passband_ripple_bound.upper_f64(),
            max_passband_complex_error: self.passband_complex_error_bound.upper_f64(),
            max_stopband_gain: self.stopband.map(|band| band.amplitude_bound.upper_f64()),
        }
    }
}

/// 有符号任意精度整数（符号 + 小端 32 位肢）。
#[derive(Clone, Debug, PartialEq, Eq)]
struct BigInt {
    neg: bool,
    limbs: Vec<u32>,
}

impl BigInt {
    fn zero() -> Self {
        Self {
            neg: false,
            limbs: Vec::new(),
        }
    }

    fn one() -> Self {
        Self {
            neg: false,
            limbs: vec![1],
        }
    }

    fn from_u64(value: u64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let mut limbs = vec![value as u32];
        let high = (value >> 32) as u32;
        if high != 0 {
            limbs.push(high);
        }
        Self { neg: false, limbs }
    }

    fn from_i64(value: i64) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let magnitude = value.unsigned_abs();
        let mut limbs = vec![magnitude as u32];
        let high = (magnitude >> 32) as u32;
        if high != 0 {
            limbs.push(high);
        }
        Self {
            neg: value < 0,
            limbs,
        }
    }

    fn from_i128(value: i128) -> Self {
        if value == 0 {
            return Self::zero();
        }
        let magnitude = value.unsigned_abs();
        let mut limbs = Vec::with_capacity(4);
        for shift in [0, 32, 64, 96] {
            limbs.push(((magnitude >> shift) & 0xffff_ffff) as u32);
        }
        while limbs.last() == Some(&0) {
            limbs.pop();
        }
        Self {
            neg: value < 0,
            limbs,
        }
    }

    fn is_zero(&self) -> bool {
        self.limbs.is_empty()
    }

    fn is_positive(&self) -> bool {
        !self.neg && !self.limbs.is_empty()
    }

    fn negated(&self) -> Self {
        if self.is_zero() {
            Self::zero()
        } else {
            Self {
                neg: !self.neg,
                limbs: self.limbs.clone(),
            }
        }
    }

    fn abs(&self) -> Self {
        Self {
            neg: false,
            limbs: self.limbs.clone(),
        }
    }

    fn cmp_abs(&self, other: &Self) -> std::cmp::Ordering {
        match self.limbs.len().cmp(&other.limbs.len()) {
            std::cmp::Ordering::Equal => self.limbs.iter().rev().cmp(other.limbs.iter().rev()),
            ordering => ordering,
        }
    }

    fn cmp_signed(&self, other: &Self) -> std::cmp::Ordering {
        if self.neg != other.neg {
            if self.is_zero() && other.is_zero() {
                std::cmp::Ordering::Equal
            } else if self.neg {
                std::cmp::Ordering::Less
            } else {
                std::cmp::Ordering::Greater
            }
        } else if self.neg {
            other.cmp_abs(self)
        } else {
            self.cmp_abs(other)
        }
    }

    fn le(&self, other: &Self) -> bool {
        !matches!(self.cmp_signed(other), std::cmp::Ordering::Greater)
    }

    fn add_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let n = a.len().max(b.len());
        let mut out = Vec::with_capacity(n + 1);
        let mut carry = 0u64;
        for i in 0..n {
            let x = u64::from(a.get(i).copied().unwrap_or(0))
                + u64::from(b.get(i).copied().unwrap_or(0))
                + carry;
            out.push(x as u32);
            carry = x >> 32;
        }
        if carry != 0 {
            out.push(carry as u32);
        }
        out
    }

    fn sub_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        let mut out = Vec::with_capacity(a.len());
        let mut borrow = 0i64;
        for (i, &limb) in a.iter().enumerate() {
            let mut diff = i64::from(limb) - i64::from(b.get(i).copied().unwrap_or(0)) - borrow;
            if diff < 0 {
                diff += 1i64 << 32;
                borrow = 1;
            } else {
                borrow = 0;
            }
            out.push(diff as u32);
        }
        // 调用方保证 |a| >= |b|。
        debug_assert_eq!(borrow, 0);
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn add(&self, other: &Self) -> Self {
        if self.neg == other.neg {
            let limbs = Self::add_mag(&self.limbs, &other.limbs);
            if limbs.is_empty() {
                Self::zero()
            } else {
                Self {
                    neg: self.neg,
                    limbs,
                }
            }
        } else {
            match self.cmp_abs(other) {
                std::cmp::Ordering::Less => {
                    let limbs = Self::sub_mag(&other.limbs, &self.limbs);
                    if limbs.is_empty() {
                        Self::zero()
                    } else {
                        Self {
                            neg: other.neg,
                            limbs,
                        }
                    }
                }
                std::cmp::Ordering::Greater => {
                    let limbs = Self::sub_mag(&self.limbs, &other.limbs);
                    if limbs.is_empty() {
                        Self::zero()
                    } else {
                        Self {
                            neg: self.neg,
                            limbs,
                        }
                    }
                }
                std::cmp::Ordering::Equal => Self::zero(),
            }
        }
    }

    fn sub(&self, other: &Self) -> Self {
        self.add(&other.negated())
    }

    fn mul_mag(a: &[u32], b: &[u32]) -> Vec<u32> {
        if a.is_empty() || b.is_empty() {
            return Vec::new();
        }
        let mut out = vec![0u32; a.len() + b.len()];
        for (i, &x) in a.iter().enumerate() {
            let mut carry = 0u64;
            for (j, &y) in b.iter().enumerate() {
                let k = i + j;
                let total = u64::from(out[k]) + u64::from(x) * u64::from(y) + carry;
                out[k] = total as u32;
                carry = total >> 32;
            }
            let mut k = i + b.len();
            while carry != 0 {
                if k >= out.len() {
                    out.push(0);
                }
                let total = u64::from(out[k]) + carry;
                out[k] = total as u32;
                carry = total >> 32;
                k += 1;
            }
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        out
    }

    fn mul(&self, other: &Self) -> Self {
        if self.is_zero() || other.is_zero() {
            return Self::zero();
        }
        let limbs = Self::mul_mag(&self.limbs, &other.limbs);
        Self {
            neg: self.neg != other.neg,
            limbs,
        }
    }

    fn mul_i64(&self, factor: i64) -> Self {
        if self.is_zero() || factor == 0 {
            return Self::zero();
        }
        let magnitude = factor.unsigned_abs();
        let mut out = Vec::with_capacity(self.limbs.len() + 2);
        let mut carry = 0u128;
        for &limb in &self.limbs {
            let total = u128::from(limb) * u128::from(magnitude) + carry;
            out.push(total as u32);
            carry = total >> 32;
        }
        while carry != 0 {
            out.push(carry as u32);
            carry >>= 32;
        }
        while out.last() == Some(&0) {
            out.pop();
        }
        if out.is_empty() {
            return Self::zero();
        }
        Self {
            neg: self.neg != (factor < 0),
            limbs: out,
        }
    }
}

fn combine(a: &[BigInt], b: &[BigInt]) -> Vec<BigInt> {
    let n = a.len().max(b.len());
    let mut out = Vec::with_capacity(n);
    for i in 0..n {
        match (a.get(i), b.get(i)) {
            (Some(x), Some(y)) => out.push(x.add(y)),
            (Some(x), None) | (None, Some(x)) => out.push(x.clone()),
            (None, None) => {}
        }
    }
    out
}

fn times_i64(p: &[BigInt], factor: i64) -> Vec<BigInt> {
    p.iter().map(|x| x.mul_i64(factor)).collect()
}

fn sweep(b: i64, r: i64, p: &[BigInt]) -> Vec<BigInt> {
    let n = p.len();
    if n == 0 {
        return Vec::new();
    }
    let mut out = Vec::with_capacity(n + 1);
    for i in 0..=n {
        let mut value = if i < n {
            p[i].mul_i64(2 * b)
        } else {
            BigInt::zero()
        };
        let adjacent_term = match i {
            0 => {
                if n >= 2 {
                    p[1].mul_i64(r)
                } else {
                    BigInt::zero()
                }
            }
            1 => {
                let mut term = p[0].mul_i64(2 * r);
                if n >= 3 {
                    term = term.add(&p[2].mul_i64(r));
                }
                term
            }
            _ => {
                let mut term = p[i - 1].mul_i64(r);
                if i + 1 < n {
                    term = term.add(&p[i + 1].mul_i64(r));
                }
                term
            }
        };
        value = value.add(&adjacent_term);
        out.push(value);
    }
    out
}

fn backward(b: i64, r: i64, d: i64, xs: &[BigInt]) -> (BigInt, Vec<BigInt>, Vec<BigInt>) {
    let Some((a, rest)) = xs.split_first() else {
        return (BigInt::one(), Vec::new(), Vec::new());
    };
    let (s, p, q) = backward(b, r, d, rest);
    let ds = s.mul_i64(d);
    let coeff = ds.mul(a);
    let swept = sweep(b, r, &p);
    let neg_q = times_i64(&q, -d);
    let inner = combine(&swept, &neg_q);
    let next_p = combine(&[coeff], &inner);
    let next_q = times_i64(&p, d);
    (ds, next_p, next_q)
}

fn autocorr_lags_i128(xs: &[i128]) -> Vec<i128> {
    let n = xs.len();
    let mut lags = Vec::with_capacity(n.saturating_sub(1));
    for lag in 1..n {
        let mut sum = 0i128;
        for i in 0..n - lag {
            sum += xs[i] * xs[i + lag];
        }
        lags.push(sum);
    }
    lags
}

fn energy0_i128(xs: &[i128]) -> i128 {
    let mut sum = 0i128;
    for &x in xs {
        sum += x * x;
    }
    sum
}

struct PreparedPower {
    ds: BigInt,
    first: BigInt,
    tail_mass: BigInt,
    energy: BigInt,
}

impl PreparedPower {
    fn prepare(b: i64, r: i64, d: i64, lags: &[BigInt], energy: BigInt) -> Option<Self> {
        if d <= 0 {
            return None;
        }
        let (s, p, q) = backward(b, r, d, lags);
        let ds = s.mul_i64(d);
        let swept = sweep(b, r, &p);
        let neg_q = times_i64(&q, -2 * d);
        let inner = combine(&swept, &neg_q);
        let mut inner = inner.into_iter();
        let first = inner.next().unwrap_or_else(BigInt::zero);
        let mut tail_mass = BigInt::zero();
        for value in inner {
            tail_mass = tail_mass.add(&value.abs());
        }
        Some(Self {
            ds,
            first,
            tail_mass,
            energy,
        })
    }

    fn ok(&self, goal: &BigInt, tolerance: &BigInt, den: &BigInt) -> bool {
        if !self.ds.is_positive() || !den.is_positive() {
            return false;
        }
        let term0 = self.ds.mul(&self.energy.sub(goal));
        let first_total = term0.add(&self.first);
        let mass = first_total.abs().add(&self.tail_mass);
        let lhs = den.mul(&mass);
        let rhs = tolerance.mul(&self.ds);
        lhs.le(&rhs)
    }
}

fn lags_to_big(lags: &[i128]) -> Vec<BigInt> {
    lags.iter().copied().map(BigInt::from_i128).collect()
}

struct PassPhase {
    ripple: PreparedPower,
    slope: PreparedPower,
}

fn prepare_pass_phase(
    up: u32,
    half: usize,
    phase: u32,
    row: &[i32],
    b: i64,
    r: i64,
    d: i64,
) -> Option<PassPhase> {
    let row_i128: Vec<i128> = row.iter().map(|&value| i128::from(value)).collect();
    let ripple_lags = autocorr_lags_i128(&row_i128);
    let ripple_energy = energy0_i128(&row_i128);
    let ripple = PreparedPower::prepare(
        b,
        r,
        d,
        &lags_to_big(&ripple_lags),
        BigInt::from_i128(ripple_energy),
    )?;
    let start = -(i64::from(up) * half as i64) - i64::from(phase);
    let weighted_row: Vec<i128> = row_i128
        .iter()
        .enumerate()
        .map(|(j, &value)| {
            let weight = start + i64::from(up) * j as i64;
            value * i128::from(weight)
        })
        .collect();
    let slope_lags = autocorr_lags_i128(&weighted_row);
    let slope_energy = energy0_i128(&weighted_row);
    let slope = PreparedPower::prepare(
        b,
        r,
        d,
        &lags_to_big(&slope_lags),
        BigInt::from_i128(slope_energy),
    )?;
    Some(PassPhase { ripple, slope })
}

fn prepare_stop_phase(row: &[i32], b: i64, r: i64, d: i64) -> Option<PreparedPower> {
    let row_i128: Vec<i128> = row.iter().map(|&value| i128::from(value)).collect();
    let lags = autocorr_lags_i128(&row_i128);
    let energy = energy0_i128(&row_i128);
    PreparedPower::prepare(b, r, d, &lags_to_big(&lags), BigInt::from_i128(energy))
}

fn gcd_u64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn rational(numerator: u64, denominator: u64) -> Option<Rational> {
    if denominator == 0 || numerator > u64::from(u32::MAX) || denominator > u64::from(u32::MAX) {
        return None;
    }
    let g = gcd_u64(numerator, denominator).max(1);
    Some(Rational {
        numerator: (numerator / g) as u32,
        denominator: (denominator / g) as u32,
    })
}

/// 在 `2..=max_den` 中寻找不小于 `num/den` 且最接近它的 `r/d`（`1 <= r < d`）。
fn best_ratio_above(num: u128, den: u128, max_den: u64) -> Option<(u64, u64)> {
    if den == 0 || num >= den {
        return None;
    }
    let mut best: Option<(u64, u64)> = None;
    for d in 2..=max_den {
        let d128 = u128::from(d);
        let mut r = (num * d128).div_ceil(den);
        if r == 0 {
            r = 1;
        }
        if r >= d128 {
            continue;
        }
        if num * d128 > den * r {
            continue;
        }
        let r64 = r as u64;
        let replace = best.is_none_or(|(br, bd)| {
            let lhs = u128::from(r64) * u128::from(bd);
            let rhs = u128::from(br) * d128;
            lhs < rhs
        });
        if replace {
            best = Some((r64, d));
        }
    }
    best
}

fn pow2_u128(x: u128) -> u128 {
    x * x
}

fn band_scale_powers() -> (u128, u128) {
    let s = u128::from(BAND_SCALE);
    let s2 = pow2_u128(s);
    let s6 = s2 * s2 * s2;
    (s2, s6)
}

/// 通带覆盖参数 `d*cos x = b + r*cos θ` 与 `b = d - r`。
fn pass_cover(pass_n: u64) -> Option<(i64, i64, i64)> {
    let s = u128::from(BAND_SCALE);
    let (s2, s6) = band_scale_powers();
    let n = u128::from(pass_n);
    if 4 * n <= s {
        // cos(2πf) >= 1 - (3969/200) f^2
        let num = 3969 * n * n;
        let den = 400 * s2;
        let (r, d) = best_ratio_above(num, den, MAX_PASS_COVER_DEN)?;
        Some((d as i64 - r as i64, r as i64, d as i64))
    } else {
        // cos(2πf) >= -1 + (9/2) d^2 (1 - 1323 d^2 / 3200)^2,
        // d = 1 - 2f = (S - 2n)/S.
        let dn = s.checked_sub(2 * n)?;
        if dn == 0 {
            return None;
        }
        let f_const = 3200 * s2 - 1323 * dn * dn;
        let small = 9 * dn * dn * f_const * f_const;
        let den = 40_960_000u128 * s6;
        if small >= den {
            return None;
        }
        let num = den - small;
        let (r, d) = best_ratio_above(num, den, MAX_PASS_COVER_DEN)?;
        Some((d as i64 - r as i64, r as i64, d as i64))
    }
}

/// 阻带覆盖参数 `d*cos x = b + r*cos θ` 与 `b = r - d`。
fn stop_cover(stop_n: u64) -> Option<(i64, i64, i64)> {
    let s = u128::from(BAND_SCALE);
    let (s2, s6) = band_scale_powers();
    let n = u128::from(stop_n);
    if n >= 2 * s {
        return None;
    }
    let (r, d) = if 4 * n <= s {
        // cos(2πf) <= 1 - 18 f^2 (1 - 1323 f^2 / 800)^2.
        let f_const = 800 * s2 - 1323 * n * n;
        let small = 9 * n * n * f_const * f_const;
        let den = 640_000u128 * s6;
        if small >= den {
            return None;
        }
        let num = den - small;
        best_ratio_above(num, den, MAX_STOP_COVER_DEN)?
    } else {
        // cos(2πf) <= -1 + (3969/800) d^2, d = 1 - 2f.
        let dn = s.checked_sub(2 * n)?;
        if dn == 0 {
            return None;
        }
        let num = 3969 * dn * dn;
        let den = 1600 * s2;
        best_ratio_above(num, den, MAX_STOP_COVER_DEN)?
    };
    Some((r as i64 - d as i64, r as i64, d as i64))
}

fn estimate_band(
    up: u32,
    half: usize,
    coeffs: &[i32],
    start: f64,
    end: f64,
    target: f64,
    grid: usize,
) -> (f64, f64) {
    let taps = 2 * half + 1;
    let scale = f64::from(ONE);
    let inv_scale = 1.0 / scale;
    let mut zpow = vec![(0.0f64, 0.0f64); taps];
    let mut max_gain_err = 0.0f64;
    let mut max_deriv = 0.0f64;
    let denom = (grid - 1) as f64;
    for i in 0..grid {
        let f = start + (end - start) * (i as f64) / denom;
        let w = std::f64::consts::TAU * f;
        let (sin_w, cos_w) = w.sin_cos();
        let mut zr = 1.0f64;
        let mut zi = 0.0f64;
        for slot in &mut zpow {
            *slot = (zr, zi);
            let next_r = zr * cos_w - zi * sin_w;
            let next_i = zr * sin_w + zi * cos_w;
            zr = next_r;
            zi = next_i;
        }
        for phase in 0..up as usize {
            let base = phase * taps;
            let frac = phase as f64 / f64::from(up);
            let center = half as f64 + frac;
            let mut sum_re = 0.0f64;
            let mut sum_im = 0.0f64;
            let mut weighted_re = 0.0f64;
            let mut weighted_im = 0.0f64;
            for (j, &q) in coeffs[base..base + taps].iter().enumerate() {
                if q != 0 {
                    let c = f64::from(q);
                    let (zr, zi) = zpow[j];
                    sum_re += c * zr;
                    sum_im += c * zi;
                    let weight = j as f64 - center;
                    weighted_re += c * weight * zr;
                    weighted_im += c * weight * zi;
                }
            }
            let magnitude = sum_re.hypot(sum_im) * inv_scale;
            let gain_err = (magnitude - target).abs();
            if gain_err > max_gain_err {
                max_gain_err = gain_err;
            }
            let derivative = weighted_re.hypot(weighted_im) * inv_scale;
            if derivative > max_deriv {
                max_deriv = derivative;
            }
        }
    }
    (max_gain_err, max_deriv)
}

fn error_bound_num(pass_n: u64, slope: u64) -> Option<u32> {
    // 2π f <= 7 f（π <= 7/2），err = ceil(7 f / slope * 1e6)/1e6。
    let numerator = 7 * u128::from(pass_n) * u128::from(ERROR_SCALE);
    let denominator = u128::from(BAND_SCALE) * u128::from(slope);
    let err = numerator.div_ceil(denominator);
    if err == 0 || err >= u128::from(ERROR_SCALE) {
        None
    } else {
        Some(err as u32)
    }
}

fn minimum_slope(pass_n: u64) -> Option<u64> {
    // 需要 2π f < slope 且 ceil(7 f / slope * 1e6) < 1e6。
    let s = u128::from(BAND_SCALE);
    let n = u128::from(pass_n);
    let from_err = (7 * n * u128::from(ERROR_SCALE) + s * u128::from(ERROR_SCALE - 1) - 1)
        / (s * u128::from(ERROR_SCALE - 1));
    let from_pi = (7 * n) / s + 1;
    let slope = from_err.max(from_pi).max(1);
    u64::try_from(slope).ok().filter(|&x| x <= MAX_GAIN_DEN)
}

fn quantize_pass(passband: f64) -> Option<u64> {
    if !passband.is_finite() || passband <= 0.0 || passband > 0.5 {
        return None;
    }
    let scaled = (passband * BAND_SCALE as f64).floor();
    if !scaled.is_finite() || scaled < 1.0 {
        return None;
    }
    let n = scaled as u64;
    (n < BAND_SCALE / 2).then_some(n)
}

fn quantize_pass_ceil(passband: f64) -> Option<u64> {
    if !passband.is_finite() || passband <= 0.0 || passband > 0.5 {
        return None;
    }
    let scaled = (passband * BAND_SCALE as f64).ceil();
    if !scaled.is_finite() || scaled < 1.0 {
        return None;
    }
    let mut n = scaled as u64;
    while n < BAND_SCALE / 2 && f64::from(n as u32) / (BAND_SCALE as f64) < passband {
        n += 1;
    }
    (n > 0 && n < BAND_SCALE / 2).then_some(n)
}

fn quantize_stop_floor(stopband: f64) -> Option<u64> {
    if !stopband.is_finite() || stopband <= 0.0 || stopband > 0.5 {
        return None;
    }
    let scaled = (stopband * BAND_SCALE as f64).floor();
    if !scaled.is_finite() || scaled < 1.0 {
        return None;
    }
    let mut n = scaled as u64;
    while n > 0 && f64::from(n as u32) / (BAND_SCALE as f64) > stopband {
        n -= 1;
    }
    (n > 0 && n < BAND_SCALE / 2).then_some(n)
}

fn quantize_stop(stopband: f64) -> Option<u64> {
    if !stopband.is_finite() || stopband <= 0.0 || stopband > 0.5 {
        return None;
    }
    let scaled = (stopband * BAND_SCALE as f64).ceil();
    if !scaled.is_finite() || scaled < 1.0 {
        return None;
    }
    let n = (scaled as u64).min(BAND_SCALE / 2);
    (n > 0 && n < BAND_SCALE / 2).then_some(n)
}

/// 频带覆盖方向：`RequestedSubset` 生成请求频带内的量化子区间（历史语义）；
/// `RequestCovering` 生成包含完整请求频带的超集区间，用于对请求规格给出
/// 不缩小频带的证明。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum CoverMode {
    RequestedSubset,
    RequestCovering,
}

/// 为给定系数表构造精确连续频带证书；任何一步不能证明时返回 `None`。
///
/// 通带向下、阻带向上量化到 `1/4096`，证书覆盖的是请求频带的子集。
pub(crate) fn certify(
    up: u32,
    down: u32,
    half: usize,
    coeffs: &[i32],
    passband_cycles_per_sample: f64,
    stopband_cycles_per_sample: Option<f64>,
) -> Option<ContinuousCertificate> {
    certify_with_mode(
        up,
        down,
        half,
        coeffs,
        passband_cycles_per_sample,
        stopband_cycles_per_sample,
        CoverMode::RequestedSubset,
    )
}

/// 为给定系数表构造覆盖完整请求频带的精确连续频带证书。
///
/// 与 [`certify`] 相反，通带向上、阻带向下量化到 `1/4096`：成功时返回的
/// 证书覆盖 `[0, passband_cycles_per_sample]` 与
/// `[stopband_cycles_per_sample, 1/2]`（即频带是请求频带的超集），可用于
/// 证明整个请求频带满足规格，而不仅是量化子区间。覆盖更大的区间使整数谓词
/// 更难成立；任何一步不能证明时返回 `None`。
pub(crate) fn certify_for_spec(
    up: u32,
    down: u32,
    half: usize,
    coeffs: &[i32],
    passband_cycles_per_sample: f64,
    stopband_cycles_per_sample: Option<f64>,
) -> Option<ContinuousCertificate> {
    certify_with_mode(
        up,
        down,
        half,
        coeffs,
        passband_cycles_per_sample,
        stopband_cycles_per_sample,
        CoverMode::RequestCovering,
    )
}

fn certify_with_mode(
    up: u32,
    down: u32,
    half: usize,
    coeffs: &[i32],
    passband_cycles_per_sample: f64,
    stopband_cycles_per_sample: Option<f64>,
    mode: CoverMode,
) -> Option<ContinuousCertificate> {
    if up == 0
        || down == 0
        || half == 0
        || up > crate::MAX_PHASES
        || half > crate::MAX_HALF_LEN
        || coeffs.len() != up as usize * (2 * half + 1)
    {
        return None;
    }
    let pass_n = match mode {
        CoverMode::RequestedSubset => quantize_pass(passband_cycles_per_sample)?,
        CoverMode::RequestCovering => quantize_pass_ceil(passband_cycles_per_sample)?,
    };
    let pass_estimate_end = match mode {
        CoverMode::RequestedSubset => passband_cycles_per_sample,
        CoverMode::RequestCovering => f64::from(pass_n as u32) / BAND_SCALE as f64,
    };
    let (pass_b, pass_r, pass_d) = pass_cover(pass_n)?;
    let (max_ripple, max_deriv) =
        estimate_band(up, half, coeffs, 0.0, pass_estimate_end, 1.0, ESTIMATE_GRID);
    if !max_ripple.is_finite() || !max_deriv.is_finite() {
        return None;
    }
    let max_r2 = max_ripple * (2.0 + max_ripple);
    let initial_ripple = if max_r2 <= 0.0 || !max_r2.is_finite() {
        MAX_GAIN_DEN
    } else {
        ((0.5 / max_r2).floor() as u64).clamp(2, MAX_GAIN_DEN)
    };
    let slope_min = minimum_slope(pass_n)?;
    let initial_slope = if max_deriv <= 0.0 {
        MAX_GAIN_DEN
    } else {
        ((0.5 / max_deriv).floor() as u64).clamp(slope_min, MAX_GAIN_DEN)
    };
    let taps = 2 * half + 1;
    let expected_dc = i64::from(ONE);
    for phase in 0..up as usize {
        let base = phase * taps;
        let sum: i64 = coeffs[base..base + taps]
            .iter()
            .map(|&value| i64::from(value))
            .sum();
        if sum != expected_dc {
            return None;
        }
    }
    let h = BigInt::from_i64(i64::from(ONE));
    let h2 = h.mul(&h);
    let zero = BigInt::zero();
    let u_h = h.mul_i64(i64::from(up));
    let derivative_tolerance = u_h.mul(&u_h);
    let mut pass_phases: Vec<Option<PassPhase>> = (0..up as usize).map(|_| None).collect();
    let mut ripple = initial_ripple;
    let mut pass_bounds: Option<(u64, u64)> = None;
    'outer: for _ in 0..12 {
        if ripple == 0 {
            break;
        }
        let ripple_big = BigInt::from_u64(ripple);
        let mut slope = initial_slope;
        let mut slope_attempts = 0usize;
        loop {
            let slope_big = BigInt::from_u64(slope);
            let derivative_den = slope_big.mul(&slope_big);
            let mut ok = true;
            for (phase, slot) in pass_phases.iter_mut().enumerate() {
                if slot.is_none() {
                    let base = phase * taps;
                    let prepared = prepare_pass_phase(
                        up,
                        half,
                        phase as u32,
                        &coeffs[base..base + taps],
                        pass_b,
                        pass_r,
                        pass_d,
                    )?;
                    *slot = Some(prepared);
                }
                let prepared = slot.as_ref()?;
                if !prepared.ripple.ok(&h2, &h2, &ripple_big) {
                    ripple /= 2;
                    if ripple == 0 {
                        return None;
                    }
                    continue 'outer;
                }
                if !prepared
                    .slope
                    .ok(&zero, &derivative_tolerance, &derivative_den)
                {
                    if slope <= slope_min {
                        return None;
                    }
                    let next = (slope / 2).max(slope_min);
                    if next == slope {
                        return None;
                    }
                    slope = next;
                    slope_attempts += 1;
                    if slope_attempts > 12 {
                        return None;
                    }
                    ok = false;
                    break;
                }
            }
            if ok {
                pass_bounds = Some((ripple, slope));
                break 'outer;
            }
        }
    }
    let (ripple, slope) = pass_bounds?;
    let passband_high = rational(pass_n, BAND_SCALE)?;
    let passband_ripple_bound = rational(1, ripple.checked_mul(2)?.checked_sub(1)?)?;
    let passband_derivative_bound = rational(1, slope)?;
    let err_num = u64::from(error_bound_num(pass_n, slope)?);
    let passband_complex_error_bound = rational(err_num, ERROR_SCALE)?;

    let stopband = if let Some(stop_requested) = stopband_cycles_per_sample {
        let stop_n = match mode {
            CoverMode::RequestedSubset => quantize_stop(stop_requested)?,
            CoverMode::RequestCovering => quantize_stop_floor(stop_requested)?,
        };
        let (stop_b, stop_r, stop_d) = stop_cover(stop_n)?;
        let stop_estimate_start = match mode {
            CoverMode::RequestedSubset => stop_requested,
            CoverMode::RequestCovering => f64::from(stop_n as u32) / BAND_SCALE as f64,
        };
        let (max_stop_gain, _) = estimate_band(
            up,
            half,
            coeffs,
            stop_estimate_start,
            0.5,
            0.0,
            ESTIMATE_GRID,
        );
        if !max_stop_gain.is_finite() {
            return None;
        }
        let initial_q = if max_stop_gain <= 0.0 {
            MAX_GAIN_DEN
        } else {
            ((0.5 / max_stop_gain).floor() as u64).clamp(1, MAX_GAIN_DEN)
        };
        let mut stop_phases = Vec::with_capacity(up as usize);
        for phase in 0..up as usize {
            let base = phase * taps;
            stop_phases.push(prepare_stop_phase(
                &coeffs[base..base + taps],
                stop_b,
                stop_r,
                stop_d,
            )?);
        }
        let mut q = initial_q;
        let mut q_attempts = 0usize;
        loop {
            let q_big = BigInt::from_u64(q);
            let den = q_big.mul(&q_big);
            if stop_phases
                .iter()
                .all(|prepared| prepared.ok(&zero, &h2, &den))
            {
                break;
            }
            if q <= 1 {
                return None;
            }
            q /= 2;
            q_attempts += 1;
            if q_attempts > 12 {
                return None;
            }
        }
        Some(CertifiedStopband {
            low_cycles_per_sample: rational(stop_n, BAND_SCALE)?,
            high_cycles_per_sample: Rational {
                numerator: 1,
                denominator: 2,
            },
            amplitude_bound: rational(1, q)?,
        })
    } else {
        None
    };

    Some(ContinuousCertificate {
        up,
        down,
        half_len: half,
        passband_high_cycles_per_sample: passband_high,
        passband_ripple_bound,
        passband_complex_error_bound,
        passband_derivative_bound,
        stopband,
    })
}

impl std::fmt::Display for BigInt {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        if self.neg && !self.limbs.is_empty() {
            write!(f, "-")?;
        }
        if self.limbs.is_empty() {
            return write!(f, "0");
        }
        // 以 2^32 为肢存储，显示时按十进制 10^9 分组转换。
        let mut mag = self.limbs.clone();
        let mut parts = Vec::new();
        while !mag.is_empty() {
            let mut rem = 0u64;
            for limb in mag.iter_mut().rev() {
                let cur = (rem << 32) | u64::from(*limb);
                *limb = (cur / 1_000_000_000) as u32;
                rem = cur % 1_000_000_000;
            }
            while mag.last() == Some(&0) {
                mag.pop();
            }
            parts.push(rem);
        }
        let Some((top, rest)) = parts.split_last() else {
            return write!(f, "0");
        };
        write!(f, "{top}")?;
        for part in rest.iter().rev() {
            write!(f, "{part:09}")?;
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn bigint_arithmetic_handles_signs_and_carries() {
        let a = BigInt::from_i64(-(1i64 << 40));
        let b = BigInt::from_u64((1u64 << 32) - 1);
        assert_eq!(a.add(&b).to_string(), "-1095216660481");
        let c = BigInt::from_u64(0xffff_ffff).mul(&BigInt::from_u64(0xffff_ffff));
        assert_eq!(c.to_string(), "18446744065119617025");
        assert!(BigInt::from_i64(-5).le(&BigInt::from_i64(2)));
        assert!(!BigInt::from_i64(5).le(&BigInt::from_i64(2)));
        assert_eq!(BigInt::from_u64(0).to_string(), "0");
        assert_eq!(BigInt::from_u64(0).add(&BigInt::zero()), BigInt::zero());
        assert_eq!(
            BigInt::from_u64(10).to_string(),
            "10",
            "must not drop decimal digits"
        );
        assert_eq!(
            BigInt::from_i64(-1_000_000_000_001).to_string(),
            "-1000000000001"
        );
        assert_eq!(BigInt::from_i128(1i128 << 32).to_string(), "4294967296");
        assert_eq!(
            BigInt::from_i128(-(1i128 << 70)).to_string(),
            (-(1i128 << 70)).to_string()
        );
        assert_eq!(BigInt::from_i128(0), BigInt::zero());
        // Deterministic cross-check against native i128 on small signed values.
        let mut state = 0x9e37_79b9_7f4a_7c15u64;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            state as i64
        };
        for _ in 0..2000 {
            let x = next() / (1 << 32);
            let y = next() / (1 << 32);
            let bx = BigInt::from_i64(x);
            let by = BigInt::from_i64(y);
            assert_eq!(
                bx.add(&by).to_string(),
                (i128::from(x) + i128::from(y)).to_string()
            );
            assert_eq!(
                bx.sub(&by).to_string(),
                (i128::from(x) - i128::from(y)).to_string()
            );
            assert_eq!(
                bx.mul(&by).to_string(),
                (i128::from(x) * i128::from(y)).to_string()
            );
            assert_eq!(
                bx.le(&by),
                i128::from(x) <= i128::from(y),
                "comparison {x} {y}"
            );
        }
    }
}
