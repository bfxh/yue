//! PCM 边界层：整数与浮点互转、量化、抖动、μ-law。
//!
//! 这一层只做「边界」上的事，不参与混音。所有函数都是确定性的：
//! 同一个种子、同一段输入，输出逐位相同。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use yue_core::Q31;

/// `i16` 转 `f32`，满幅 32768 映射到 1.0。
#[must_use]
pub fn i16_to_f32(x: i16) -> f32 {
    f32::from(x) / 32768.0
}

/// `f32` 转 `i16`，四舍五入并饱和。
#[must_use]
pub fn f32_to_i16(x: f32) -> i16 {
    if x.is_nan() {
        return 0;
    }
    let v = (x * 32768.0).round();
    v.clamp(-32768.0, 32767.0) as i16
}

/// 量化到 `bits` 位（含符号位）。`bits` 必须在 `2..=24`。
///
/// 返回实际使用的位深，越界时取边界值。
pub fn quantize(xs: &mut [f32], bits: u8) -> u8 {
    let bits = bits.clamp(2, 24);
    let levels = (1u32 << (bits - 1)) as f32;
    for x in xs.iter_mut() {
        let v = if x.is_nan() { 0.0 } else { *x };
        let y = (v * levels).round() / levels;
        *x = if y.is_nan() { 0.0 } else { y.clamp(-1.0, 1.0) };
    }
    bits
}

/// xorshift32：确定性、无依赖的抖动源。
#[derive(Clone, Debug)]
pub struct XorShift32(u32);

impl XorShift32 {
    /// 种子为 0 时替换为 0x9E37_79B9。
    #[must_use]
    pub fn new(seed: u32) -> Self {
        Self(if seed == 0 { 0x9E37_79B9 } else { seed })
    }

    /// 下一个 32 位值。
    pub fn next_u32(&mut self) -> u32 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 17;
        x ^= x << 5;
        self.0 = x;
        x
    }

    /// 下一个 `[-1.0, 1.0)` 的浮点。
    pub fn next_f32(&mut self) -> f32 {
        (self.next_u32() as f32 / u32::MAX as f32) * 2.0 - 1.0
    }
}

/// 三角抖动：幅度约 `±lsb`，用于量化前的去相关。
pub fn dither(xs: &mut [f32], rng: &mut XorShift32, lsb: f32) {
    for x in xs.iter_mut() {
        let base = if x.is_nan() { 0.0 } else { *x };
        let t = rng.next_f32() + rng.next_f32();
        let jitter = if lsb.is_finite() { t * lsb } else { 0.0 };
        let y = base + jitter;
        *x = if y.is_nan() { 0.0 } else { y.clamp(-1.0, 1.0) };
    }
}

/// μ-law 编码（G.711 风格，μ = 255，8 位）。
#[must_use]
pub fn mulaw_encode(x: f32) -> u8 {
    const MU: f32 = 255.0;
    let x = if x.is_nan() { 0.0 } else { x.clamp(-1.0, 1.0) };
    let sign = if x < 0.0 { 0x80 } else { 0x00 };
    let ax = x.abs();
    let y = (1.0 + MU * ax).ln() / (1.0 + MU).ln();
    let q = (y * 127.0).round().clamp(0.0, 127.0) as u8;
    sign | q
}

/// μ-law 解码。
#[must_use]
pub fn mulaw_decode(u: u8) -> f32 {
    const MU: f32 = 255.0;
    let sign = if u & 0x80 != 0 { -1.0 } else { 1.0 };
    let y = f32::from(u & 0x7F) / 127.0;
    let ax = ((1.0 + MU).powf(y) - 1.0) / MU;
    sign * ax
}

/// 便捷：`f32` → `Q31`。
#[must_use]
pub fn to_q31(x: f32) -> Q31 {
    Q31::from_f32(x)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn i16_conversion_roundtrip_is_within_one_lsb() {
        for v in [-32768i16, -12345, -1, 0, 1, 12345, 32767] {
            let back = f32_to_i16(i16_to_f32(v));
            assert!((i32::from(back) - i32::from(v)).abs() <= 1, "{v} -> {back}");
        }
    }

    #[test]
    fn quantize_respects_bounds_and_idempotence() {
        let mut xs = vec![0.0, 0.3, -0.7, 1.0, -1.0, 2.0];
        quantize(&mut xs, 8);
        assert!(xs.iter().all(|x| (-1.0..=1.0).contains(x)));
        let first = xs.clone();
        quantize(&mut xs, 8);
        assert_eq!(xs, first);
    }

    #[test]
    fn quantize_and_dither_sanitize_non_finite_samples() {
        let mut xs = [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 0.25, -0.25];
        assert_eq!(quantize(&mut xs, 16), 16);
        assert!(xs.iter().all(|x| x.is_finite() && (-1.0..=1.0).contains(x)));
        assert_eq!(xs[0], 0.0);
        assert_eq!(xs[1], 1.0);
        assert_eq!(xs[2], -1.0);

        let mut ys = [f32::NAN, f32::INFINITY, f32::NEG_INFINITY, 0.5];
        dither(&mut ys, &mut XorShift32::new(1), 1.0 / 32768.0);
        assert!(ys.iter().all(|x| x.is_finite() && (-1.0..=1.0).contains(x)));
        assert!(ys[0].abs() <= 2.0 / 32768.0 + f32::EPSILON);

        let mut zs = [0.25, -0.5];
        dither(&mut zs, &mut XorShift32::new(2), f32::NAN);
        assert_eq!(zs, [0.25, -0.5]);
    }

    #[test]
    fn quantize_bit_depth_is_clamped() {
        let mut xs = vec![0.5f32];
        assert_eq!(quantize(&mut xs, 0), 2);
        assert_eq!(quantize(&mut xs, 99), 24);
    }

    #[test]
    fn dither_is_deterministic_for_same_seed() {
        let mut a = vec![0.1f32; 64];
        let mut b = vec![0.1f32; 64];
        dither(&mut a, &mut XorShift32::new(7), 1.0 / 32768.0);
        dither(&mut b, &mut XorShift32::new(7), 1.0 / 32768.0);
        assert_eq!(a, b);
    }

    #[test]
    fn dither_stays_in_range() {
        let mut xs = vec![1.0f32; 256];
        dither(&mut xs, &mut XorShift32::new(1), 1.0 / 128.0);
        assert!(xs.iter().all(|x| (-1.0..=1.0).contains(x)));
    }

    #[test]
    fn mulaw_roundtrip_error_is_small() {
        for i in -100..=100 {
            let x = i as f32 / 100.0;
            let back = mulaw_decode(mulaw_encode(x));
            assert!((back - x).abs() < 0.03, "{x} -> {back}");
        }
    }

    #[test]
    fn mulaw_handles_zero_and_nan() {
        assert!(mulaw_decode(mulaw_encode(0.0)).abs() < 1e-3);
        assert!((mulaw_decode(mulaw_encode(f32::NAN))).abs() < 1e-3);
    }
}
