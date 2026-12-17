//! DFT、基 2 FFT 与卷积。
//!
//! 约定：`dft` / `fft` 不带归一化；`idft` / `ifft` 带 `1/N`。
//! `fft` 只接受 2 的幂长度，非 2 的幂返回 [`FftError::NotPowerOfTwo`]。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::f64::consts::PI;
use std::ops::Mul;

/// 复数。
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct Complex {
    /// 实部。
    pub re: f64,
    /// 虚部。
    pub im: f64,
}

impl Complex {
    /// 构造。
    #[must_use]
    pub fn new(re: f64, im: f64) -> Self {
        Self { re, im }
    }

    /// 共轭。
    #[must_use]
    pub fn conj(self) -> Self {
        Self {
            re: self.re,
            im: -self.im,
        }
    }

    /// 模。
    #[must_use]
    pub fn norm(self) -> f64 {
        self.re.hypot(self.im)
    }
}

impl Mul for Complex {
    type Output = Self;
    fn mul(self, other: Self) -> Self {
        Self {
            re: self.re * other.re - self.im * other.im,
            im: self.re * other.im + self.im * other.re,
        }
    }
}

impl std::ops::Add for Complex {
    type Output = Self;
    fn add(self, other: Self) -> Self {
        Self {
            re: self.re + other.re,
            im: self.im + other.im,
        }
    }
}

impl std::ops::Sub for Complex {
    type Output = Self;
    fn sub(self, other: Self) -> Self {
        Self {
            re: self.re - other.re,
            im: self.im - other.im,
        }
    }
}

/// FFT 错误。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FftError {
    /// 长度为 0。
    Empty,
    /// 长度不是 2 的幂。
    NotPowerOfTwo,
    /// 内部缓冲区分配失败。
    AllocationFailed,
}

/// 朴素 DFT。分配失败时返回空向量而不 panic。
#[must_use]
pub fn dft(x: &[Complex]) -> Vec<Complex> {
    let n = x.len();
    let mut out = Vec::new();
    if out.try_reserve_exact(n).is_err() {
        return Vec::new();
    }
    out.resize(n, Complex::default());
    for (k, slot) in out.iter_mut().enumerate() {
        let mut acc = Complex::default();
        for (t, &v) in x.iter().enumerate() {
            let angle = -2.0 * PI * (k * t) as f64 / n as f64;
            acc = acc + v.mul(Complex::new(angle.cos(), angle.sin()));
        }
        *slot = acc;
    }
    out
}

/// 朴素逆 DFT（带 1/N）。分配失败时返回空向量而不 panic。
#[must_use]
pub fn idft(x: &[Complex]) -> Vec<Complex> {
    let n = x.len();
    if n == 0 {
        return Vec::new();
    }
    let mut conj_in = Vec::new();
    if conj_in.try_reserve_exact(n).is_err() {
        return Vec::new();
    }
    conj_in.extend(x.iter().map(|c| c.conj()));
    let mut out = dft(&conj_in);
    let scale = 1.0 / n as f64;
    for c in &mut out {
        *c = Complex::new(c.re * scale, c.im * scale).conj();
    }
    out
}

fn is_power_of_two(n: usize) -> bool {
    n > 0 && (n & (n - 1)) == 0
}

fn bit_reverse(mut x: usize, bits: u32) -> usize {
    let mut r = 0;
    for _ in 0..bits {
        r = (r << 1) | (x & 1);
        x >>= 1;
    }
    r
}

/// 迭代基 2 FFT（不带归一化）。
pub fn fft(x: &[Complex]) -> Result<Vec<Complex>, FftError> {
    if x.is_empty() {
        return Err(FftError::Empty);
    }
    if !is_power_of_two(x.len()) {
        return Err(FftError::NotPowerOfTwo);
    }
    let n = x.len();
    let bits = n.trailing_zeros();
    let mut a = Vec::new();
    a.try_reserve_exact(n)
        .map_err(|_| FftError::AllocationFailed)?;
    a.resize(n, Complex::default());
    for (i, &v) in x.iter().enumerate() {
        a[bit_reverse(i, bits)] = v;
    }
    let mut len = 2usize;
    while len <= n {
        let angle = -2.0 * PI / len as f64;
        let wlen = Complex::new(angle.cos(), angle.sin());
        for start in (0..n).step_by(len) {
            let mut w = Complex::new(1.0, 0.0);
            for k in 0..len / 2 {
                let u = a[start + k];
                let v = a[start + k + len / 2].mul(w);
                a[start + k] = u + v;
                a[start + k + len / 2] = u - v;
                w = w.mul(wlen);
            }
        }
        if len == n {
            break;
        }
        len <<= 1;
    }
    Ok(a)
}

/// 逆 FFT（带 1/N）。
///
/// 用共轭技巧：`ifft(X) = conj(fft(conj(X))) / N`。
pub fn ifft(x: &[Complex]) -> Result<Vec<Complex>, FftError> {
    let n = x.len();
    let mut conj_in = Vec::new();
    conj_in
        .try_reserve_exact(n)
        .map_err(|_| FftError::AllocationFailed)?;
    conj_in.extend(x.iter().map(|c| c.conj()));
    let mut y = fft(&conj_in)?;
    let scale = 1.0 / n as f64;
    for c in &mut y {
        *c = Complex::new(c.re * scale, -c.im * scale);
    }
    Ok(y)
}

fn next_pow_two(n: usize) -> Option<usize> {
    n.checked_next_power_of_two()
}

fn padded(input: &[f32], n: usize) -> Option<Vec<Complex>> {
    let mut out = Vec::new();
    out.try_reserve_exact(n).ok()?;
    out.resize(n, Complex::default());
    for (slot, &v) in out.iter_mut().zip(input) {
        *slot = Complex::new(f64::from(v), 0.0);
    }
    Some(out)
}

/// 实数卷积（FFT 实现，线性卷积，非循环）。
///
/// 长度溢出或缓冲区无法分配时返回空向量而不 panic。
#[must_use]
pub fn convolve(a: &[f32], b: &[f32]) -> Vec<f32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let Some(out_len) = a.len().checked_add(b.len()).and_then(|v| v.checked_sub(1)) else {
        return Vec::new();
    };
    let Some(n) = next_pow_two(out_len) else {
        return Vec::new();
    };
    let Some(x) = padded(a, n) else {
        return Vec::new();
    };
    let Some(y) = padded(b, n) else {
        return Vec::new();
    };
    let Ok(fx) = fft(&x) else {
        return Vec::new();
    };
    let Ok(fy) = fft(&y) else {
        return Vec::new();
    };
    let mut prod = Vec::new();
    if prod.try_reserve_exact(n).is_err() {
        return Vec::new();
    }
    prod.resize(n, Complex::default());
    for (i, slot) in prod.iter_mut().enumerate() {
        *slot = fx[i].mul(fy[i]);
    }
    let Ok(inv) = ifft(&prod) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if out.try_reserve_exact(out_len).is_err() {
        return Vec::new();
    }
    out.extend(inv.iter().take(out_len).map(|c| c.re as f32));
    out
}

/// 直接卷积（对拍用）。长度溢出或分配失败时返回空向量而不 panic。
#[must_use]
pub fn convolve_direct(a: &[f32], b: &[f32]) -> Vec<f32> {
    if a.is_empty() || b.is_empty() {
        return Vec::new();
    }
    let Some(out_len) = a.len().checked_add(b.len()).and_then(|v| v.checked_sub(1)) else {
        return Vec::new();
    };
    let mut out = Vec::new();
    if out.try_reserve_exact(out_len).is_err() {
        return Vec::new();
    }
    out.resize(out_len, 0.0f32);
    for (i, &x) in a.iter().enumerate() {
        for (j, &y) in b.iter().enumerate() {
            out[i + j] += x * y;
        }
    }
    out
}

#[cfg(test)]
mod tests {
    use super::*;

    fn approx(a: &[Complex], b: &[Complex], tol: f64) -> bool {
        a.len() == b.len()
            && a.iter()
                .zip(b)
                .all(|(x, y)| (x.re - y.re).abs() <= tol && (x.im - y.im).abs() <= tol)
    }

    #[test]
    fn dft_of_impulse_is_flat() {
        let x = [
            Complex::new(1.0, 0.0),
            Complex::default(),
            Complex::default(),
            Complex::default(),
        ];
        let y = dft(&x);
        assert!(approx(&y, &[Complex::new(1.0, 0.0); 4], 1e-12));
    }

    #[test]
    fn fft_matches_dft() {
        let mut x = Vec::new();
        let mut s = 12345u32;
        for _ in 0..64 {
            s = s.wrapping_mul(1_103_515_245).wrapping_add(12345);
            let v = (s % 2001) as f64 / 1000.0 - 1.0;
            x.push(Complex::new(v, 0.0));
        }
        let a = dft(&x);
        let b = fft(&x).unwrap();
        assert!(approx(&a, &b, 1e-9));
    }

    #[test]
    fn ifft_inverts_fft() {
        let x: Vec<Complex> = (0..32)
            .map(|i| Complex::new((i as f64 * 0.3).sin(), (i as f64 * 0.1).cos()))
            .collect();
        let y = ifft(&fft(&x).unwrap()).unwrap();
        assert!(approx(&x, &y, 1e-9));
    }

    #[test]
    fn idft_inverts_dft() {
        let x: Vec<Complex> = (0..7).map(|i| Complex::new(i as f64, 0.0)).collect();
        let y = idft(&dft(&x));
        assert!(approx(&x, &y, 1e-9));
    }

    #[test]
    fn fft_rejects_non_power_of_two() {
        let x = vec![Complex::default(); 3];
        assert_eq!(fft(&x), Err(FftError::NotPowerOfTwo));
        assert_eq!(fft(&[]), Err(FftError::Empty));
    }

    #[test]
    fn convolution_matches_direct() {
        let a = [1.0f32, -2.0, 3.0, 0.5];
        let b = [0.25f32, 1.0, -1.0];
        let fast = convolve(&a, &b);
        let direct = convolve_direct(&a, &b);
        assert_eq!(fast.len(), direct.len());
        for (x, y) in fast.iter().zip(&direct) {
            assert!((x - y).abs() < 1e-4, "{x} vs {y}");
        }
    }

    #[test]
    fn convolution_handles_empty() {
        assert!(convolve(&[], &[1.0]).is_empty());
        assert!(convolve(&[1.0], &[]).is_empty());
    }
}

#[cfg(test)]
mod extra_tests {
    use super::*;

    #[test]
    fn checked_next_pow_two_rejects_overflow() {
        assert_eq!(next_pow_two(0), Some(1));
        assert_eq!(next_pow_two(5), Some(8));
        assert_eq!(next_pow_two(usize::MAX), None);
        if usize::BITS >= 64 {
            assert_eq!(next_pow_two((1usize << 63) + 1), None);
        }
    }
}
