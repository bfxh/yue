//! 双二阶（biquad）与一阶低通。
//!
//! 稳定性判据用「稳定三角形」：`|a2| < 1` 且 `|a1| < 1 + a2`。
//! 这两条是极点落在单位圆内的必要条件与充分条件（二阶实系数情形）。
//! Lean 侧尚未建模这条判据；Rust 侧只测了接受/拒绝的样例，不冒充定理。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::f64::consts::PI;

/// 转置直接 II 型的双二阶。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct Biquad {
    /// 前馈系数 b0。
    pub b0: f64,
    /// 前馈系数 b1。
    pub b1: f64,
    /// 前馈系数 b2。
    pub b2: f64,
    /// 反馈系数 a1（`a0` 已归一化为 1）。
    pub a1: f64,
    /// 反馈系数 a2。
    pub a2: f64,
}

/// 双二阶的状态。
#[derive(Clone, Copy, Debug, Default, PartialEq)]
pub struct State {
    z1: f64,
    z2: f64,
}

impl Biquad {
    /// 单位增益（直通）。
    #[must_use]
    pub fn identity() -> Self {
        Self {
            b0: 1.0,
            b1: 0.0,
            b2: 0.0,
            a1: 0.0,
            a2: 0.0,
        }
    }

    /// 稳定三角形判据。
    #[must_use]
    pub fn is_stable(&self) -> bool {
        self.a1.is_finite()
            && self.a2.is_finite()
            && self.a2.abs() < 1.0
            && self.a1.abs() < 1.0 + self.a2
    }

    /// 处理一个样本。
    pub fn process(&self, state: &mut State, x: f64) -> f64 {
        let y = self.b0 * x + state.z1;
        state.z1 = self.b1 * x - self.a1 * y + state.z2;
        state.z2 = self.b2 * x - self.a2 * y;
        y
    }

    /// 冲激响应前 `n` 个样本。
    ///
    /// 分配 `n` 个 `f64` 失败（含 `n` 过大导致容量溢出）时返回空向量而不 panic。
    #[must_use]
    pub fn impulse_response(&self, n: usize) -> Vec<f64> {
        let mut out = Vec::new();
        if out.try_reserve_exact(n).is_err() {
            return out;
        }
        let mut state = State::default();
        for i in 0..n {
            let x = if i == 0 { 1.0 } else { 0.0 };
            out.push(self.process(&mut state, x));
        }
        out
    }

    /// 直流增益：(b0+b1+b2)/(1+a1+a2)。
    #[must_use]
    pub fn dc_gain(&self) -> Option<f64> {
        let den = 1.0 + self.a1 + self.a2;
        if den.abs() < 1e-12 {
            None
        } else {
            Some((self.b0 + self.b1 + self.b2) / den)
        }
    }
}

/// RBJ Cookbook 低通。
#[must_use]
pub fn lowpass(sample_rate: f64, cutoff: f64, q: f64) -> Biquad {
    let w0 = 2.0 * PI * cutoff / sample_rate;
    let alpha = w0.sin() / (2.0 * q);
    let cos_w0 = w0.cos();
    let a0 = 1.0 + alpha;
    Biquad {
        b0: ((1.0 - cos_w0) / 2.0) / a0,
        b1: (1.0 - cos_w0) / a0,
        b2: ((1.0 - cos_w0) / 2.0) / a0,
        a1: (-2.0 * cos_w0) / a0,
        a2: (1.0 - alpha) / a0,
    }
}

/// 一阶低通（`y = (1-k)·y + k·x` 的形式，系数由时间常数给出）。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct OnePole {
    /// 平滑系数，`0 < k ≤ 1`。
    pub k: f64,
    /// 上一次输出。
    pub y: f64,
}

impl OnePole {
    /// 由截止频率构造。
    #[must_use]
    pub fn new(sample_rate: f64, cutoff: f64) -> Self {
        let k = 1.0 - (-2.0 * PI * cutoff / sample_rate).exp();
        Self { k, y: 0.0 }
    }

    /// 处理一个样本。
    pub fn process(&mut self, x: f64) -> f64 {
        self.y += self.k * (x - self.y);
        self.y
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn identity_is_transparent() {
        let b = Biquad::identity();
        assert!(b.is_stable());
        let mut s = State::default();
        assert_eq!(b.process(&mut s, 0.25), 0.25);
        assert_eq!(b.process(&mut s, -0.5), -0.5);
        assert_eq!(b.dc_gain(), Some(1.0));
    }

    #[test]
    fn stable_lowpass_decays() {
        let b = lowpass(48_000.0, 1_000.0, 0.707);
        assert!(b.is_stable());
        let ir = b.impulse_response(2_000);
        assert!(ir[0].abs() < 1e-2);
        assert!(ir[1_999].abs() < 1e-6, "tail {}", ir[1_999]);
    }

    #[test]
    fn lowpass_dc_gain_is_unity() {
        let b = lowpass(48_000.0, 1_000.0, 0.707);
        let g = b.dc_gain().unwrap();
        assert!((g - 1.0).abs() < 1e-6, "dc gain {g}");
    }

    #[test]
    fn unstable_coefficients_are_rejected() {
        let b = Biquad {
            b0: 1.0,
            b1: 0.0,
            b2: 0.0,
            a1: 0.0,
            a2: 1.1,
        };
        assert!(!b.is_stable());

        let b = Biquad {
            b0: 1.0,
            b1: 0.0,
            b2: 0.0,
            a1: -2.0,
            a2: 1.0,
        };
        assert!(!b.is_stable());
    }

    #[test]
    fn one_pole_converges_to_dc() {
        let mut f = OnePole::new(48_000.0, 100.0);
        for _ in 0..10_000 {
            f.process(1.0);
        }
        assert!((f.y - 1.0).abs() < 1e-3);
    }

    #[test]
    fn impulse_response_handles_unallocatable_length_without_panicking() {
        assert!(Biquad::identity().impulse_response(usize::MAX).is_empty());
        assert_eq!(Biquad::identity().impulse_response(3), vec![1.0, 0.0, 0.0]);
    }

    #[test]
    fn stability_check_accepts_zero_filter() {
        assert!(Biquad::identity().is_stable());
        let b = Biquad {
            b0: 0.0,
            b1: 0.0,
            b2: 0.0,
            a1: 0.0,
            a2: 0.0,
        };
        assert!(b.is_stable());
    }
}
