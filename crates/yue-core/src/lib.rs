//! 乐（yue）核心：定点样本、削波判据、三值运行状态、混合进制数据面。
//!
//! 这一层的四条约定：
//! 1. 主混音只用 `Q31`（Q1.30 定点），浮点只作为边界表示。
//! 2. 削波是显式的 `clip`，不是隐藏的饱和；判据见 [`is_no_clip`]。
//! 3. 运行状态是 K3 三值：Active / Inactive / Unknown，Unknown 必须带原因码。
//! 4. 控制面混合进制打包：5 trit/byte 与 12×8×32×5 参数帧，保留码位必须拒绝。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod pack;

/// Q1.30 的 1.0。
pub const ONE: i32 = 1 << 30;

/// 定点样本。`ONE` 表示 1.0，范围 `[-ONE, ONE]`，超出即视为违规。
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Q31(pub i32);

impl Q31 {
    /// 静音。
    pub const SILENCE: Self = Self(0);
    /// 正向满幅。
    pub const MAX: Self = Self(ONE);
    /// 负向满幅。
    pub const MIN: Self = Self(-ONE);

    /// 从浮点转换，超出 `[-1.0, 1.0]` 时饱和。
    #[must_use]
    pub fn from_f32(x: f32) -> Self {
        let scaled = (x * ONE as f32).round();
        if scaled >= ONE as f32 {
            Self::MAX
        } else if scaled <= -(ONE as f32) {
            Self::MIN
        } else {
            Self(scaled as i32)
        }
    }

    /// 转回浮点。
    #[must_use]
    pub fn to_f32(self) -> f32 {
        self.0 as f32 / ONE as f32
    }

    /// 乘以一个 Q31 增益（结果四舍五入到 Q1.30）。
    #[must_use]
    pub fn gain(self, g: Self) -> Self {
        let v = (self.0 as i64 * g.0 as i64 + (1 << 29)) >> 30;
        Self(v.clamp(-i64::from(ONE), i64::from(ONE)) as i32)
    }

    /// 饱和相加。
    #[must_use]
    pub fn saturating_add(self, other: Self) -> Self {
        Self(self.0.saturating_add(other.0).clamp(-ONE, ONE))
    }

    /// 是否落在满幅范围内。
    #[must_use]
    pub fn in_range(self) -> bool {
        (-ONE..=ONE).contains(&self.0)
    }
}

impl From<i16> for Q31 {
    fn from(x: i16) -> Self {
        // i16 的满幅 32767 映射到略小于 ONE 的位置，避免 0x8000 溢出。
        Self((i32::from(x) << 15).clamp(-ONE, ONE))
    }
}

impl From<Q31> for i16 {
    fn from(x: Q31) -> Self {
        ((x.0 as i64) >> 15).clamp(-32768, 32767) as i16
    }
}

/// 判定一串浮点样本是否无削波：每个样本都落在 `[-1.0, 1.0]`。
#[must_use]
pub fn is_no_clip(xs: &[f32]) -> bool {
    xs.iter().all(|x| (-1.0..=1.0).contains(x))
}

/// 硬削波到 `[-1.0, 1.0]`（NaN 归零）。
#[must_use]
pub fn clip(x: f32) -> f32 {
    if x.is_nan() {
        0.0
    } else {
        x.clamp(-1.0, 1.0)
    }
}

/// 三值运行状态。`Unknown` 不是错误，是「还不知道」，必须带原因。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TriState {
    /// 正常、听得见。
    Active,
    /// 有意不响（被停止、被闪避、被上限裁掉）。
    Inactive,
    /// 不知道：链路没走完或前置条件缺失。
    Unknown,
}

/// `Unknown` 的原因码。新增原因码必须同时更新 `docs/specs/TERMINOLOGY.md`。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum UnknownReason {
    /// 素材不在包里。
    AssetMissing,
    /// 包没装载。
    BankNotLoaded,
    /// 参数没解析出来。
    ParamUnresolved,
    /// 总线在图上不可达。
    BusUnreachable,
    /// 设备没开。
    DeviceClosed,
    /// 语音池被饿死。
    VoiceStarved,
}

impl UnknownReason {
    /// 稳定的字符串编码，进日志与 JSON 用这个，不用 `Debug`。
    #[must_use]
    pub fn code(self) -> &'static str {
        match self {
            Self::AssetMissing => "asset_missing",
            Self::BankNotLoaded => "bank_not_loaded",
            Self::ParamUnresolved => "param_unresolved",
            Self::BusUnreachable => "bus_unreachable",
            Self::DeviceClosed => "device_closed",
            Self::VoiceStarved => "voice_starved",
        }
    }
}

/// 一条链路上的证据记录。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Evidence {
    /// 跳的名字，例如 `bank:ui`、`bus:sfx`。
    pub hop: String,
    /// 这一跳的状态。
    pub state: TriState,
    /// 非 Active 时的原因。
    pub reason: Option<UnknownReason>,
}

impl Evidence {
    /// 构造一条证据。
    #[must_use]
    pub fn new(hop: impl Into<String>, state: TriState, reason: Option<UnknownReason>) -> Self {
        Self {
            hop: hop.into(),
            state,
            reason,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn f32_roundtrip_is_within_one_lsb() {
        for i in -1000..=1000 {
            let x = i as f32 / 1000.0;
            let q = Q31::from_f32(x);
            assert!((q.to_f32() - x).abs() <= 1.0 / ONE as f32);
        }
    }

    #[test]
    fn from_f32_saturates() {
        assert_eq!(Q31::from_f32(2.0), Q31::MAX);
        assert_eq!(Q31::from_f32(-2.0), Q31::MIN);
        assert_eq!(Q31::from_f32(f32::NAN), Q31::SILENCE);
    }

    #[test]
    fn gain_by_one_is_identity() {
        for v in [Q31::MIN, Q31(-1234567), Q31::SILENCE, Q31(999), Q31::MAX] {
            assert_eq!(v.gain(Q31::MAX), v);
        }
    }

    #[test]
    fn gain_by_zero_is_silence() {
        assert_eq!(Q31::MAX.gain(Q31::SILENCE), Q31::SILENCE);
        assert_eq!(Q31::MIN.gain(Q31::SILENCE), Q31::SILENCE);
    }

    #[test]
    fn saturating_add_never_exceeds_range() {
        assert_eq!(Q31::MAX.saturating_add(Q31::MAX), Q31::MAX);
        assert_eq!(Q31::MIN.saturating_add(Q31::MIN), Q31::MIN);
        assert!(Q31::MAX.saturating_add(Q31(1)).in_range());
    }

    #[test]
    fn saturating_add_matches_clip_commutes_and_has_zero_identity() {
        let mut state = 0x1234_5678_u32;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            (state as i32) % ONE
        };
        for _ in 0..200 {
            let a = Q31(next());
            let b = Q31(next());
            let expected =
                (i64::from(a.0) + i64::from(b.0)).clamp(-i64::from(ONE), i64::from(ONE)) as i32;
            let sum = a.saturating_add(b);
            assert_eq!(sum.0, expected);
            assert!(sum.in_range());
            assert_eq!(sum, b.saturating_add(a));
            assert_eq!(a.saturating_add(Q31::SILENCE), a);
            assert_eq!(Q31::SILENCE.saturating_add(a), a);
        }
        assert_eq!(Q31::MIN.saturating_add(Q31::MAX), Q31::SILENCE);
        assert_eq!(Q31::MAX.saturating_add(Q31(1)), Q31::MAX);
        assert_eq!(Q31::MIN.saturating_add(Q31(-1)), Q31::MIN);
    }

    #[test]
    fn saturating_add_is_not_associative_witness() {
        let left = Q31::MAX.saturating_add(Q31::MAX).saturating_add(Q31::MIN);
        let right = Q31::MAX.saturating_add(Q31::MAX.saturating_add(Q31::MIN));
        assert_eq!(left, Q31::SILENCE);
        assert_eq!(right, Q31::MAX);
        assert_ne!(left, right);
    }

    #[test]
    fn gain_matches_integer_formula_and_stays_in_range() {
        let mut state = 0x9E37_79B9_u32;
        let mut next = || {
            state ^= state << 13;
            state ^= state >> 17;
            state ^= state << 5;
            (state as i32) % ONE
        };
        for _ in 0..200 {
            let a = Q31(next());
            let g = Q31(next());
            let raw = (i64::from(a.0) * i64::from(g.0) + (1_i64 << 29)) >> 30;
            let expected = raw.clamp(-i64::from(ONE), i64::from(ONE)) as i32;
            let out = a.gain(g);
            assert_eq!(out.0, expected);
            assert!(out.in_range());
        }
        assert_eq!(Q31::MAX.gain(Q31::MAX), Q31::MAX);
        assert_eq!(Q31::MIN.gain(Q31::MAX), Q31::MIN);
        assert_eq!(Q31::MAX.gain(Q31::SILENCE), Q31::SILENCE);
        assert_eq!(Q31::MIN.gain(Q31::SILENCE), Q31::SILENCE);
    }

    #[test]
    fn i16_roundtrip_is_close() {
        for v in [-32768i16, -1, 0, 1, 32767] {
            let q = Q31::from(v);
            let back: i16 = q.into();
            assert!((i32::from(back) - i32::from(v)).abs() <= 1);
        }
    }

    #[test]
    fn clip_is_idempotent_and_bounded() {
        for x in [-2.0f32, -1.0, -0.5, 0.0, 0.5, 1.0, 2.0, f32::NAN] {
            let c = clip(x);
            assert!((-1.0..=1.0).contains(&c));
            assert_eq!(clip(c), c);
        }
    }

    #[test]
    fn no_clip_detects_out_of_range() {
        assert!(is_no_clip(&[0.0, 0.5, -0.5, 1.0, -1.0]));
        assert!(!is_no_clip(&[1.0001]));
        assert!(!is_no_clip(&[f32::NAN]));
    }

    #[test]
    fn reason_codes_are_stable() {
        assert_eq!(UnknownReason::AssetMissing.code(), "asset_missing");
        assert_eq!(UnknownReason::VoiceStarved.code(), "voice_starved");
    }
}
