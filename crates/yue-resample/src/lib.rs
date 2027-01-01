//! 有理速率多相 FIR 重采样器（Q31 定点、确定系数、零堆分配热路径）。
//!
//! 语义：
//! - 比例 `up/down` 表示**输出样本数 / 输入样本数**（输出/输入采样率）。
//! - 输出样本 `n` 的连续时间位置是输入样本 `n * down / up`；写成
//!   `q = floor(n*down/up)`、`r = (n*down) mod up`，滤波中心在 `q + r/up`。
//! - 原型是窗函数 sinc 低通，系数在构造时用固定多项式 `sin_pi` 生成并量化到 Q31；
//!   每个相位（`r = 0..up-1`）单独归一化，使相位系数之和恰好为 `ONE`（DC 增益 1）。
//! - 每个输出使用 `2*half_len+1` 个输入抽头，范围 `q-half_len ..= q+half_len`；
//!   因此因果前瞻为 `half_len` 个输入样本（见 [`Resampler::latency_input_samples`]）。
//! - 流式：构造后 `process_into`/`flush_into` 不分配；状态只有一个固定环形输入历史。
//! - 已通过 `yue-graph::ResampleMode::PolyphaseFir` 接入图执行器异速率边与 PDC；
//!   独立使用时仍可直接流式调用。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::fmt;

use yue_core::ONE;

mod cert;
pub use cert::{ContinuousCertificate, SuggestedTolerances};

/// 最大相位数量（约分后的 `up` 上限）。
pub const MAX_PHASES: u32 = 2048;
/// 最大单边抽头数（总抽头 `2*half+1`）。
pub const MAX_HALF_LEN: usize = 128;
/// 最大系数表条目数（`up * (2*half+1)`）。
pub const MAX_COEFFICIENTS: usize = 1 << 20;

const PI: f64 = std::f64::consts::PI;

/// 重采样错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ResampleError {
    /// `up` 或 `down` 为 0。
    ZeroRatio,
    /// 约分后的 `up` 超过 [`MAX_PHASES`]。
    RatioTooLarge {
        /// 约分后的 up。
        up: u32,
        /// 约分后的 down。
        down: u32,
    },
    /// `half_len` 不在 `1..=MAX_HALF_LEN`。
    InvalidHalfLen(usize),
    /// 系数表超过 [`MAX_COEFFICIENTS`]。
    CoefficientsTooLarge {
        /// 需要的系数条目数。
        count: usize,
    },
    /// 输入样本不在 `[-ONE, ONE]`。
    InputOutOfRange {
        /// 本次输入切片中的下标。
        index: usize,
    },
    /// 输出缓冲区不足；返回前未修改状态。
    OutputTooSmall {
        /// 需要的样本数。
        needed: usize,
        /// 提供的样本数。
        got: usize,
    },
    /// 已经调用过 `flush_into` 后不能再送入新输入。
    AlreadyFlushed,
    /// 全局样本索引或计数溢出。
    PositionOverflow,
}

impl fmt::Display for ResampleError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ZeroRatio => f.write_str("resample ratio has zero component"),
            Self::RatioTooLarge { up, down } => {
                write!(
                    f,
                    "resample ratio {up}/{down} exceeds max phases {MAX_PHASES}"
                )
            }
            Self::InvalidHalfLen(h) => {
                write!(f, "half_len {h} outside 1..={MAX_HALF_LEN}")
            }
            Self::CoefficientsTooLarge { count } => {
                write!(f, "coefficient table {count} exceeds {MAX_COEFFICIENTS}")
            }
            Self::InputOutOfRange { index } => {
                write!(f, "input sample at block index {index} outside [-ONE, ONE]")
            }
            Self::OutputTooSmall { needed, got } => {
                write!(f, "output buffer needs {needed} samples, got {got}")
            }
            Self::AlreadyFlushed => f.write_str("resampler already flushed"),
            Self::PositionOverflow => f.write_str("resample position overflow"),
        }
    }
}

impl std::error::Error for ResampleError {}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// 确定性 `sin(pi * x)`：只使用 IEEE-754 基本四则运算与固定泰勒级数，
/// 不调用平台 libm 的 `sin`/`cos`。
fn sin_pi(x: f64) -> f64 {
    let n = x.floor();
    let half_n = n * 0.5;
    let sign = if half_n - half_n.floor() != 0.0 {
        -1.0
    } else {
        1.0
    };
    let mut y = x - n;
    if y > 0.5 {
        y = 1.0 - y;
    }
    let z = PI * y;
    let z2 = z * z;
    let mut term = z;
    let mut sum = z;
    let mut k = 1u32;
    while k <= 11 {
        term = -term * z2 / f64::from(2 * k * (2 * k + 1));
        sum += term;
        k += 1;
    }
    sign * sum
}

/// Blackman 窗，`t` 在 `[-1, 1]`。
fn blackman(t: f64) -> f64 {
    if !(-1.0..1.0).contains(&t) {
        return 0.0;
    }
    0.42 + 0.5 * sin_pi(t + 0.5) + 0.08 * sin_pi(2.0 * t + 0.5)
}

fn sinc(z: f64) -> f64 {
    if z.abs() < 1e-15 {
        1.0
    } else {
        sin_pi(z) / (PI * z)
    }
}

fn default_half(up: u32, down: u32) -> usize {
    let factor = if down > up {
        u64::from(down.div_ceil(up))
    } else {
        1
    };
    let half = 16u64.saturating_mul(factor).min(MAX_HALF_LEN as u64);
    half as usize
}

/// 重采样抽头质量档位。
///
/// 档位只改变默认单边抽头数 `half_len`（从而改变系数表大小、CPU 开销与滤波质量），
/// 不改变比例、输出时间轴、输出样本数或流式语义。`Standard` 与 [`Resampler::new`]
/// 完全一致。达到 [`MAX_HALF_LEN`] 封顶后，相邻高档位可能得到相同的实际抽头数，
/// 以 [`Resampler::half_len`] 为准。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResampleQuality {
    /// 默认抽头数的一半（至少 1），适合预览或低开销场景。
    Draft,
    /// 默认构造器的抽头数，与 [`Resampler::new`] 相同。
    Standard,
    /// 默认抽头数的 2 倍（封顶 [`MAX_HALF_LEN`]）。
    High,
    /// 默认抽头数的 4 倍（封顶 [`MAX_HALF_LEN`]）。
    Ultra,
}

impl ResampleQuality {
    /// 档位的稳定小写名称，供命令行与报告使用。
    #[must_use]
    pub const fn as_str(self) -> &'static str {
        match self {
            Self::Draft => "draft",
            Self::Standard => "standard",
            Self::High => "high",
            Self::Ultra => "ultra",
        }
    }

    /// 全部质量档位，按抽头数从低到高排列。
    pub const ALL: [Self; 4] = [Self::Draft, Self::Standard, Self::High, Self::Ultra];

    /// 解析档位名称（`draft` / `standard` / `high` / `ultra`，区分大小写）。
    #[must_use]
    pub fn parse(name: &str) -> Option<Self> {
        match name {
            "draft" => Some(Self::Draft),
            "standard" => Some(Self::Standard),
            "high" => Some(Self::High),
            "ultra" => Some(Self::Ultra),
            _ => None,
        }
    }
}

/// 精确非负有理数，用于证书中的频率边界与误差上界。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Rational {
    /// 分子。
    pub numerator: u32,
    /// 分母，必须非零。
    pub denominator: u32,
}

impl Rational {
    /// 与有限非负 `f64` 做精确比较（按 IEEE-754 二进制值展开，不经浮点舍入）。
    ///
    /// 位级展开假设（见 `docs/proofs/THEOREMS.md`）：`f64::to_bits()` 使用
    /// 小端数值语义的 binary64 位布局（1 位符号、11 位指数、52 位尾数，符号位
    /// 为 0）；正规数指数为 `exp_bits - 1075`，次正规数指数为 `-1074`。
    /// `u128` 交叉相乘的溢出分支按“超出可表示范围即一侧更小/更大”返回；
    /// `debug_assert!` 仅约束调用方传入有限非负数，不改变发布版行为。
    pub(crate) fn cmp_nonneg_f64(self, value: f64) -> std::cmp::Ordering {
        use std::cmp::Ordering;
        debug_assert!(value.is_finite() && value >= 0.0);
        if value == 0.0 {
            return self.numerator.cmp(&0);
        }
        let bits = value.to_bits();
        let exp_bits = ((bits >> 52) & 0x7ff) as i32;
        let fraction = bits & ((1u64 << 52) - 1);
        let (mantissa, exponent) = if exp_bits == 0 {
            (fraction, -1074i32)
        } else {
            (fraction | (1u64 << 52), exp_bits - 1075)
        };
        let lhs_num = u128::from(self.numerator);
        let den = u128::from(self.denominator);
        if exponent >= 0 {
            let shift = exponent as u32;
            let Some(product) = den.checked_mul(u128::from(mantissa)) else {
                return Ordering::Less;
            };
            if shift >= 128 || (product != 0 && product.leading_zeros() < shift) {
                return Ordering::Less;
            }
            lhs_num.cmp(&(product << shift))
        } else {
            let shift = (-exponent) as u32;
            if lhs_num == 0 {
                // 0 对任何正的次正规/小数都严格更小；不能走下面的溢出快捷分支。
                return Ordering::Less;
            }
            if shift >= 128 || lhs_num.leading_zeros() < shift {
                return Ordering::Greater;
            }
            (lhs_num << shift).cmp(&den.saturating_mul(u128::from(mantissa)))
        }
    }

    /// 精确判断 `self <= value`（`value` 为有限非负数）。
    pub(crate) fn le_f64(self, value: f64) -> bool {
        !matches!(self.cmp_nonneg_f64(value), std::cmp::Ordering::Greater)
    }

    /// 精确判断 `self >= value`（`value` 为有限非负数）。
    pub(crate) fn ge_f64(self, value: f64) -> bool {
        !matches!(self.cmp_nonneg_f64(value), std::cmp::Ordering::Less)
    }

    /// 转为浮点近似值。
    ///
    /// 依赖的位级前提：`f64::from(u32)` 对全部 `u32` 精确；真实硬件/编译器的
    /// binary64 除法遵循当前舍入模式 round-to-nearest-even，且不做 x87 扩展精度、
    /// flush-to-zero 或 double-rounding。`u32` 分子分母的比值落在 `[0, 2^32]`
    /// （非零时实际为 `[2^-32, 2^32]`），均为正规数且不会溢出；该除法结果与
    /// `Yue/F64Round.lean` 的 RNE 规格模型 `rneDivBits` 对应，误差至多 1 ulp。
    #[must_use]
    pub fn value(self) -> f64 {
        f64::from(self.numerator) / f64::from(self.denominator)
    }

    /// 返回不小于该有理数精确值的最小 `f64`。
    ///
    /// 先把分子分母精确转为 `f64` 做一次除法，再用 `le_f64` 精确核对
    /// 舍入方向；若浮点结果在精确值下方，则上移一个 `f64` 相邻值。结果可直接作为
    /// [`DesignSpec`] 容差并且保证精确比较通过。
    ///
    /// 正确性假设：`value()` 是精确值按 RNE 正确舍入（不向下偏离超过 1 ulp），
    /// `to_bits()`/`next_up()` 按 IEEE-754 相邻值语义工作；在此值域内结果不触及
    /// 次正规、NaN 或无穷。因此一次 `le_f64` 检查后至多上移一格即可到达精确最小
    /// 覆盖 `f64`；若硬件舍入模式不是 RNE，或编译器把除法折叠成不等价近似，
    /// 该端到端精化不成立（Rust 测试会尽可能在宿主上抽查边界）。
    #[must_use]
    pub fn upper_f64(self) -> f64 {
        let mut value = self.value();
        if !self.le_f64(value) {
            value = value.next_up();
        }
        value
    }

    /// 换算为以 `scale` 为基准的绝对值，例如周期/样本乘以输入采样率得到 Hz。
    #[must_use]
    pub fn scaled(self, scale: u32) -> f64 {
        self.value() * f64::from(scale)
    }
}

impl fmt::Display for Rational {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}/{}", self.numerator, self.denominator)
    }
}

/// 已证明的保护阻带频带（以输入采样率为单位）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct CertifiedStopband {
    /// 阻带下界（含），周期/输入样本。
    pub low_cycles_per_sample: Rational,
    /// 阻带上界（含），周期/输入样本。
    pub high_cycles_per_sample: Rational,
    /// 该频带内频率响应幅度上界。
    pub amplitude_bound: Rational,
}

/// 数值频响审计允许的最大频率采样点数。
pub const MAX_AUDIT_GRID: usize = 4096;

/// 自动档位选择或数值频响审计的错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum DesignError {
    /// 重采样配置或系数表构造失败。
    Resample(ResampleError),
    /// 通带上界必须是 `(0, 0.5]` 周期/输入样本内的有限数。
    InvalidPassband,
    /// 阻带下界必须大于通带上界且不超过 `0.5` 周期/输入样本，并为有限数。
    InvalidStopband,
    /// 频率网格点数必须在 `2..=MAX_AUDIT_GRID`。
    InvalidGrid,
    /// 目标纹波、复误差或阻带上界必须是非负有限数。
    InvalidTolerance,
    /// 所有标准质量档位都未达到指定验收指标。
    NoDesign,
    /// 没有任何标准质量档位的精确连续证书能证明完整请求规格。
    NoCertifiedDesign,
    /// 没有任何自定义 `half_len` 的精确连续证书能证明完整请求规格。
    NoCertifiedCustomDesign,
    /// 规格的约分速率与所验证重采样器的速率不一致。
    RatioMismatch {
        /// 规格约分后的输出/输入速率分子。
        spec_up: u32,
        /// 规格约分后的输出/输入速率分母。
        spec_down: u32,
        /// 重采样器约分后的输出/输入速率分子。
        resampler_up: u32,
        /// 重采样器约分后的输出/输入速率分母。
        resampler_down: u32,
    },
}

impl From<ResampleError> for DesignError {
    fn from(error: ResampleError) -> Self {
        Self::Resample(error)
    }
}

impl fmt::Display for DesignError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Resample(error) => write!(f, "resample error: {error}"),
            Self::InvalidPassband => {
                f.write_str("passband must be finite and in (0, 0.5] cycles/sample")
            }
            Self::InvalidStopband => {
                f.write_str("stopband must be finite, greater than passband, and <= 0.5 cycles/sample")
            }
            Self::InvalidGrid => write!(f, "grid points must be in 2..={MAX_AUDIT_GRID}"),
            Self::InvalidTolerance => {
                f.write_str("target ripple, complex error and stopband gain must be non-negative finite numbers")
            }
            Self::NoDesign => f.write_str("no standard quality tier meets the requested limits"),
            Self::NoCertifiedDesign => f.write_str(
                "no standard quality tier has a continuous certificate covering the full requested limits",
            ),
            Self::NoCertifiedCustomDesign => f.write_str(
                "no custom half_len has a continuous certificate covering the full requested limits",
            ),
            Self::RatioMismatch {
                spec_up,
                spec_down,
                resampler_up,
                resampler_down,
            } => write!(
                f,
                "spec ratio {spec_up}/{spec_down} does not match resampler ratio {resampler_up}/{resampler_down}"
            ),
        }
    }
}

impl std::error::Error for DesignError {}

/// 对给定多相 FIR 表做数值频响审计的结果。
///
/// 频带以**输入采样率**归一化（周期/输入样本）。通带和阻带由有限频率网格
/// 采样评估，取所有相位中的最坏值；这是可重复的数值测量，不是连续频带的
/// 形式证书。仅当比例、质量档位/抽头数与 [`design_certificate`] 精确匹配时，
/// `certificate` 才附带 Lean 证明的解析界；数值测量不能替代该证书。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct ResponseAudit {
    /// 约分后的输出/输入速率分子。
    pub up: u32,
    /// 约分后的输出/输入速率分母。
    pub down: u32,
    /// 单边抽头数。
    pub half_len: usize,
    /// 总抽头数 `2 * half_len + 1`。
    pub taps: usize,
    /// 通带采样上界（周期/输入样本）。
    pub passband_cycles_per_sample: f64,
    /// 阻带采样下界（周期/输入样本）；未请求阻带时为 `None`。
    pub stopband_cycles_per_sample: Option<f64>,
    /// 每个频带使用的采样点数（含两端）。
    pub grid_points: usize,
    /// 通带内所有相位、所有采样频点的最大幅度纹波 `max ||H|-1|`。
    pub passband_max_ripple: f64,
    /// 通带内所有相位、所有采样频点的最大复误差 `max |H-1|`。
    /// 上采样时所有输出镜像的幅度都受此值控制（对相位误差取平均/三角不等式）。
    pub passband_max_complex_error: f64,
    /// 阻带内所有相位、所有采样频点的最大幅度增益 `max |H|`；未请求时为 `None`。
    ///
    /// 阻带仅对降采样（`up < down`）有实际混叠意义：输入高于输出 Nyquist 的
    /// 频率会折叠回基带。上采样（`up >= down`）的输入 Nyquist 内全部是通带，
    /// 镜像抑制由 [`Self::passband_max_complex_error`] 描述，不应把
    /// `[stop, 0.5]` 当作目标为 0 的阻带。
    pub stopband_max_gain: Option<f64>,
    /// 精确匹配的已证明设计证书；未匹配时为 `None`。
    pub certificate: Option<&'static DesignCertificate>,
    /// 针对本次请求频带的任意设计精确整数连续频带证书；
    /// 精确证明成功时为 `Some`，否则为 `None`（此时只有上面的有限网格数值测量）。
    pub continuous_certificate: Option<ContinuousCertificate>,
}

impl ResponseAudit {
    /// 阻带最小衰减（dB，正值表示抑制量）；未请求阻带时返回 `None`，
    /// 阻带增益为 0 时返回无穷大。
    #[must_use]
    pub fn stopband_rejection_db(&self) -> Option<f64> {
        self.stopband_max_gain.map(|gain| {
            if gain == 0.0 {
                f64::INFINITY
            } else {
                -20.0 * gain.log10()
            }
        })
    }
}

/// 降采样阻带验收条件：输入频率从 `cycles_per_sample` 到 0.5 的频率响应
/// 幅度不得超过 `max_gain`。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct StopbandSpec {
    /// 阻带下界（周期/输入样本），大于通带上界且 `<= 0.5`。
    pub cycles_per_sample: f64,
    /// 阻带内允许的最大幅度增益。
    pub max_gain: f64,
}

/// 自动选择质量档位所用的验收规格。
///
/// 在当前窗函数 sinc 设计的四个标准档位中，挑选满足各项要求的抽头数最小档位。
/// 通带/阻带以输入采样率归一化（周期/样本），网格采样评估是数值验收，
/// 不构成形式化证明。上采样（`up >= down`）通常不设置 `stopband`，此时用
/// `max_passband_ripple` 与可选的 `max_passband_complex_error` 约束通带和镜像；
/// 降采样（`up < down`）可设置 `stopband` 约束混叠抑制。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DesignSpec {
    /// 输出/输入速率分子（可未约分）。
    pub up: u32,
    /// 输出/输入速率分母（可未约分）。
    pub down: u32,
    /// 通带上界（周期/输入样本），`(0, 0.5]`。
    pub passband_cycles_per_sample: f64,
    /// 通带内允许的最大幅度纹波。
    pub max_passband_ripple: f64,
    /// 通带内允许的最大复误差；`None` 表示不约束。
    pub max_passband_complex_error: Option<f64>,
    /// 降采样的阻带验收条件；`None` 表示不约束阻带。
    pub stopband: Option<StopbandSpec>,
    /// 每个频带的采样点数（含两端），`2..=MAX_AUDIT_GRID`。
    pub grid_points: usize,
}

/// 自动选择的档位与数值审计结果。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct DesignChoice {
    /// 选中的标准质量档位。
    pub quality: ResampleQuality,
    /// 该档位的数值频响审计。
    pub audit: ResponseAudit,
    /// 该档位系数表与环形历史缓冲合计占用的 `i32` 样本数。
    pub work_samples: usize,
    /// 针对所选档位与请求频带现场生成的精确整数连续频带证书；
    /// 整数谓词不能证明时为 `None`，此时只有数值审计结果可用。
    pub continuous_certificate: Option<ContinuousCertificate>,
}

/// 按最小可证自定义抽头数搜索得到的设计结果。
#[derive(Clone, Debug, PartialEq)]
pub struct CustomDesignChoice {
    /// 首个能给出覆盖请求规格连续证书的单边抽头数。
    pub half_len: usize,
    /// 该抽头数实例的数值频响审计（已填入严格连续证书）。
    pub audit: ResponseAudit,
    /// 该实例系数表与环形历史缓冲合计占用的 `i32` 样本数。
    pub work_samples: usize,
    /// 满足完整请求规格的连续证书。
    pub continuous_certificate: ContinuousCertificate,
}

/// 连续证书相对设计规格的逐项检查结果。
///
/// 五个布尔项分别对应：通带频带覆盖、纹波界、可选复误差界、阻带频带覆盖与
/// 阻带幅度界。未请求阻带时两个阻带项恒为 `true`。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SpecCheck {
    /// 证书通带上界是否覆盖请求通带上界。
    pub passband_covered: bool,
    /// 通带纹波上界是否不超过请求容差。
    pub ripple_ok: bool,
    /// 复误差上界是否不超过请求容差（未约束时为 `true`）。
    pub complex_ok: bool,
    /// 证书阻带下界是否不高于请求阻带下界（未请求阻带时为 `true`）。
    pub stopband_covered: bool,
    /// 阻带幅度上界是否不超过请求容差（未请求阻带时为 `true`）。
    pub stopband_amplitude_ok: bool,
}

impl SpecCheck {
    /// 所有检查项是否全部通过。
    #[must_use]
    pub const fn all_ok(self) -> bool {
        self.passband_covered
            && self.ripple_ok
            && self.complex_ok
            && self.stopband_covered
            && self.stopband_amplitude_ok
    }

    /// 未通过的检查项数量（`0` 表示全部通过）。
    #[must_use]
    pub const fn failure_count(self) -> usize {
        (!self.passband_covered) as usize
            + (!self.ripple_ok) as usize
            + (!self.complex_ok) as usize
            + (!self.stopband_covered) as usize
            + (!self.stopband_amplitude_ok) as usize
    }
}

/// 单个标准档位在严格连续证书模式下的诊断记录。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct VerifiedAttempt {
    /// 该档位名称。
    pub quality: ResampleQuality,
    /// 该档位实际使用的单边抽头数。
    pub half_len: usize,
    /// 覆盖完整请求频带的连续证书；无法生成时为 `None`。
    pub certificate: Option<ContinuousCertificate>,
    /// 证书与规格的逐项比较；证书不存在时为 `None`。
    pub check: Option<SpecCheck>,
}

impl VerifiedAttempt {
    /// 该档位是否通过全部严格检查（证书存在且五项检查全通过）。
    #[must_use]
    pub fn accepted(&self) -> bool {
        self.certificate.is_some() && self.check.is_some_and(SpecCheck::all_ok)
    }
}

/// 单个重采样器实例针对规格做严格连续证书检查的结果。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct SpecVerification {
    /// 覆盖完整请求频带的连续证书；整数谓词不能证明时为 `None`。
    pub certificate: Option<ContinuousCertificate>,
    /// 证书与规格的逐项检查；证书不存在时为 `None`。
    pub check: Option<SpecCheck>,
}

impl SpecVerification {
    /// 证书存在且五项检查全部通过。
    #[must_use]
    pub fn accepted(&self) -> bool {
        self.certificate.is_some() && self.check.is_some_and(SpecCheck::all_ok)
    }
}

/// [`DesignSpec::diagnose_verified`] 的完整诊断结果。
#[derive(Clone, Debug, PartialEq)]
pub struct VerifiedDiagnosis {
    /// 按实际抽头数从小到大排列的档位诊断记录。
    pub attempts: Vec<VerifiedAttempt>,
    /// 是否至少有一个档位通过全部严格检查。
    pub accepted: bool,
}

impl DesignSpec {
    /// 校验规格各参数，顺序与 [`Self::design`] 一致。
    fn validate(&self) -> Result<(), DesignError> {
        validate_passband(self.passband_cycles_per_sample)?;
        validate_grid(self.grid_points)?;
        validate_tolerance(self.max_passband_ripple)?;
        if let Some(complex) = self.max_passband_complex_error {
            validate_tolerance(complex)?;
        }
        if let Some(stopband) = self.stopband {
            validate_stopband(self.passband_cycles_per_sample, stopband.cycles_per_sample)?;
            validate_tolerance(stopband.max_gain)?;
        }
        let _ = Resampler::plan_default(self.up, self.down)?;
        Ok(())
    }

    /// 按实际抽头数从小到大返回去重后的标准档位候选。
    fn candidates(&self) -> Result<Vec<(usize, ResampleQuality)>, DesignError> {
        let mut candidates: Vec<(usize, ResampleQuality)> = Vec::new();
        for quality in ResampleQuality::ALL {
            let (_, _, half) = match Resampler::plan_quality(self.up, self.down, quality) {
                Ok(plan) => plan,
                Err(ResampleError::CoefficientsTooLarge { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            if !candidates.iter().any(|&(h, _)| h == half) {
                candidates.push((half, quality));
            }
        }
        candidates.sort_by_key(|&(half, _)| half);
        Ok(candidates)
    }

    /// 按通带与可选阻带验收条件挑选最小标准档位。
    ///
    /// 档位只在 `Draft`/`Standard`/`High`/`Ultra` 中搜索；对达到
    /// [`MAX_HALF_LEN`] 后抽头数相同的档位只评估一次（按较低档位报告）。
    /// 评估使用 [`Resampler::audit`] 的有限网格数值测量，不是形式化证书。
    ///
    /// # Errors
    ///
    /// 比例、频带、网格点数、容差非法时返回对应的 [`DesignError`]；
    /// 没有任何标准档位满足要求时返回 [`DesignError::NoDesign`]。
    pub fn design(&self) -> Result<DesignChoice, DesignError> {
        self.validate()?;
        let candidates = self.candidates()?;
        for (_, quality) in candidates {
            let resampler = match Resampler::with_quality(self.up, self.down, quality) {
                Ok(resampler) => resampler,
                Err(ResampleError::CoefficientsTooLarge { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            let mut audit = resampler.audit(
                self.passband_cycles_per_sample,
                self.stopband.map(|stop| stop.cycles_per_sample),
                self.grid_points,
            )?;
            let mut meets = audit.passband_max_ripple <= self.max_passband_ripple;
            if let Some(limit) = self.max_passband_complex_error {
                meets &= audit.passband_max_complex_error <= limit;
            }
            if let Some(stopband) = self.stopband {
                meets &= audit
                    .stopband_max_gain
                    .is_some_and(|gain| gain <= stopband.max_gain);
            }
            if meets {
                // 数值审计通过后，优先尝试生成覆盖完整请求频带的严格证书，
                // 让默认设计路径在可行时直接携带可核对的 `verified` 结果；
                // 若只有量化子集证书可用，则保留它并在 CLI 中标注为 audited。
                let mut certificate = audit.continuous_certificate;
                if let Ok(verification) = resampler.verify_spec(self) {
                    if verification.accepted() {
                        if let Some(cert) = verification.certificate {
                            certificate = Some(cert);
                            audit.continuous_certificate = Some(cert);
                        }
                    }
                }
                let work_samples = Resampler::quality_work_samples(self.up, self.down, quality)?;
                return Ok(DesignChoice {
                    quality,
                    audit,
                    work_samples,
                    continuous_certificate: certificate,
                });
            }
        }
        Err(DesignError::NoDesign)
    }

    /// 按精确连续证书挑选满足完整请求规格的最小标准档位。
    ///
    /// 与 [`Self::design`] 用有限网格数值测量挑选档位不同，本方法要求所选档位
    /// 的整数系数表能生成覆盖**完整请求频带**的连续证书（通带向上、阻带向下
    /// 量化到 `1/4096`，因此证书频带是请求频带的超集），并且证书中的纹波界、
    /// 复误差界与阻带幅度界按精确有理比较均不超过请求容差。成功返回的选择中
    /// `continuous_certificate` 必为 `Some` 且已满足 [`ContinuousCertificate::covers_spec`]；
    /// 否则返回 [`DesignError::NoCertifiedDesign`]。
    ///
    /// # Errors
    ///
    /// 参数非法时返回对应 [`DesignError`]；没有任何档位能给出覆盖请求规格的
    /// 连续证书时返回 [`DesignError::NoCertifiedDesign`]。
    pub fn design_verified(&self) -> Result<DesignChoice, DesignError> {
        self.validate()?;
        let candidates = self.candidates()?;
        for (_, quality) in candidates {
            let resampler = match Resampler::with_quality(self.up, self.down, quality) {
                Ok(resampler) => resampler,
                Err(ResampleError::CoefficientsTooLarge { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            let verification = resampler.verify_spec(self)?;
            if !verification.accepted() {
                continue;
            }
            let Some(certificate) = verification.certificate else {
                continue;
            };
            let mut audit = resampler.audit(
                self.passband_cycles_per_sample,
                self.stopband.map(|stop| stop.cycles_per_sample),
                self.grid_points,
            )?;
            audit.continuous_certificate = Some(certificate);
            let work_samples = Resampler::quality_work_samples(self.up, self.down, quality)?;
            return Ok(DesignChoice {
                quality,
                audit,
                work_samples,
                continuous_certificate: Some(certificate),
            });
        }
        Err(DesignError::NoCertifiedDesign)
    }

    /// 从 `1..=MAX_HALF_LEN` 逐个搜索首个满足完整请求规格的自定义抽头数。
    ///
    /// 对每个候选抽头数构造 [`Resampler::with_half_len`] 实例并调用
    /// [`Resampler::verify_spec`]，返回首个 `accepted()` 的实例（因此是全局最小
    /// 可行 `half_len`，不依赖标准四档或单调性假设）。没有任何抽头数通过时返回
    /// [`DesignError::NoCertifiedCustomDesign`]。
    ///
    /// # Errors
    ///
    /// 参数非法时返回对应 [`DesignError`]；`1..=MAX_HALF_LEN` 内没有任何抽头数
    /// 能给出覆盖完整请求规格的连续证书时返回
    /// [`DesignError::NoCertifiedCustomDesign`]。
    pub fn min_verified_half_len(&self) -> Result<CustomDesignChoice, DesignError> {
        self.validate()?;
        for half_len in 1..=MAX_HALF_LEN {
            let resampler = match Resampler::with_half_len(self.up, self.down, half_len) {
                Ok(resampler) => resampler,
                Err(ResampleError::CoefficientsTooLarge { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            if !cert::phases_can_meet_spec(resampler.up, resampler.half, &resampler.coeffs, self) {
                continue;
            }
            let verification = resampler.verify_spec(self)?;
            if !verification.accepted() {
                continue;
            }
            let Some(certificate) = verification.certificate else {
                continue;
            };
            let mut audit = resampler.audit(
                self.passband_cycles_per_sample,
                self.stopband.map(|stop| stop.cycles_per_sample),
                self.grid_points,
            )?;
            audit.continuous_certificate = Some(certificate);
            return Ok(CustomDesignChoice {
                half_len,
                audit,
                work_samples: resampler.work_samples(),
                continuous_certificate: certificate,
            });
        }
        Err(DesignError::NoCertifiedCustomDesign)
    }

    /// 诊断每个标准档位为什么能或不能通过严格连续证书检查。
    ///
    /// 与 [`Self::design_verified`] 搜索相同的候选集合（按实际抽头数去重排序），
    /// 对每个档位记录是否生成了覆盖完整请求频带的证书，以及证书相对请求规格的
    /// 逐项比较结果。该函数仅做诊断，不改变档位选择，也不代替证书本身。
    ///
    /// # Errors
    ///
    /// 参数非法时返回对应 [`DesignError`]（与 [`Self::design_verified`] 相同）。
    pub fn diagnose_verified(&self) -> Result<VerifiedDiagnosis, DesignError> {
        self.validate()?;
        let candidates = self.candidates()?;
        let mut attempts = Vec::with_capacity(candidates.len());
        for (_, quality) in candidates {
            let resampler = match Resampler::with_quality(self.up, self.down, quality) {
                Ok(resampler) => resampler,
                Err(ResampleError::CoefficientsTooLarge { .. }) => continue,
                Err(error) => return Err(error.into()),
            };
            let verification = resampler.verify_spec(self)?;
            attempts.push(VerifiedAttempt {
                quality,
                half_len: resampler.half,
                certificate: verification.certificate,
                check: verification.check,
            });
        }
        let accepted = attempts.iter().any(VerifiedAttempt::accepted);
        Ok(VerifiedDiagnosis { attempts, accepted })
    }
}

/// 与某个默认多相 FIR 设计精确对应的解析证书。
///
/// 证书由 `research/resample-error-bound` 的 Lean/Mathlib 工程给出，适用于约分比例和
/// `half_len` 都与该结构相同的系数表；频带以输入采样率归一化，乘以输入采样率即可换算为
/// Hz。固定整数表的回归指纹测试会在系数生成器变化时失败，提醒同步复核证书。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct DesignCertificate {
    /// 设计名称。
    pub name: &'static str,
    /// 约分后的输出/输入速率分子。
    pub up: u32,
    /// 约分后的输出/输入速率分母。
    pub down: u32,
    /// 单边抽头数。
    pub half_len: usize,
    /// 通带上界（含），周期/输入样本。
    pub passband_high_cycles_per_sample: Rational,
    /// 通带幅度纹波上界。
    pub passband_ripple_bound: Rational,
    /// 通带复误差上界。
    pub passband_complex_error_bound: Rational,
    /// 通带去相位响应导数模上界；半带证书未给出时为 `None`。
    pub passband_derivative_bound: Option<Rational>,
    /// 已证明的保护阻带；没有高于输出 Nyquist 承诺时为 `None`。
    pub guarded_stopband: Option<CertifiedStopband>,
}

impl DesignCertificate {
    /// 通带上界在给定输入采样率下对应的 Hz。
    #[must_use]
    pub fn passband_high_hz(&self, input_sample_rate: u32) -> f64 {
        self.passband_high_cycles_per_sample
            .scaled(input_sample_rate)
    }

    /// 保护阻带下界（Hz）；无保护阻带时返回 `None`。
    #[must_use]
    pub fn stopband_low_hz(&self, input_sample_rate: u32) -> Option<f64> {
        self.guarded_stopband
            .map(|band| band.low_cycles_per_sample.scaled(input_sample_rate))
    }

    /// 保护阻带上界（Hz）；无保护阻带时返回 `None`。
    #[must_use]
    pub fn stopband_high_hz(&self, input_sample_rate: u32) -> Option<f64> {
        self.guarded_stopband
            .map(|band| band.high_cycles_per_sample.scaled(input_sample_rate))
    }
}

static CERTIFIED_DESIGNS: [DesignCertificate; 3] = [
    DesignCertificate {
        name: "147/160 downsampling (48 kHz -> 44.1 kHz)",
        up: 147,
        down: 160,
        half_len: 32,
        passband_high_cycles_per_sample: Rational {
            numerator: 3,
            denominator: 8,
        },
        passband_ripple_bound: Rational {
            numerator: 1,
            denominator: 3900,
        },
        passband_complex_error_bound: Rational {
            numerator: 1,
            denominator: 80,
        },
        passband_derivative_bound: Some(Rational {
            numerator: 1,
            denominator: 225,
        }),
        guarded_stopband: Some(CertifiedStopband {
            low_cycles_per_sample: Rational {
                numerator: 63,
                denominator: 128,
            },
            high_cycles_per_sample: Rational {
                numerator: 1,
                denominator: 2,
            },
            amplitude_bound: Rational {
                numerator: 1,
                denominator: 100,
            },
        }),
    },
    DesignCertificate {
        name: "160/147 upsampling (44.1 kHz -> 48 kHz)",
        up: 160,
        down: 147,
        half_len: 16,
        passband_high_cycles_per_sample: Rational {
            numerator: 5,
            denominator: 12,
        },
        passband_ripple_bound: Rational {
            numerator: 1,
            denominator: 1100,
        },
        passband_complex_error_bound: Rational {
            numerator: 1,
            denominator: 24,
        },
        passband_derivative_bound: Some(Rational {
            numerator: 1,
            denominator: 70,
        }),
        guarded_stopband: None,
    },
    DesignCertificate {
        name: "1/2 halfband downsampling (48 kHz -> 24 kHz)",
        up: 1,
        down: 2,
        half_len: 32,
        passband_high_cycles_per_sample: Rational {
            numerator: 3,
            denominator: 16,
        },
        passband_ripple_bound: Rational {
            numerator: 1,
            denominator: 3000,
        },
        passband_complex_error_bound: Rational {
            numerator: 1,
            denominator: 3000,
        },
        passband_derivative_bound: None,
        guarded_stopband: Some(CertifiedStopband {
            low_cycles_per_sample: Rational {
                numerator: 5,
                denominator: 16,
            },
            high_cycles_per_sample: Rational {
                numerator: 1,
                denominator: 2,
            },
            amplitude_bound: Rational {
                numerator: 1,
                denominator: 3000,
            },
        }),
    },
];

/// 查询与约分比例 `up/down` 及 `half_len` 精确匹配的已证明默认设计证书。
///
/// 输入参数可以未约分；只匹配完全相同的约分比例和单边抽头数。
#[must_use]
pub fn design_certificate(
    up: u32,
    down: u32,
    half_len: usize,
) -> Option<&'static DesignCertificate> {
    if up == 0 || down == 0 {
        return None;
    }
    let g = gcd(up, down);
    let u = up / g;
    let d = down / g;
    CERTIFIED_DESIGNS
        .iter()
        .find(|cert| cert.up == u && cert.down == d && cert.half_len == half_len)
}

fn validate_passband(passband: f64) -> Result<(), DesignError> {
    if !passband.is_finite() || passband <= 0.0 || passband > 0.5 {
        return Err(DesignError::InvalidPassband);
    }
    Ok(())
}

fn validate_stopband(passband: f64, stopband: f64) -> Result<(), DesignError> {
    if !stopband.is_finite() || stopband <= passband || stopband > 0.5 {
        return Err(DesignError::InvalidStopband);
    }
    Ok(())
}

fn validate_grid(grid_points: usize) -> Result<(), DesignError> {
    if !(2..=MAX_AUDIT_GRID).contains(&grid_points) {
        return Err(DesignError::InvalidGrid);
    }
    Ok(())
}

fn validate_tolerance(value: f64) -> Result<(), DesignError> {
    if !value.is_finite() || value < 0.0 {
        return Err(DesignError::InvalidTolerance);
    }
    Ok(())
}

/// 预计算系数的有理速率多相 FIR 重采样器。
#[derive(Clone, Debug)]
pub struct Resampler {
    up: u32,
    down: u32,
    half: usize,
    taps: usize,
    coeffs: Vec<i32>,
    ring: Vec<i32>,
    ring_pos: usize,
    in_count: u64,
    next_out: u64,
    flushed: bool,
}

fn reduced_ratio(up: u32, down: u32) -> Result<(u32, u32), ResampleError> {
    if up == 0 || down == 0 {
        return Err(ResampleError::ZeroRatio);
    }
    let g = gcd(up, down);
    let u = up / g;
    let d = down / g;
    if u > MAX_PHASES {
        return Err(ResampleError::RatioTooLarge { up: u, down: d });
    }
    Ok((u, d))
}

fn validate_count(up: u32, half: usize) -> Result<(usize, usize), ResampleError> {
    let taps = half
        .checked_mul(2)
        .and_then(|x| x.checked_add(1))
        .ok_or(ResampleError::PositionOverflow)?;
    let count = (up as usize)
        .checked_mul(taps)
        .ok_or(ResampleError::PositionOverflow)?;
    if count > MAX_COEFFICIENTS {
        return Err(ResampleError::CoefficientsTooLarge { count });
    }
    Ok((taps, count))
}

fn quality_half(base: usize, quality: ResampleQuality) -> usize {
    match quality {
        ResampleQuality::Draft => (base / 2).max(1),
        ResampleQuality::Standard => base,
        ResampleQuality::High => base.saturating_mul(2).min(MAX_HALF_LEN),
        ResampleQuality::Ultra => base.saturating_mul(4).min(MAX_HALF_LEN),
    }
}

fn validate_default_plan(up: u32, down: u32) -> Result<(u32, u32, usize), ResampleError> {
    let (u, d) = reduced_ratio(up, down)?;
    let half = default_half(u, d);
    validate_count(u, half)?;
    Ok((u, d, half))
}

impl Resampler {
    /// 校验默认抽头配置并返回约分后的 `(up, down, half_len)`，不分配系数表。
    ///
    /// # Errors
    ///
    /// 比例为 0、约分后 `up > MAX_PHASES` 或默认系数表超过
    /// [`MAX_COEFFICIENTS`] 时返回 [`ResampleError`]。
    pub fn plan_default(up: u32, down: u32) -> Result<(u32, u32, usize), ResampleError> {
        validate_default_plan(up, down)
    }

    /// 按质量档位校验抽头配置，返回约分后的 `(up, down, half_len)`，不分配系数表。
    ///
    /// `Standard` 与 [`Resampler::plan_default`] 返回完全相同的三元组。
    ///
    /// # Errors
    ///
    /// 同 [`Resampler::plan_default`]。
    pub fn plan_quality(
        up: u32,
        down: u32,
        quality: ResampleQuality,
    ) -> Result<(u32, u32, usize), ResampleError> {
        let (u, d, base) = validate_default_plan(up, down)?;
        let half = quality_half(base, quality);
        validate_count(u, half)?;
        Ok((u, d, half))
    }

    /// 默认配置下系数表与环形历史缓冲合计占用的 `i32` 样本数（不分配）。
    ///
    /// # Errors
    ///
    /// 同 [`Resampler::plan_default`]。
    pub fn default_work_samples(up: u32, down: u32) -> Result<usize, ResampleError> {
        let (u, _d, half) = validate_default_plan(up, down)?;
        Self::work_samples_for(u, half)
    }

    /// 指定质量档位下系数表与环形历史缓冲合计占用的 `i32` 样本数（不分配）。
    ///
    /// # Errors
    ///
    /// 同 [`Resampler::plan_default`]。
    pub fn quality_work_samples(
        up: u32,
        down: u32,
        quality: ResampleQuality,
    ) -> Result<usize, ResampleError> {
        let (u, _d, half) = Self::plan_quality(up, down, quality)?;
        Self::work_samples_for(u, half)
    }

    fn work_samples_for(up: u32, half: usize) -> Result<usize, ResampleError> {
        let (taps, coeffs) = validate_count(up, half)?;
        coeffs
            .checked_add(taps)
            .ok_or(ResampleError::PositionOverflow)
    }

    /// 用默认单边抽头数构造：`half_len = min(128, 16 * max(1, ceil(down/up)))`。
    ///
    /// # Errors
    ///
    /// 比例为 0、约分后 `up > MAX_PHASES`、系数表过大时返回 [`ResampleError`]。
    pub fn new(up: u32, down: u32) -> Result<Self, ResampleError> {
        let (u, d, half) = validate_default_plan(up, down)?;
        Self::with_half_len_reduced(u, d, half)
    }

    /// 按质量档位构造重采样器。
    ///
    /// `Standard` 与 [`Resampler::new`] 的系数表与输出逐样本一致。
    ///
    /// # Errors
    ///
    /// 比例为 0、约分后 `up > MAX_PHASES`、系数表过大时返回 [`ResampleError`]。
    pub fn with_quality(
        up: u32,
        down: u32,
        quality: ResampleQuality,
    ) -> Result<Self, ResampleError> {
        let (u, d, half) = Self::plan_quality(up, down, quality)?;
        Self::with_half_len_reduced(u, d, half)
    }

    /// 指定单边抽头数构造（总抽头 `2*half_len+1`）。
    ///
    /// # Errors
    ///
    /// 同上；`half_len` 必须在 `1..=MAX_HALF_LEN`。
    pub fn with_half_len(up: u32, down: u32, half_len: usize) -> Result<Self, ResampleError> {
        let (u, d) = reduced_ratio(up, down)?;
        if half_len == 0 || half_len > MAX_HALF_LEN {
            return Err(ResampleError::InvalidHalfLen(half_len));
        }
        Self::with_half_len_reduced(u, d, half_len)
    }

    fn with_half_len_reduced(up: u32, down: u32, half: usize) -> Result<Self, ResampleError> {
        let (taps, count) = validate_count(up, half)?;
        let cut = if up >= down {
            0.5
        } else {
            0.5 * f64::from(up) / f64::from(down)
        };
        let pi_one = f64::from(ONE);
        let mut coeffs = vec![0i32; count];
        for phase in 0..up as usize {
            let frac = phase as f64 / f64::from(up);
            let base = phase * taps;
            let mut sum = 0i64;
            for j in 0..taps {
                let m = j as isize - half as isize;
                let x = m as f64 - frac;
                let w = blackman(x / (half as f64 + 1.0));
                let raw = 2.0 * cut * sinc(2.0 * cut * x) * w;
                let q = (raw * pi_one).round();
                let q = if q > pi_one {
                    ONE as i64
                } else if q < -pi_one {
                    -(ONE as i64)
                } else {
                    q as i64
                };
                sum += q;
                coeffs[base + j] = q as i32;
            }
            // 把中心抽头（m=0，即 j=half）调整到该相位系数和恰为 ONE。
            let center = base + half;
            let adjusted = i64::from(coeffs[center]) + (i64::from(ONE) - sum);
            coeffs[center] = adjusted.clamp(i64::from(i32::MIN), i64::from(i32::MAX)) as i32;
        }
        Ok(Self {
            up,
            down,
            half,
            taps,
            coeffs,
            ring: vec![0; taps],
            ring_pos: 0,
            in_count: 0,
            next_out: 0,
            flushed: false,
        })
    }

    /// 约分后的输出/输入速率分子。
    #[must_use]
    pub fn up(&self) -> u32 {
        self.up
    }

    /// 约分后的输出/输入速率分母。
    #[must_use]
    pub fn down(&self) -> u32 {
        self.down
    }

    /// 单边抽头数 `K`（总抽头 `2K+1`）。
    #[must_use]
    pub fn half_len(&self) -> usize {
        self.half
    }

    /// 总抽头数。
    #[must_use]
    pub fn taps(&self) -> usize {
        self.taps
    }

    /// 返回当前实例精确匹配的已证明设计证书；比例或抽头数不匹配时返回 `None`。
    #[must_use]
    pub fn certificate(&self) -> Option<&'static DesignCertificate> {
        design_certificate(self.up, self.down, self.half)
    }

    /// 为当前整数系数表生成任意频带的精确连续频带证书。
    ///
    /// 与 [`Self::audit`] 的有限网格数值测量不同，该方法对每个相位执行与
    /// `research/resample-error-bound/Fir/Certificate.lean` 中 `passOKG` /
    /// `stopOKG` 相同的任意精度整数谓词；成功时返回的界对连续频带内所有
    /// 频率成立。通带边界向下、阻带边界向上量化到 `1/4096` 周期/输入样本
    /// （即返回证书覆盖的频带是请求频带的子集）。整数谓词或覆盖参数无法
    /// 证明时返回 `Ok(None)`，调用方仍可使用 [`Self::audit`] 的数值结果。
    ///
    /// # Errors
    ///
    /// 通带/阻带参数非法时返回对应的 [`DesignError`]。
    pub fn continuous_certificate(
        &self,
        passband_cycles_per_sample: f64,
        stopband_cycles_per_sample: Option<f64>,
    ) -> Result<Option<ContinuousCertificate>, DesignError> {
        validate_passband(passband_cycles_per_sample)?;
        if let Some(stopband) = stopband_cycles_per_sample {
            validate_stopband(passband_cycles_per_sample, stopband)?;
        }
        Ok(cert::certify(
            self.up,
            self.down,
            self.half,
            &self.coeffs,
            passband_cycles_per_sample,
            stopband_cycles_per_sample,
        ))
    }

    fn band_metrics(&self, start: f64, end: f64, target: f64, grid_points: usize) -> (f64, f64) {
        let inv_scale = 1.0 / f64::from(ONE);
        let mut zpow = vec![(0.0f64, 0.0f64); self.taps];
        let mut max_amp = 0.0f64;
        let mut max_complex = 0.0f64;
        let denom = (grid_points - 1) as f64;
        for i in 0..grid_points {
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
            let base_angle = -w * (self.half as f64);
            for phase in 0..self.up as usize {
                let base = phase * self.taps;
                let row = &self.coeffs[base..base + self.taps];
                let mut sum_re = 0.0f64;
                let mut sum_im = 0.0f64;
                for (j, &q) in row.iter().enumerate() {
                    if q != 0 {
                        let c = f64::from(q);
                        sum_re += c * zpow[j].0;
                        sum_im += c * zpow[j].1;
                    }
                }
                let angle = base_angle - w * (phase as f64 / f64::from(self.up));
                let (sin_p, cos_p) = angle.sin_cos();
                let h_re = (sum_re * cos_p - sum_im * sin_p) * inv_scale;
                let h_im = (sum_re * sin_p + sum_im * cos_p) * inv_scale;
                let magnitude = h_re.hypot(h_im);
                let amp_err = (magnitude - target).abs();
                let complex_err = (h_re - target).hypot(h_im);
                if amp_err > max_amp {
                    max_amp = amp_err;
                }
                if complex_err > max_complex {
                    max_complex = complex_err;
                }
            }
        }
        (max_amp, max_complex)
    }

    /// 返回当前实例系数表与环形历史缓冲合计占用的 `i32` 样本数。
    #[must_use]
    pub fn work_samples(&self) -> usize {
        self.coeffs.len() + self.ring.len()
    }

    /// 用覆盖完整请求频带的精确连续证书检查该实例是否满足 `spec`。
    ///
    /// 与 [`Resampler::audit`] 的有限网格测量不同，这里调用
    /// `cert::certify_for_spec`（通带向上、阻带向下量化到 `1/4096`，证书频带为请求
    /// 频带的超集）并对证书界做精确有理比较。适用于任意通过
    /// [`Resampler::with_half_len`] 或 [`Resampler::with_quality`] 构造的实例。
    /// 返回结果同时保留生成的证书（若有）和逐项检查，便于调用方诊断。
    ///
    /// # Errors
    ///
    /// 规格参数非法时返回对应 [`DesignError`]；规格约分后的速率与该实例不一致时
    /// 返回 [`DesignError::RatioMismatch`]。
    pub fn verify_spec(&self, spec: &DesignSpec) -> Result<SpecVerification, DesignError> {
        spec.validate()?;
        let (spec_up, spec_down) = reduced_ratio(spec.up, spec.down)?;
        if spec_up != self.up || spec_down != self.down {
            return Err(DesignError::RatioMismatch {
                spec_up,
                spec_down,
                resampler_up: self.up,
                resampler_down: self.down,
            });
        }
        let certificate = cert::certify_for_spec(
            self.up,
            self.down,
            self.half,
            &self.coeffs,
            spec.passband_cycles_per_sample,
            spec.stopband.map(|stop| stop.cycles_per_sample),
        );
        let check = certificate.map(|cert| cert.check_spec(spec));
        Ok(SpecVerification { certificate, check })
    }

    /// 对给定通带与可选阻带做数值频响审计（所有相位、有限网格最坏值）。
    ///
    /// 频带以输入采样率归一化（周期/输入样本）：通带为 `[0, passband]`，
    /// 若给出 `stopband` 则阻带为 `[stopband, 0.5]`；各自包含 `grid_points`
    /// 个等距频点（含两端）。通带评估相对目标 1 的幅度纹波与复误差，
    /// 阻带评估相对目标 0 的幅度增益。阻带对降采样（`up < down`）的混叠抑制
    /// 有意义；上采样没有输入域阻带，镜像幅度受通带复误差界控制。
    /// 返回的数值来自当前整数表与浮点三角计算，用于设计筛选和对比。
    /// 连续频带的数学证明由 [`Self::continuous_certificate`] 给出；若其为 `None`，
    /// 这些采样值不能推出全频带界。静态匹配证书见 [`Self::certificate`]。
    ///
    /// # Errors
    ///
    /// 通带越界返回 [`DesignError::InvalidPassband`]；阻带越界或顺序错误返回
    /// [`DesignError::InvalidStopband`]；`grid_points` 不在
    /// `2..=MAX_AUDIT_GRID` 返回 [`DesignError::InvalidGrid`]。
    pub fn audit(
        &self,
        passband_cycles_per_sample: f64,
        stopband_cycles_per_sample: Option<f64>,
        grid_points: usize,
    ) -> Result<ResponseAudit, DesignError> {
        validate_passband(passband_cycles_per_sample)?;
        if let Some(stopband) = stopband_cycles_per_sample {
            validate_stopband(passband_cycles_per_sample, stopband)?;
        }
        validate_grid(grid_points)?;
        let (passband_max_ripple, passband_max_complex_error) =
            self.band_metrics(0.0, passband_cycles_per_sample, 1.0, grid_points);
        let stopband_max_gain = stopband_cycles_per_sample
            .map(|stopband| self.band_metrics(stopband, 0.5, 0.0, grid_points).0);
        Ok(ResponseAudit {
            up: self.up,
            down: self.down,
            half_len: self.half,
            taps: self.taps,
            passband_cycles_per_sample,
            stopband_cycles_per_sample,
            grid_points,
            passband_max_ripple,
            passband_max_complex_error,
            stopband_max_gain,
            certificate: self.certificate(),
            continuous_certificate: self
                .continuous_certificate(passband_cycles_per_sample, stopband_cycles_per_sample)?,
        })
    }

    /// 因果前瞻的输入样本数（等于 `half_len`）。
    #[must_use]
    pub fn latency_input_samples(&self) -> usize {
        self.half
    }

    /// 已送入的输入样本总数（含 flush 补的零）。
    #[must_use]
    pub fn total_input_samples(&self) -> u64 {
        self.in_count
    }

    /// 已产出的输出样本总数。
    #[must_use]
    pub fn total_output_samples(&self) -> u64 {
        self.next_out
    }

    fn ready_after(&self, in_count: u64) -> Result<u64, ResampleError> {
        let usable = in_count.saturating_sub(self.half as u64);
        if usable == 0 {
            return Ok(0);
        }
        let numer = u128::from(usable) * u128::from(self.up);
        let denom = u128::from(self.down);
        let ready = numer.div_ceil(denom);
        u64::try_from(ready).map_err(|_| ResampleError::PositionOverflow)
    }

    /// 若再送入 `input_len` 个输入样本，本次 `process_into` 将能产出多少输出样本。
    ///
    /// # Errors
    ///
    /// 计数溢出时返回 [`ResampleError::PositionOverflow`]。
    pub fn output_capacity(&self, input_len: usize) -> Result<usize, ResampleError> {
        let add = u64::try_from(input_len).map_err(|_| ResampleError::PositionOverflow)?;
        let final_count = self
            .in_count
            .checked_add(add)
            .ok_or(ResampleError::PositionOverflow)?;
        let ready = self.ready_after(final_count)?;
        let pending = ready.saturating_sub(self.next_out);
        usize::try_from(pending).map_err(|_| ResampleError::PositionOverflow)
    }

    fn next_center(&self) -> Result<Option<(u64, usize)>, ResampleError> {
        let a = u128::from(self.next_out)
            .checked_mul(u128::from(self.down))
            .ok_or(ResampleError::PositionOverflow)?;
        let q128 = a / u128::from(self.up);
        let r = (a % u128::from(self.up)) as usize;
        // The next *future* centre can be beyond u64, even though this block
        // fits. Test readiness before narrowing. u64 * u32 + 128 fits in u128.
        if q128 + self.half as u128 >= u128::from(self.in_count) {
            return Ok(None);
        }
        let q = u64::try_from(q128).map_err(|_| ResampleError::PositionOverflow)?;
        Ok(Some((q, r)))
    }

    fn push_sample(&mut self, x: i32) {
        self.ring[self.ring_pos] = x;
        self.ring_pos += 1;
        if self.ring_pos == self.taps {
            self.ring_pos = 0;
        }
        self.in_count = self.in_count.saturating_add(1);
    }

    fn sample_at(&self, global: u64) -> i32 {
        if global >= self.in_count {
            return 0;
        }
        let age = self.in_count - 1 - global;
        let age = age as usize;
        if age >= self.taps {
            return 0;
        }
        let idx = (self.ring_pos + self.taps - 1 - age) % self.taps;
        self.ring[idx]
    }

    fn compute_at(&self, q: u64, r: usize) -> i32 {
        let base = r * self.taps;
        // For a ready output, q + half < in_count. Index backwards from this
        // endpoint: the equivalent (q + j) - half can overflow before subtraction.
        let end = q + self.half as u64;
        let mut acc = 0i128;
        for j in 0..self.taps {
            let back = (self.taps - 1 - j) as u64;
            let sample = if end < back {
                0
            } else {
                self.sample_at(end - back)
            };
            acc += i128::from(sample) * i128::from(self.coeffs[base + j]);
        }
        let v = (acc + (1i128 << 29)) >> 30;
        let one = i128::from(ONE);
        if v > one {
            ONE
        } else if v < -one {
            -ONE
        } else {
            v as i32
        }
    }

    fn drain_ready(&mut self, out: &mut [i32], written: &mut usize) -> Result<(), ResampleError> {
        while let Some((q, r)) = self.next_center()? {
            let value = self.compute_at(q, r);
            out[*written] = value;
            *written += 1;
            self.next_out = self
                .next_out
                .checked_add(1)
                .ok_or(ResampleError::PositionOverflow)?;
        }
        Ok(())
    }

    /// 清空流状态与历史，保留已设计好的系数表（可复用，无分配）。
    pub fn reset(&mut self) {
        self.ring.fill(0);
        self.ring_pos = 0;
        self.in_count = 0;
        self.next_out = 0;
        self.flushed = false;
    }

    /// 流式处理一个输入块，把可确定的输出写入 `out[..返回的样本数]`。
    ///
    /// 输入样本必须在 `[-ONE, ONE]`；`out.len()` 至少为
    /// [`Self::output_capacity`]`(input.len())`。所有错误在修改状态前返回。
    /// 尾部 `half_len` 个输入抽头的输出需要后续输入或 [`Self::flush_into`]。
    ///
    /// # Errors
    ///
    /// 输入越界、输出缓冲不足、已 flush 后继续送输入或计数溢出。
    pub fn process_into(&mut self, input: &[i32], out: &mut [i32]) -> Result<usize, ResampleError> {
        if self.flushed && !input.is_empty() {
            return Err(ResampleError::AlreadyFlushed);
        }
        for (i, &x) in input.iter().enumerate() {
            if !(-ONE..=ONE).contains(&x) {
                return Err(ResampleError::InputOutOfRange { index: i });
            }
        }
        let needed = self.output_capacity(input.len())?;
        if out.len() < needed {
            return Err(ResampleError::OutputTooSmall {
                needed,
                got: out.len(),
            });
        }
        let mut written = 0usize;
        for &x in input {
            self.push_sample(x);
            self.drain_ready(out, &mut written)?;
        }
        Ok(written)
    }

    /// 结束流：补 `half_len` 个零输入抽头，把剩余输出排空到 `out`。
    ///
    /// 输出总数为 `ceil(L * up / down)`（其中 `L` 是 flush 前的输入样本数）。
    /// 重复调用返回 `Ok(0)`；之后 `process_into` 非空输入返回
    /// [`ResampleError::AlreadyFlushed`]。错误在修改状态前返回。
    ///
    /// # Errors
    ///
    /// 输出缓冲不足或计数溢出。
    pub fn flush_into(&mut self, out: &mut [i32]) -> Result<usize, ResampleError> {
        if self.flushed {
            return Ok(0);
        }
        let after = self
            .in_count
            .checked_add(self.half as u64)
            .ok_or(ResampleError::PositionOverflow)?;
        let ready = self.ready_after(after)?;
        let pending = ready.saturating_sub(self.next_out);
        let needed = usize::try_from(pending).map_err(|_| ResampleError::PositionOverflow)?;
        if out.len() < needed {
            return Err(ResampleError::OutputTooSmall {
                needed,
                got: out.len(),
            });
        }
        let mut written = 0usize;
        for _ in 0..self.half {
            self.push_sample(0);
            self.drain_ready(out, &mut written)?;
        }
        self.flushed = true;
        Ok(written)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn sine(cycles_per_sample: f64, len: usize) -> Vec<i32> {
        (0..len)
            .map(|n| {
                let s = sin_pi(2.0 * cycles_per_sample * n as f64);
                (s * f64::from(ONE))
                    .round()
                    .clamp(f64::from(-ONE), f64::from(ONE)) as i32
            })
            .collect()
    }

    #[test]
    fn ratio_validation_and_reduction() {
        assert_eq!(Resampler::new(0, 1).unwrap_err(), ResampleError::ZeroRatio);
        assert_eq!(Resampler::new(1, 0).unwrap_err(), ResampleError::ZeroRatio);
        assert_eq!(
            Resampler::with_half_len(1, 1, 0).unwrap_err(),
            ResampleError::InvalidHalfLen(0)
        );
        assert_eq!(
            Resampler::with_half_len(1, 1, MAX_HALF_LEN + 1).unwrap_err(),
            ResampleError::InvalidHalfLen(MAX_HALF_LEN + 1)
        );
        assert!(matches!(
            Resampler::new(MAX_PHASES + 1, 1).unwrap_err(),
            ResampleError::RatioTooLarge { .. }
        ));
        let r = Resampler::new(48000, 44100).unwrap();
        assert_eq!((r.up(), r.down()), (160, 147));
        assert_eq!(r.taps(), 33);
        assert_eq!(r.latency_input_samples(), 16);
    }

    #[test]
    fn dc_gain_is_unity_in_steady_state() {
        let mut r = Resampler::new(3, 2).unwrap();
        let input = vec![ONE; 200];
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap + 8];
        let n = r.process_into(&input, &mut out).unwrap();
        assert_eq!(n, cap);
        // 前 2*half 个输出处于启动瞬态；之后每相位的 DC 增益都必须恰好为 ONE。
        let warm = r.taps() * 2;
        assert!(n > warm);
        for &x in &out[warm..n] {
            assert_eq!(x, ONE);
        }
    }

    #[test]
    fn flush_drains_exact_output_count() {
        for (up, down, len) in [(1, 1, 17), (2, 3, 19), (3, 2, 23), (1, 4, 11), (5, 2, 7)] {
            let mut r = Resampler::new(up, down).unwrap();
            let input = vec![ONE / 4; len];
            let cap = r.output_capacity(len).unwrap();
            let mut out = vec![0; cap + 4];
            let n1 = r.process_into(&input, &mut out).unwrap();
            let mut tail = vec![0; 64];
            let n2 = r.flush_into(&mut tail).unwrap();
            let expected = (len as u128 * up as u128).div_ceil(down as u128) as usize;
            assert_eq!(n1 + n2, expected, "ratio {up}/{down} len {len}");
            assert_eq!(r.flush_into(&mut tail).unwrap(), 0);
            assert_eq!(
                r.process_into(&[0], &mut out).unwrap_err(),
                ResampleError::AlreadyFlushed
            );
        }
    }

    #[test]
    fn chunking_is_invariant_for_varied_blocks() {
        let input = sine(0.07, 137);
        for (up, down) in [(3, 2), (2, 3), (1, 2), (2, 1), (5, 3)] {
            let mut whole = Resampler::new(up, down).unwrap();
            let mut whole_out = vec![0; whole.output_capacity(input.len()).unwrap() + 8];
            let n_whole = whole.process_into(&input, &mut whole_out).unwrap();
            let mut flush_buf = vec![0; 256];
            let n_flush = whole.flush_into(&mut flush_buf).unwrap();
            whole_out.truncate(n_whole);
            whole_out.extend_from_slice(&flush_buf[..n_flush]);

            let mut chunked = Resampler::new(up, down).unwrap();
            let mut got = Vec::new();
            let mut pos = 0usize;
            let sizes = [1usize, 7, 2, 13, 5];
            let mut si = 0usize;
            while pos < input.len() {
                let len = sizes[si % sizes.len()].min(input.len() - pos);
                si += 1;
                let mut buf = vec![0; chunked.output_capacity(len).unwrap() + 1];
                let n = chunked
                    .process_into(&input[pos..pos + len], &mut buf)
                    .unwrap();
                got.extend_from_slice(&buf[..n]);
                pos += len;
            }
            let mut tail = vec![0; 128];
            let n = chunked.flush_into(&mut tail).unwrap();
            got.extend_from_slice(&tail[..n]);
            assert_eq!(got, whole_out, "ratio {up}/{down}");
        }
    }

    #[test]
    fn default_plan_and_work_samples_match_constructor() {
        assert_eq!(Resampler::plan_default(0, 1), Err(ResampleError::ZeroRatio));
        let (up, down, half) = Resampler::plan_default(4096, 2).unwrap();
        assert_eq!((up, down, half), (2048, 1, 16));
        let work = Resampler::default_work_samples(4096, 2).unwrap();
        assert_eq!(work, 2048 * 33 + 33);
        let (up, down, half) = Resampler::plan_default(2047, 1_000_000).unwrap();
        assert_eq!((up, down, half), (2047, 1_000_000, 128));
        assert_eq!(
            Resampler::default_work_samples(2047, 1_000_000).unwrap(),
            2047 * 257 + 257
        );
        let rs = Resampler::new(2047, 1_000_000).unwrap();
        assert_eq!(rs.up(), up);
        assert_eq!(rs.down(), down);
        assert_eq!(rs.half_len(), half);
    }

    #[test]
    fn errors_do_not_mutate_state() {
        let mut r = Resampler::with_half_len(1, 1, 2).unwrap();
        let bad = [0, ONE + 1, 0];
        let mut out = vec![0; 64];
        assert_eq!(
            r.process_into(&bad, &mut out).unwrap_err(),
            ResampleError::InputOutOfRange { index: 1 }
        );
        assert_eq!(r.total_input_samples(), 0);
        let good = [0, 1, 2, 3, 4, 5, 6, 7];
        let cap = r.output_capacity(good.len()).unwrap();
        let mut tiny = vec![0; cap.saturating_sub(1)];
        assert_eq!(
            r.process_into(&good, &mut tiny).unwrap_err(),
            ResampleError::OutputTooSmall {
                needed: cap,
                got: tiny.len()
            }
        );
        assert_eq!(r.total_input_samples(), 0);
        let n = r.process_into(&good, &mut out).unwrap();
        assert_eq!(n, cap);
        assert_eq!(r.total_input_samples(), good.len() as u64);
    }

    #[test]
    fn downsampling_suppresses_nyquist_tone() {
        // Input alternates +ONE/-ONE (0.5 cycles/input). Downsample by 2:
        // this tone sits at the output Nyquist; Blackman-windowed FIR should strongly attenuate it.
        let mut r = Resampler::new(1, 2).unwrap();
        let input: Vec<i32> = (0..600)
            .map(|n| if n % 2 == 0 { ONE / 2 } else { -ONE / 2 })
            .collect();
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap];
        let n = r.process_into(&input, &mut out).unwrap();
        assert!(n > 100);
        let peak = out[60..n].iter().map(|x| x.abs()).max().unwrap();
        assert!(peak < ONE / 100, "peak {peak} not attenuated enough");
    }

    #[test]
    fn upsampling_passes_low_frequency_sine() {
        // 0.05 cycles/input upsampled 2x should stay near the input sine amplitude.
        let input = sine(0.05, 400);
        let mut r = Resampler::new(2, 1).unwrap();
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap];
        let n = r.process_into(&input, &mut out).unwrap();
        let start = 80;
        let peak = out[start..n].iter().map(|x| x.abs()).max().unwrap();
        let rms_ratio = {
            let num: f64 = out[start..n]
                .iter()
                .map(|&x| f64::from(x) * f64::from(x))
                .sum();
            let den: f64 = (n - start) as f64 * (f64::from(ONE).powi(2) / 2.0);
            (num / den).sqrt()
        };
        assert!(peak > ONE / 4, "peak too low: {peak}");
        assert!((0.85..1.15).contains(&rms_ratio), "rms ratio {rms_ratio}");
    }

    #[test]
    fn phase_tables_are_normalized_and_symmetric_at_zero_phase() {
        for (up, down, half) in [(1u32, 1u32, 4usize), (3, 2, 8), (2, 3, 9), (5, 7, 6)] {
            let r = Resampler::with_half_len(up, down, half).unwrap();
            for phase in 0..up as usize {
                let base = phase * r.taps();
                let sum: i64 = r.coeffs[base..base + r.taps()]
                    .iter()
                    .map(|&c| i64::from(c))
                    .sum();
                assert_eq!(sum, i64::from(ONE), "phase {phase} of {up}/{down}");
            }
            // frac = 0 时 sinc 与 Blackman 窗都是偶函数，中心抽头调整后仍保持对称。
            let base = 0;
            for j in 0..r.taps() {
                assert_eq!(
                    r.coeffs[base + j],
                    r.coeffs[base + r.taps() - 1 - j],
                    "tap {j} of {up}/{down}"
                );
            }
        }
    }

    #[test]
    fn flush_capacity_error_does_not_mutate_state() {
        let mut r = Resampler::new(1, 1).unwrap();
        let input = vec![ONE / 3; 40];
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap];
        let n = r.process_into(&input, &mut out).unwrap();
        assert_eq!(n, cap);
        let before_in = r.total_input_samples();
        let before_out = r.total_output_samples();
        let mut tiny = [0i32; 1];
        // flush 需要补 half 个零，至少要产出 1 个输出；用 1 格缓冲肯定不够。
        let needed_flush = {
            let mut probe = r.clone();
            let mut tmp = vec![0; 128];
            probe.flush_into(&mut tmp).unwrap()
        };
        assert!(needed_flush > 1);
        assert_eq!(
            r.flush_into(&mut tiny).unwrap_err(),
            ResampleError::OutputTooSmall {
                needed: needed_flush,
                got: 1
            }
        );
        assert_eq!(r.total_input_samples(), before_in);
        assert_eq!(r.total_output_samples(), before_out);
        let mut tail = vec![0; needed_flush];
        assert_eq!(r.flush_into(&mut tail).unwrap(), needed_flush);
        assert_eq!(r.total_input_samples(), before_in + r.half as u64);
    }

    #[test]
    fn reset_clears_stream_but_reuses_coefficients() {
        let mut r = Resampler::new(3, 2).unwrap();
        let input = sine(0.11, 50);
        let cap = r.output_capacity(input.len()).unwrap();
        let mut a = vec![0; cap + 32];
        let n = r.process_into(&input, &mut a).unwrap();
        let mut tail = vec![0; 32];
        let m = r.flush_into(&mut tail).unwrap();
        a.truncate(n);
        a.extend_from_slice(&tail[..m]);

        r.reset();
        assert_eq!(r.total_input_samples(), 0);
        assert_eq!(r.total_output_samples(), 0);
        let cap = r.output_capacity(input.len()).unwrap();
        let mut b = vec![0; cap + 32];
        let n = r.process_into(&input, &mut b).unwrap();
        let mut tail = vec![0; 32];
        let m = r.flush_into(&mut tail).unwrap();
        b.truncate(n);
        b.extend_from_slice(&tail[..m]);
        assert_eq!(a, b);
    }

    #[test]
    fn short_input_buffers_until_lookahead_is_available() {
        let mut r = Resampler::with_half_len(1, 1, 4).unwrap();
        let mut out = [0i32; 8];
        let n = r.process_into(&[ONE, ONE, ONE, ONE], &mut out).unwrap();
        assert_eq!(n, 0);
        assert_eq!(r.output_capacity(1).unwrap(), 1);
        let n = r.process_into(&[ONE], &mut out).unwrap();
        assert_eq!(n, 1);
        assert_eq!(out[0], ONE);
    }

    #[test]
    fn max_half_and_max_phases_tables_stay_normalized() {
        for (up, down, half) in [
            (1u32, 1u32, MAX_HALF_LEN),
            (3, 2, MAX_HALF_LEN),
            (MAX_PHASES, 1, MAX_HALF_LEN),
        ] {
            let r = Resampler::with_half_len(up, down, half).unwrap();
            assert_eq!(r.taps(), 2 * MAX_HALF_LEN + 1);
            assert_eq!(r.coeffs.len(), up as usize * r.taps());
            for phase in 0..up as usize {
                let base = phase * r.taps();
                let sum: i64 = r.coeffs[base..base + r.taps()]
                    .iter()
                    .map(|&c| i64::from(c))
                    .sum();
                assert_eq!(sum, i64::from(ONE), "phase {phase} of {up}/{down}");
            }
        }
    }

    #[test]
    fn extreme_coefficients_saturate_without_i128_overflow() {
        let mut r = Resampler::with_half_len(1, 1, MAX_HALF_LEN).unwrap();
        let q = 1000u64 - 1 - r.half as u64;
        r.in_count = 1000;
        r.ring_pos = 0;
        r.ring.fill(ONE);
        r.coeffs.fill(i32::MAX);
        for phase in 0..r.up as usize {
            assert_eq!(r.compute_at(q, phase), ONE);
        }
        r.coeffs.fill(i32::MIN);
        for phase in 0..r.up as usize {
            assert_eq!(r.compute_at(q, phase), -ONE);
        }
        // Mixed extremes: any accumulation must still be clipped into range.
        for j in 0..r.coeffs.len() {
            r.coeffs[j] = if j % 2 == 0 { i32::MAX } else { i32::MIN };
        }
        for phase in 0..r.up as usize {
            let out = r.compute_at(q, phase);
            assert!((-ONE..=ONE).contains(&out));
        }
    }

    #[test]
    fn max_half_dc_gain_is_unity() {
        for (up, down) in [(1u32, 1u32), (3, 2), (2, 3)] {
            let mut r = Resampler::with_half_len(up, down, MAX_HALF_LEN).unwrap();
            let input = vec![ONE; 1000];
            let cap = r.output_capacity(input.len()).unwrap();
            let mut out = vec![0; cap];
            let n = r.process_into(&input, &mut out).unwrap();
            assert_eq!(n, cap);
            let warm = 2 * r.taps();
            assert!(n > warm, "ratio {up}/{down} produced only {n}");
            for &x in &out[warm..n] {
                assert_eq!(x, ONE, "ratio {up}/{down}");
            }
        }
    }

    // Reachable state after a constant prefix, without processing 2^64 samples.
    fn near_limit(down: u32, half: usize, q: u64) -> Resampler {
        let mut r = Resampler::with_half_len(1, down, half).unwrap();
        r.in_count = q + half as u64;
        r.next_out = q / u64::from(down);
        assert_eq!(r.next_out, r.ready_after(r.in_count).unwrap());
        r.ring_pos = (r.in_count % r.taps as u64) as usize;
        r.ring.fill(ONE / 2);
        r
    }

    #[test]
    fn last_ready_taps_do_not_wrap() {
        let mut r = near_limit(2, 4, u64::MAX - 5);
        let mut out = [0];
        assert_eq!(r.output_capacity(1), Ok(1));
        assert_eq!(r.process_into(&[ONE / 2], &mut out), Ok(1));
        assert_eq!(out, [ONE / 2]);
        assert_eq!(r.in_count, u64::MAX);
        let before = r.next_out;
        assert_eq!(
            r.process_into(&[0], &mut out),
            Err(ResampleError::PositionOverflow)
        );
        assert_eq!(r.next_out, before);
        assert_eq!(r.in_count, u64::MAX);
    }

    #[test]
    fn future_center_does_not_invalidate_a_completed_block() {
        let mut r = near_limit(4, 1, u64::MAX - 3);
        let mut out = [0];
        assert_eq!(r.process_into(&[ONE / 2], &mut out), Ok(1));
        assert_eq!(out, [ONE / 2]);
        assert_eq!(r.next_center(), Ok(None));
        assert_eq!(r.flush_into(&mut []), Ok(0));
        assert_eq!(r.in_count, u64::MAX);
    }

    #[test]
    fn impulse_response_is_finite_and_bounded() {
        let mut r = Resampler::with_half_len(3, 2, 8).unwrap();
        let mut input = vec![0; 33];
        input[10] = ONE;
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap + 32];
        let n = r.process_into(&input, &mut out).unwrap();
        let mut tail = vec![0; 32];
        let m = r.flush_into(&mut tail).unwrap();
        assert!(n + m > 0);
        assert!(out[..n].iter().all(|&x| (-ONE..=ONE).contains(&x)));
        assert!(tail[..m].iter().all(|&x| (-ONE..=ONE).contains(&x)));
        assert!(out[..n].iter().any(|&x| x != 0));
    }

    fn stream_all(mut r: Resampler, input: &[i32]) -> Vec<i32> {
        let cap = r.output_capacity(input.len()).unwrap();
        let mut out = vec![0; cap];
        let n = r.process_into(input, &mut out).unwrap();
        out.truncate(n);
        let total =
            ((input.len() as u128 * u128::from(r.up())).div_ceil(u128::from(r.down()))) as usize;
        let remaining = total - out.len();
        let mut tail = vec![0; remaining];
        let m = r.flush_into(&mut tail).unwrap();
        assert_eq!(m, remaining);
        out.extend_from_slice(&tail[..m]);
        assert_eq!(out.len(), total);
        out
    }

    #[test]
    fn quality_presets_scale_taps_and_keep_output_shape() {
        let cases = [
            (147u32, 160u32, [16usize, 32, 64, 128]),
            (160, 147, [8, 16, 32, 64]),
            (1, 2, [16, 32, 64, 128]),
            (1, 24, [64, 128, 128, 128]),
        ];
        let qualities = [
            ResampleQuality::Draft,
            ResampleQuality::Standard,
            ResampleQuality::High,
            ResampleQuality::Ultra,
        ];
        for (up, down, expected) in cases {
            let input = vec![ONE / 2; 64];
            for (quality, want_half) in qualities.iter().zip(expected) {
                let (u, d, half) = Resampler::plan_quality(up, down, *quality).unwrap();
                assert_eq!((u, d), (up, down));
                assert_eq!(half, want_half, "ratio {up}/{down} {quality:?}");
                let r = Resampler::with_quality(up, down, *quality).unwrap();
                assert_eq!(r.half_len(), half);
                assert_eq!(r.taps(), 2 * half + 1);
                let work = Resampler::quality_work_samples(up, down, *quality).unwrap();
                assert_eq!(work, (u as usize) * r.taps() + r.taps());
                let out = stream_all(r, &input);
                let total = ((64u128 * u128::from(u)).div_ceil(u128::from(d))) as usize;
                assert_eq!(out.len(), total);
                assert!(out.iter().all(|&x| (-ONE..=ONE).contains(&x)));
            }
        }
    }

    #[test]
    fn quality_standard_matches_default_constructor_exactly() {
        let input = sine(0.03, 257);
        for (up, down) in [(160u32, 147u32), (147, 160), (1, 2), (3, 7)] {
            let default = stream_all(Resampler::new(up, down).unwrap(), &input);
            let standard = stream_all(
                Resampler::with_quality(up, down, ResampleQuality::Standard).unwrap(),
                &input,
            );
            assert_eq!(default, standard, "ratio {up}/{down}");
            assert_eq!(
                Resampler::plan_quality(up, down, ResampleQuality::Standard),
                Resampler::plan_default(up, down)
            );
            assert_eq!(
                Resampler::quality_work_samples(up, down, ResampleQuality::Standard),
                Resampler::default_work_samples(up, down)
            );
        }
    }

    #[test]
    fn quality_names_roundtrip_and_invalid_plans_match_default() {
        for q in [
            ResampleQuality::Draft,
            ResampleQuality::Standard,
            ResampleQuality::High,
            ResampleQuality::Ultra,
        ] {
            assert_eq!(ResampleQuality::parse(q.as_str()), Some(q));
        }
        assert_eq!(ResampleQuality::parse("High"), None);
        assert_eq!(ResampleQuality::parse("max"), None);
        for (up, down) in [(0, 1), (1, 0), (u32::MAX, 1)] {
            assert_eq!(
                Resampler::plan_quality(up, down, ResampleQuality::High),
                Resampler::plan_default(up, down)
            );
            assert!(Resampler::with_quality(up, down, ResampleQuality::High).is_err());
        }
        assert_eq!(
            Resampler::with_half_len(1, 1, 0).unwrap_err(),
            ResampleError::InvalidHalfLen(0)
        );
    }

    fn coeff_fingerprint(r: &Resampler) -> u64 {
        let mut hash = 0xcbf2_9ce4_8422_2325u64;
        for &coeff in &r.coeffs {
            for byte in coeff.to_le_bytes() {
                hash ^= u64::from(byte);
                hash = hash.wrapping_mul(0x0000_0100_0000_01b3);
            }
        }
        hash
    }

    #[test]
    fn certificates_match_default_designs_and_scale_bands() {
        let cases = [
            (
                44_100u32,
                48_000u32,
                32usize,
                "147/160 downsampling (48 kHz -> 44.1 kHz)",
            ),
            (
                48_000,
                44_100,
                16,
                "160/147 upsampling (44.1 kHz -> 48 kHz)",
            ),
            (
                24_000,
                48_000,
                32,
                "1/2 halfband downsampling (48 kHz -> 24 kHz)",
            ),
        ];
        for (up, down, half, name) in cases {
            let resampler = Resampler::new(up, down).unwrap();
            assert_eq!(resampler.half_len(), half);
            let cert = resampler
                .certificate()
                .expect("default design is certified");
            assert_eq!(cert.name, name);
            assert_eq!(
                (cert.up, cert.down, cert.half_len),
                (resampler.up(), resampler.down(), half)
            );
            let standard = Resampler::with_quality(up, down, ResampleQuality::Standard).unwrap();
            assert_eq!(standard.certificate(), Some(cert));
            let high = Resampler::with_quality(up, down, ResampleQuality::High).unwrap();
            if high.half_len() != half {
                assert_eq!(high.certificate(), None);
            }
            assert_eq!(design_certificate(up, down, half), Some(cert));
            assert_eq!(design_certificate(up, down, half + 1), None);
        }
        let down = design_certificate(44_100, 48_000, 32).unwrap();
        assert_eq!(
            down.passband_high_cycles_per_sample,
            Rational {
                numerator: 3,
                denominator: 8
            }
        );
        assert_eq!(
            down.passband_ripple_bound,
            Rational {
                numerator: 1,
                denominator: 3900
            }
        );
        assert_eq!(
            down.passband_complex_error_bound,
            Rational {
                numerator: 1,
                denominator: 80
            }
        );
        assert_eq!(
            down.passband_derivative_bound,
            Some(Rational {
                numerator: 1,
                denominator: 225
            })
        );
        let stop = down.guarded_stopband.unwrap();
        assert_eq!(
            stop.low_cycles_per_sample,
            Rational {
                numerator: 63,
                denominator: 128
            }
        );
        assert_eq!(
            stop.high_cycles_per_sample,
            Rational {
                numerator: 1,
                denominator: 2
            }
        );
        assert_eq!(
            stop.amplitude_bound,
            Rational {
                numerator: 1,
                denominator: 100
            }
        );
        assert!((down.passband_high_hz(48_000) - 18_000.0).abs() < 1e-9);
        assert!((down.stopband_low_hz(48_000).unwrap() - 23_625.0).abs() < 1e-9);
        assert!((down.stopband_high_hz(48_000).unwrap() - 24_000.0).abs() < 1e-9);

        let up = design_certificate(48_000, 44_100, 16).unwrap();
        assert!((up.passband_high_hz(44_100) - 18_375.0).abs() < 1e-9);
        assert_eq!(up.guarded_stopband, None);
        assert_eq!(up.stopband_low_hz(44_100), None);
        assert_eq!(up.stopband_high_hz(44_100), None);

        let halfband = design_certificate(24_000, 48_000, 32).unwrap();
        assert!((halfband.passband_high_hz(48_000) - 9_000.0).abs() < 1e-9);
        assert!((halfband.stopband_low_hz(48_000).unwrap() - 15_000.0).abs() < 1e-9);
        assert_eq!(halfband.passband_derivative_bound, None);
        assert_eq!(
            halfband.passband_ripple_bound,
            Rational {
                numerator: 1,
                denominator: 3000
            }
        );
        assert_eq!(
            Rational {
                numerator: 1,
                denominator: 3900
            }
            .to_string(),
            "1/3900"
        );
        assert_eq!(design_certificate(0, 48_000, 32), None);
        assert_eq!(design_certificate(44_100, 48_000, 16), None);
    }

    #[test]
    fn audit_matches_certified_continuous_bounds() {
        let r = Resampler::new(1, 2).unwrap();
        let audit = r.audit(0.18, Some(0.35), 65).unwrap();
        assert_eq!((audit.up, audit.down, audit.half_len), (1, 2, 32));
        assert!(audit.certificate.is_some());
        let bound = 1.0 / 3000.0;
        assert!(
            audit.passband_max_ripple <= bound + 1e-9,
            "ripple {}",
            audit.passband_max_ripple
        );
        assert!(
            audit.passband_max_complex_error <= bound + 1e-9,
            "complex {}",
            audit.passband_max_complex_error
        );
        let stopband_gain = audit.stopband_max_gain.unwrap();
        assert!(stopband_gain <= bound + 1e-9, "stop gain {stopband_gain}");
        assert!(audit.stopband_rejection_db().unwrap() >= 60.0);

        let down = Resampler::with_half_len(44_100, 48_000, 32).unwrap();
        let audit = down.audit(3.0 / 8.0, Some(63.0 / 128.0), 65).unwrap();
        assert_eq!((audit.up, audit.down, audit.half_len), (147, 160, 32));
        assert!(audit.certificate.is_some());
        assert!(audit.passband_max_ripple <= 1.0 / 3900.0 + 1e-9);
        assert!(audit.passband_max_complex_error <= 1.0 / 80.0 + 1e-9);
        assert!(audit.stopband_max_gain.unwrap() <= 1.0 / 100.0 + 1e-9);

        let up = Resampler::new(48_000, 44_100).unwrap();
        let audit = up.audit(5.0 / 12.0, None, 65).unwrap();
        assert_eq!((audit.up, audit.down, audit.half_len), (160, 147, 16));
        assert!(audit.certificate.is_some());
        assert!(audit.passband_max_ripple <= 1.0 / 1100.0 + 1e-9);
        assert!(audit.passband_max_complex_error <= 1.0 / 24.0 + 1e-9);
        assert_eq!(audit.stopband_max_gain, None);
        assert_eq!(audit.stopband_rejection_db(), None);
    }

    #[test]
    fn audit_without_certificate_remains_available() {
        let r = Resampler::with_quality(3, 2, ResampleQuality::High).unwrap();
        let audit = r.audit(0.3, None, 33).unwrap();
        assert_eq!((audit.up, audit.down), (3, 2));
        assert_eq!(audit.half_len, 32);
        assert_eq!(audit.certificate, None);
        assert!(audit.passband_max_ripple.is_finite());
        assert!(audit.passband_max_complex_error.is_finite());
        assert_eq!(audit.stopband_max_gain, None);
    }

    #[test]
    fn design_spec_chooses_smallest_quality_meeting_limits() {
        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 1.0 / 3000.0,
            max_passband_complex_error: Some(1.0 / 3000.0),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 1.0 / 3000.0,
            }),
            grid_points: 65,
        };
        let choice = spec.design().unwrap();
        assert_eq!(choice.quality, ResampleQuality::Standard);
        assert_eq!(choice.audit.half_len, 32);
        assert!(choice.audit.certificate.is_some());
        assert_eq!(
            choice.work_samples,
            Resampler::quality_work_samples(1, 2, ResampleQuality::Standard).unwrap()
        );

        let loose = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.05,
            max_passband_ripple: 0.05,
            max_passband_complex_error: None,
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.45,
                max_gain: 0.05,
            }),
            grid_points: 33,
        };
        assert_eq!(loose.design().unwrap().quality, ResampleQuality::Draft);

        let impossible = DesignSpec {
            max_passband_ripple: 1e-12,
            max_passband_complex_error: Some(1e-12),
            ..spec
        };
        assert_eq!(impossible.design(), Err(DesignError::NoDesign));

        let upsample = DesignSpec {
            up: 48_000,
            down: 44_100,
            passband_cycles_per_sample: 5.0 / 12.0,
            max_passband_ripple: 1.0 / 1100.0,
            max_passband_complex_error: Some(1.0 / 24.0),
            stopband: None,
            grid_points: 65,
        };
        let choice = upsample.design().unwrap();
        assert_eq!(choice.quality, ResampleQuality::Standard);
        assert_eq!(choice.audit.half_len, 16);
        assert!(choice.audit.certificate.is_some());
        assert_eq!(choice.audit.stopband_max_gain, None);
    }

    #[test]
    fn design_attaches_covering_certificate_only_when_it_satisfies_spec() {
        let loose = DesignSpec {
            up: 3,
            down: 2,
            passband_cycles_per_sample: 0.05,
            max_passband_ripple: 0.2,
            max_passband_complex_error: Some(0.2),
            stopband: None,
            grid_points: 33,
        };
        let choice = loose.design().unwrap();
        let certificate = choice.continuous_certificate.unwrap();
        assert!(certificate.covers_spec(&loose));
        assert_eq!(choice.audit.continuous_certificate, Some(certificate));

        let tight = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.00034,
            max_passband_complex_error: Some(0.00034),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.00034,
            }),
            grid_points: 65,
        };
        let choice = tight.design().unwrap();
        assert_eq!(choice.quality, ResampleQuality::Standard);
        let certificate = choice.continuous_certificate.unwrap();
        assert!(certificate.covers_spec(&tight));
        assert_eq!(
            certificate.passband_complex_error_bound,
            certificate.passband_ripple_bound
        );
        assert!(certificate.passband_ripple_bound.le_f64(0.00034));
        assert!(certificate.passband_derivative_bound.value() < 0.01);
    }

    #[test]
    fn design_verified_requires_full_band_coverage_and_bounds() {
        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.001,
            max_passband_complex_error: Some(0.02),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.001,
            }),
            grid_points: 65,
        };
        let choice = spec.design_verified().unwrap();
        assert_eq!(choice.quality, ResampleQuality::Standard);
        let certificate = choice.continuous_certificate.unwrap();
        assert_eq!(choice.audit.continuous_certificate, Some(certificate));
        assert!(certificate.covers_spec(&spec));
        assert!(certificate.passband_high_cycles_per_sample.value() >= 0.18);
        assert!(certificate
            .stopband
            .is_some_and(|band| band.low_cycles_per_sample.value() <= 0.35));

        // 频带刚好超过证书上界时不能声称覆盖请求。
        let past_band = DesignSpec {
            passband_cycles_per_sample: certificate.passband_high_cycles_per_sample.value() + 1e-6,
            ..spec
        };
        assert!(!certificate.covers_spec(&past_band));
        let check = certificate.check_spec(&spec);
        assert!(check.all_ok());
        assert_eq!(check.failure_count(), 0);

        let diagnosis = spec.diagnose_verified().unwrap();
        assert!(diagnosis.accepted);
        let standard = diagnosis
            .attempts
            .iter()
            .find(|attempt| attempt.quality == ResampleQuality::Standard)
            .unwrap();
        assert_eq!(standard.half_len, 32);
        assert!(standard.accepted());
        assert_eq!(standard.certificate, Some(certificate));
        assert_eq!(standard.check, Some(check));

        // 容差过紧或频率贴近 Nyquist 时没有覆盖完整请求的证书。
        let tight = DesignSpec {
            max_passband_ripple: 1e-9,
            max_passband_complex_error: Some(1e-9),
            ..spec
        };
        assert_eq!(tight.design_verified(), Err(DesignError::NoCertifiedDesign));
        let tight_diagnosis = tight.diagnose_verified().unwrap();
        assert!(!tight_diagnosis.accepted);
        let tight_standard = tight_diagnosis
            .attempts
            .iter()
            .find(|attempt| attempt.quality == ResampleQuality::Standard)
            .unwrap();
        assert!(!tight_standard.accepted());
        let tight_check = tight_standard.check.unwrap();
        assert!(tight_check.passband_covered);
        assert!(!tight_check.ripple_ok);
        assert!(!tight_check.complex_ok);
        assert!(tight_check.stopband_amplitude_ok);
        assert!(tight_check.failure_count() >= 2);
        let edge = DesignSpec {
            passband_cycles_per_sample: 0.4999,
            max_passband_ripple: 100.0,
            max_passband_complex_error: Some(100.0),
            stopband: None,
            grid_points: 8,
            ..spec
        };
        assert_eq!(edge.design_verified(), Err(DesignError::NoCertifiedDesign));

        // 非法参数沿用与 design() 相同的校验优先级。
        assert_eq!(
            DesignSpec {
                grid_points: 1,
                ..spec
            }
            .design_verified(),
            Err(DesignError::InvalidGrid)
        );
    }

    #[test]
    fn verify_spec_checks_custom_resampler_and_rejects_mismatch() {
        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.001,
            max_passband_complex_error: Some(0.02),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.001,
            }),
            grid_points: 65,
        };
        let resampler = Resampler::with_half_len(1, 2, 32).unwrap();
        let verification = resampler.verify_spec(&spec).unwrap();
        assert!(verification.accepted());
        let certificate = verification.certificate.unwrap();
        assert!(certificate.covers_spec(&spec));
        assert_eq!(verification.check, Some(certificate.check_spec(&spec)));
        assert!(resampler.work_samples() > 0);

        // 更短的系数表不能证明同一规格，且诊断保留逐项失败原因。
        let draft = Resampler::with_half_len(1, 2, 16).unwrap();
        let draft_verification = draft.verify_spec(&spec).unwrap();
        assert!(!draft_verification.accepted());
        assert!(draft.work_samples() < resampler.work_samples());
        if let Some(draft_check) = draft_verification.check {
            assert!(!draft_check.all_ok());
        } else {
            assert!(draft_verification.certificate.is_none());
        }

        // 极紧容差下证书仍然存在，但逐项检查失败。
        let tight = DesignSpec {
            max_passband_ripple: 1e-9,
            max_passband_complex_error: Some(1e-9),
            ..spec
        };
        let tight_verification = resampler.verify_spec(&tight).unwrap();
        assert!(!tight_verification.accepted());
        assert!(!tight_verification.check.unwrap().ripple_ok);

        // 速率按约分后比较；2/4 与 1/2 等价，2/1 不匹配。
        let unreduced = Resampler::with_half_len(2, 4, 32).unwrap();
        assert!(unreduced.verify_spec(&spec).unwrap().accepted());
        let mismatch = Resampler::with_half_len(2, 1, 16).unwrap();
        assert_eq!(
            mismatch.verify_spec(&spec),
            Err(DesignError::RatioMismatch {
                spec_up: 1,
                spec_down: 2,
                resampler_up: 2,
                resampler_down: 1,
            })
        );

        // 非法规格优先按 validate 顺序报错，而不是速率不匹配。
        let bad = DesignSpec {
            grid_points: 1,
            ..spec
        };
        assert_eq!(resampler.verify_spec(&bad), Err(DesignError::InvalidGrid));
    }

    #[test]
    fn rational_bit_level_boundaries_match_exact_cross_multiplication() {
        use std::cmp::Ordering;
        let samples = [
            (0u32, 1u32),
            (1, 1),
            (u32::MAX, 1),
            (1, u32::MAX),
            (u32::MAX, u32::MAX),
            (1, 2),
            (1, 3),
            (1, 10),
            (2, 3),
            (3, 2),
            (1, 1 << 31),
            (1 << 31, 1),
            (u32::MAX - 1, u32::MAX),
            (u32::MAX, u32::MAX - 1),
        ];
        for (n, d) in samples {
            let r = Rational {
                numerator: n,
                denominator: d,
            };
            let v = r.value();
            assert!(v.is_finite() && !v.is_nan(), "{n}/{d} -> {v}");
            if n == 0 {
                assert_eq!(v, 0.0);
                assert_eq!(r.cmp_nonneg_f64(0.0), Ordering::Equal);
                assert_eq!(r.upper_f64(), 0.0);
                assert!(r.le_f64(f64::from_bits(1)));
                continue;
            }
            // 全部 u32 比值均为正规二进制数：指数域既非 0 也非全 1。
            let exp = (v.to_bits() >> 52) & 0x7ff;
            assert!(exp > 0 && exp < 0x7ff, "{n}/{d} -> {v} exp={exp}");
            let exact = r.cmp_nonneg_f64(v);
            let up = r.upper_f64();
            assert_eq!(r.le_f64(v), exact != Ordering::Greater);
            assert_eq!(r.ge_f64(v), exact != Ordering::Less);
            if exact == Ordering::Greater {
                assert_eq!(up, v.next_up(), "{n}/{d}: exact above value");
            } else {
                assert_eq!(up, v, "{n}/{d}: value already covers exact");
            }
            assert!(r.le_f64(up));
            let prev = f64::from_bits(up.to_bits() - 1);
            assert!(!r.le_f64(prev), "{n}/{d}: previous of {up} must not cover");
            // 相邻方向与精确比较一致（无舍入误差的交叉相乘复核）。
            let below = f64::from_bits(v.to_bits() - 1);
            let above = v.next_up();
            assert_eq!(r.cmp_nonneg_f64(below), Ordering::Greater);
            assert_eq!(r.cmp_nonneg_f64(above), Ordering::Less);
        }

        // 0 与最小次正规数、以及极大 tolerance 的溢出分支。
        let one_over_max = Rational {
            numerator: 1,
            denominator: u32::MAX,
        };
        let min_subnormal = f64::from_bits(1);
        assert_eq!(
            one_over_max.cmp_nonneg_f64(min_subnormal),
            Ordering::Greater
        );
        assert_eq!(
            Rational {
                numerator: 0,
                denominator: 1
            }
            .cmp_nonneg_f64(min_subnormal),
            Ordering::Less
        );
        assert_eq!(
            Rational {
                numerator: 1,
                denominator: 1
            }
            .cmp_nonneg_f64(min_subnormal),
            Ordering::Greater
        );
        let huge = Rational {
            numerator: u32::MAX,
            denominator: 1,
        };
        assert_eq!(huge.cmp_nonneg_f64(f64::MAX), Ordering::Less);
        assert_eq!(huge.cmp_nonneg_f64(1e300), Ordering::Less);
        assert_eq!(
            huge.cmp_nonneg_f64(f64::from_bits(0x7fefffffffffffff)),
            Ordering::Less
        );
        // 精确相等与相邻浮点值：1/2 和 3/2 都是精确可表示的。
        let half = Rational {
            numerator: 1,
            denominator: 2,
        };
        assert_eq!(half.cmp_nonneg_f64(0.5), Ordering::Equal);
        assert_eq!(half.cmp_nonneg_f64(0.25), Ordering::Greater);
        assert_eq!(half.cmp_nonneg_f64(1.0), Ordering::Less);
        assert_eq!(half.value(), 0.5);
        assert_eq!(half.upper_f64(), 0.5);
        assert_eq!(
            Rational {
                numerator: 3,
                denominator: 2
            }
            .value(),
            1.5
        );
    }

    #[test]
    fn rational_upper_f64_rounds_up_and_suggested_tolerances_verify() {
        let third = Rational {
            numerator: 1,
            denominator: 3,
        };
        let up = third.upper_f64();
        assert!(third.le_f64(up));
        assert!(!third.le_f64(up.next_down()));
        assert_eq!(
            Rational {
                numerator: 1,
                denominator: 2,
            }
            .upper_f64(),
            0.5
        );
        assert_eq!(
            Rational {
                numerator: 0,
                denominator: 1,
            }
            .upper_f64(),
            0.0
        );
        // 位级最小性：upper_f64 覆盖精确有理数，且其前一个 positive f64 不覆盖。
        let mut state = 0x1234_5678_9abc_def0u64;
        for _ in 0..2000 {
            state ^= state << 13;
            state ^= state >> 7;
            state ^= state << 17;
            let numerator = (state as u32).max(1);
            let denominator = ((state >> 32) as u32).max(1);
            let ratio = Rational {
                numerator,
                denominator,
            };
            let up = ratio.upper_f64();
            assert!(up.is_finite() && up > 0.0);
            assert!(ratio.le_f64(up), "{ratio} <= {up}");
            let previous = f64::from_bits(up.to_bits() - 1);
            assert!(!ratio.le_f64(previous), "{ratio} <= prev of {up}");
        }

        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.001,
            max_passband_complex_error: Some(0.02),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.001,
            }),
            grid_points: 65,
        };
        let resampler = Resampler::with_half_len(1, 2, 32).unwrap();
        let certificate = resampler.verify_spec(&spec).unwrap().certificate.unwrap();
        let suggested = certificate.suggested_tolerances();
        assert!(suggested.max_passband_ripple <= spec.max_passband_ripple);
        assert!(suggested.max_passband_complex_error <= spec.max_passband_complex_error.unwrap());
        assert!(suggested.max_stopband_gain.unwrap() <= 0.001);
        let suggested_spec = DesignSpec {
            max_passband_ripple: suggested.max_passband_ripple,
            max_passband_complex_error: Some(suggested.max_passband_complex_error),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: suggested.max_stopband_gain.unwrap(),
            }),
            ..spec
        };
        assert!(certificate.check_spec(&suggested_spec).all_ok());
        assert!(resampler.verify_spec(&suggested_spec).unwrap().accepted());

        // 无阻带证书时建议阻带增益为 None。
        let no_stop = DesignSpec {
            stopband: None,
            ..spec
        };
        let no_stop_cert = resampler
            .verify_spec(&no_stop)
            .unwrap()
            .certificate
            .unwrap();
        assert_eq!(no_stop_cert.suggested_tolerances().max_stopband_gain, None);
    }

    #[test]
    fn min_verified_half_len_finds_smallest_strictly_verifiable_taps() {
        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.001,
            max_passband_complex_error: Some(0.02),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.001,
            }),
            grid_points: 65,
        };
        let choice = spec.min_verified_half_len().unwrap();
        assert_eq!(choice.half_len, 18);
        assert_eq!(choice.audit.half_len, choice.half_len);
        assert_eq!(
            choice.audit.continuous_certificate,
            Some(choice.continuous_certificate)
        );
        assert!(choice.continuous_certificate.covers_spec(&spec));
        let resampler = Resampler::with_half_len(1, 2, choice.half_len).unwrap();
        assert_eq!(choice.work_samples, resampler.work_samples());
        assert!(resampler.verify_spec(&spec).unwrap().accepted());
        if choice.half_len > 1 {
            let smaller = Resampler::with_half_len(1, 2, choice.half_len - 1).unwrap();
            assert!(!smaller.verify_spec(&spec).unwrap().accepted());
        }

        // 贴近 Nyquist 时请求频带无法量化覆盖，所有 half_len 都不能通过。
        let edge = DesignSpec {
            passband_cycles_per_sample: 0.4999,
            max_passband_ripple: 100.0,
            max_passband_complex_error: Some(100.0),
            stopband: None,
            grid_points: 8,
            ..spec
        };
        assert_eq!(
            edge.min_verified_half_len(),
            Err(DesignError::NoCertifiedCustomDesign)
        );
        assert_eq!(
            DesignSpec {
                grid_points: 1,
                ..spec
            }
            .min_verified_half_len(),
            Err(DesignError::InvalidGrid)
        );
    }

    #[test]
    fn phase_pruning_is_sound_and_never_rejects_verifiable_half_len() {
        let spec = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.18,
            max_passband_ripple: 0.001,
            max_passband_complex_error: Some(0.02),
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.35,
                max_gain: 0.001,
            }),
            grid_points: 65,
        };
        let mut pruned = 0usize;
        let mut accepted = 0usize;
        for half_len in 8..=24 {
            let resampler = Resampler::with_half_len(1, 2, half_len).unwrap();
            let can =
                cert::phases_can_meet_spec(resampler.up, resampler.half, &resampler.coeffs, &spec);
            let ok = resampler.verify_spec(&spec).unwrap().accepted();
            if !can {
                pruned += 1;
            }
            if ok {
                accepted += 1;
                assert!(can, "pruning rejected verifiable half_len={half_len}");
            }
        }
        assert!(
            pruned > 0 && accepted > 0,
            "pruned={pruned} accepted={accepted}"
        );
        // 请求容差过紧时所需阈值不存在，直接剪枝。
        let impossible = DesignSpec {
            max_passband_ripple: 0.0,
            ..spec
        };
        let resampler = Resampler::with_half_len(1, 2, 24).unwrap();
        assert!(!cert::phases_can_meet_spec(
            resampler.up,
            resampler.half,
            &resampler.coeffs,
            &impossible,
        ));
    }

    #[test]
    fn multi_phase_phase_pruning_matches_certificates() {
        let specs = [
            (
                DesignSpec {
                    up: 3,
                    down: 2,
                    passband_cycles_per_sample: 0.2,
                    max_passband_ripple: 0.001,
                    max_passband_complex_error: Some(0.02),
                    stopband: Some(StopbandSpec {
                        cycles_per_sample: 0.35,
                        max_gain: 0.001,
                    }),
                    grid_points: 33,
                },
                12usize,
            ),
            (
                DesignSpec {
                    up: 160,
                    down: 147,
                    passband_cycles_per_sample: 0.2,
                    max_passband_ripple: 0.1,
                    max_passband_complex_error: Some(0.5),
                    stopband: None,
                    grid_points: 32,
                },
                8usize,
            ),
        ];
        let mut pruned = 0usize;
        let mut accepted = 0usize;
        for (spec, max_half_len) in specs {
            for half_len in 1..=max_half_len {
                let resampler = Resampler::with_half_len(spec.up, spec.down, half_len).unwrap();
                let can = cert::phases_can_meet_spec(
                    resampler.up,
                    resampler.half,
                    &resampler.coeffs,
                    &spec,
                );
                let verification = resampler.verify_spec(&spec).unwrap();
                let ok = verification.accepted();
                if !can {
                    pruned += 1;
                    assert!(
                        !ok,
                        "pruning rejected a verifiable design: {}/{} half_len={half_len}",
                        spec.up, spec.down
                    );
                }
                if ok {
                    accepted += 1;
                    assert!(
                        can,
                        "verified certificate failed phase pruning: {}/{} half_len={half_len}",
                        spec.up, spec.down
                    );
                    assert!(verification.certificate.unwrap().covers_spec(&spec));
                }
            }
        }
        assert!(
            pruned > 0 && accepted > 0,
            "pruned={pruned} accepted={accepted}"
        );
    }

    #[test]
    fn multi_phase_strict_certificate_has_tight_bounds() {
        let spec = DesignSpec {
            up: 160,
            down: 147,
            passband_cycles_per_sample: 0.2,
            max_passband_ripple: 0.1,
            max_passband_complex_error: Some(0.5),
            stopband: None,
            grid_points: 32,
        };
        let choice = spec.design_verified().unwrap();
        assert_eq!(choice.quality, ResampleQuality::Draft);
        assert_eq!(choice.audit.half_len, 8);
        let certificate = choice.continuous_certificate.unwrap();
        assert!(certificate.covers_spec(&spec));
        assert_eq!(certificate.up, 160);
        assert_eq!(certificate.down, 147);
        assert!(certificate.passband_ripple_bound.value() < 0.001);
        assert!(certificate.passband_complex_error_bound.value() < 0.01);
        assert_eq!(certificate.stopband, None);

        let custom_spec = DesignSpec {
            max_passband_ripple: 0.001,
            ..spec
        };
        let custom = custom_spec.min_verified_half_len().unwrap();
        assert!((1..=MAX_HALF_LEN).contains(&custom.half_len));
        assert!(custom.continuous_certificate.covers_spec(&custom_spec));
    }

    #[test]
    fn audit_and_design_validate_arguments() {
        let r = Resampler::new(1, 2).unwrap();
        assert_eq!(r.audit(0.0, None, 33), Err(DesignError::InvalidPassband));
        assert_eq!(
            r.audit(f64::NAN, None, 33),
            Err(DesignError::InvalidPassband)
        );
        assert_eq!(
            r.audit(0.25, Some(0.25), 33),
            Err(DesignError::InvalidStopband)
        );
        assert_eq!(
            r.audit(0.25, Some(0.6), 33),
            Err(DesignError::InvalidStopband)
        );
        assert_eq!(r.audit(0.2, None, 1), Err(DesignError::InvalidGrid));
        assert_eq!(
            r.audit(0.2, None, MAX_AUDIT_GRID + 1),
            Err(DesignError::InvalidGrid)
        );

        let base = DesignSpec {
            up: 1,
            down: 2,
            passband_cycles_per_sample: 0.1,
            max_passband_ripple: 0.1,
            max_passband_complex_error: None,
            stopband: Some(StopbandSpec {
                cycles_per_sample: 0.4,
                max_gain: 0.1,
            }),
            grid_points: 17,
        };
        assert_eq!(
            DesignSpec {
                max_passband_ripple: -0.1,
                ..base
            }
            .design(),
            Err(DesignError::InvalidTolerance)
        );
        assert_eq!(
            DesignSpec {
                max_passband_complex_error: Some(f64::INFINITY),
                ..base
            }
            .design(),
            Err(DesignError::InvalidTolerance)
        );
        assert_eq!(
            DesignSpec {
                stopband: Some(StopbandSpec {
                    cycles_per_sample: 0.4,
                    max_gain: -0.1,
                }),
                ..base
            }
            .design(),
            Err(DesignError::InvalidTolerance)
        );
        assert_eq!(
            DesignSpec {
                passband_cycles_per_sample: 0.5,
                ..base
            }
            .design(),
            Err(DesignError::InvalidStopband)
        );
        assert_eq!(
            DesignSpec { up: 0, ..base }.design(),
            Err(DesignError::Resample(ResampleError::ZeroRatio))
        );
    }

    #[test]
    fn certified_tables_match_frozen_fingerprints() {
        let cases = [
            (147u32, 160u32, 32usize, 0x2c42_c7c6_2af5_0493u64),
            (160, 147, 16, 0x7308_99eb_804f_2d07),
            (1, 2, 32, 0x18f9_a4fb_ca43_0af5),
        ];
        let got: Vec<u64> = cases
            .iter()
            .map(|&(up, down, half, _)| {
                let r = Resampler::new(up, down).unwrap();
                assert_eq!(r.half_len(), half);
                assert!(r.certificate().is_some());
                coeff_fingerprint(&r)
            })
            .collect();
        let want: Vec<u64> = cases.iter().map(|&(_, _, _, hash)| hash).collect();
        assert_eq!(
            got, want,
            "update fingerprints only after re-auditing certificates"
        );
    }

    #[test]
    fn continuous_certificate_validates_requests_and_reports_failures() {
        let r = Resampler::with_half_len(1, 1, 1).unwrap();
        assert_eq!(
            r.continuous_certificate(0.0, None),
            Err(DesignError::InvalidPassband)
        );
        assert_eq!(
            r.continuous_certificate(f64::NAN, None),
            Err(DesignError::InvalidPassband)
        );
        assert_eq!(
            r.continuous_certificate(0.1, Some(0.1)),
            Err(DesignError::InvalidStopband)
        );
        assert_eq!(r.continuous_certificate(0.1, Some(0.5)).unwrap(), None);
        assert_eq!(
            r.continuous_certificate(0.1, Some(0.500_001)),
            Err(DesignError::InvalidStopband)
        );
        assert_eq!(
            r.continuous_certificate(0.1, Some(f64::INFINITY)),
            Err(DesignError::InvalidStopband)
        );
        // A 3-tap identity row cannot be flat across nearly the whole Nyquist band.
        assert_eq!(r.continuous_certificate(0.49, None).unwrap(), None);
        // Stopband at Nyquist quantizes to 1/2 and has no open interval to certify.
        assert_eq!(
            r.continuous_certificate(0.01, Some(0.499_999)).unwrap(),
            None
        );
    }

    #[test]
    fn continuous_certificate_covers_default_and_custom_designs() {
        let cases = [
            (147u32, 160u32, 3.0 / 8.0, Some(63.0 / 128.0)),
            (160, 147, 5.0 / 12.0, None),
            (1, 2, 3.0 / 16.0, Some(5.0 / 16.0)),
            (3, 2, 0.2, None),
        ];
        for (up, down, pass, stop) in cases {
            let resampler = Resampler::new(up, down).unwrap();
            let cert = resampler
                .continuous_certificate(pass, stop)
                .unwrap()
                .unwrap_or_else(|| {
                    panic!("no certificate for {up}/{down} pass={pass} stop={stop:?}")
                });
            let audit = resampler.audit(pass, stop, 257).unwrap();
            assert_eq!(audit.continuous_certificate, Some(cert));
            assert!(cert.passband_high_cycles_per_sample.value() <= pass + 1e-12);
            assert!(audit.passband_max_ripple <= cert.passband_ripple_bound.value() + 1e-9);
            assert!(
                audit.passband_max_complex_error
                    <= cert.passband_complex_error_bound.value() + 1e-9
            );
            match (stop, cert.stopband) {
                (None, None) => {}
                (Some(requested), Some(band)) => {
                    assert!(band.low_cycles_per_sample.value() >= requested - 1e-12);
                    assert_eq!(band.high_cycles_per_sample.value(), 0.5);
                    let numeric = audit.stopband_max_gain.unwrap();
                    assert!(numeric <= band.amplitude_bound.value() + 1e-9);
                }
                other => panic!("stop certificate mismatch: {other:?}"),
            }
        }
    }
}
