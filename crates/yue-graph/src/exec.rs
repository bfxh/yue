//! 多速率 + PDC 的图执行器（M2）。
//!
//! 约定：
//! - 每个节点的 `rate` 是相对图基准采样率的比例 `num/den`（采样数/基准样本）。
//! - 节点的 `latency` 以**该节点自身采样率**的样本数计；执行器用延迟线真实延迟输出。
//! - 边重采样由 [`ResampleMode`] 选择：默认的 [`ResampleMode::PolyphaseFir`] 使用
//!   `yue-resample` 的流式多相 FIR，并把因果前瞻 `half_len` 换算到目的节点域计入 PDC；
//!   [`ResampleMode::ZeroOrderHold`] 为显式可选的确定性零阶保持（无额外群延迟）。
//! - PDC：同一节点的输入先换算到目标节点采样域（向上取整），取最大值，短路径用
//!   整数延迟补到该最大值。
//! - 所有工作缓冲区在 [`Executor::prepare`] / [`Executor::prepare_with_resampling`] 中一次分配；
//!   [`Executor::process_block`] 不做堆分配，并用 `yue_mix::mix_into` 求和。

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fmt;

use yue_core::ONE;
use yue_mix::{mix_into, Contribution, MixError, MAX_VOICES};
use yue_resample::{ResampleError, Resampler};

/// `Executor::prepare*` 允许的最大基准块长（样本）。
pub const MAX_BASE_BLOCK: usize = 65_536;
/// 整张图预分配工作缓冲、延迟线与重采样暂存的总样本数上限（64 MiB，i32）。
pub const MAX_WORK_SAMPLES: usize = 16_777_216;
/// FIR 滤波节点的最大抽头数（与 `yue-resample` 的 257 抽头上界一致）。
pub const MAX_FIR_TAPS: usize = 257;
/// 双二阶节点系数的最大绝对值：`2 * ONE = 2^31`（等价于 Q1.30 的 ±2.0）。
pub const BIQUAD_COEF_MAX: i64 = 2 * (ONE as i64);
/// 压摆率限制节点的最大每步变化量：`2 * ONE = 2^31`（样本值域 `[-ONE, ONE]` 下的最大差值）。
pub const MAX_SLEW_STEP: i64 = 2 * (ONE as i64);

/// 双二阶（biquad）节点系数：Q1.30 定点，与样本共用同一 `ONE = 2^30` 标度。
///
/// 转置直接 II 型差分方程（`a0` 已归一化为 `ONE`，每步把状态与输出饱和到 `[-ONE, ONE]`）：
///
/// ```text
/// y[n]  = sat((b0*x[n] + s1[n-1]*ONE) >> 30)
/// s1[n] = sat((b1*x[n] - a1*y[n] + s2[n-1]*ONE) >> 30)
/// s2[n] = sat((b2*x[n] - a2*y[n]) >> 30)
/// ```
///
/// 每个系数必须在 `[-BIQUAD_COEF_MAX, BIQUAD_COEF_MAX]`（即 `[-2·ONE, 2·ONE]`）内；
/// `+2·ONE = 2^31` 超出 `i32`，所以系数用 `i64` 存放。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct BiquadCoeffs {
    /// 前馈系数 `b0`。
    pub b0: i64,
    /// 前馈系数 `b1`。
    pub b1: i64,
    /// 前馈系数 `b2`。
    pub b2: i64,
    /// 反馈系数 `a1`（在差分方程中以 `-a1*y` 出现）。
    pub a1: i64,
    /// 反馈系数 `a2`（在差分方程中以 `-a2*y` 出现）。
    pub a2: i64,
}

impl BiquadCoeffs {
    /// 构造一组系数（Q1.30，`a0` 已归一化为 `ONE`）。
    #[must_use]
    pub const fn new(b0: i64, b1: i64, b2: i64, a1: i64, a2: i64) -> Self {
        Self { b0, b1, b2, a1, a2 }
    }

    fn in_range(&self) -> bool {
        [self.b0, self.b1, self.b2, self.a1, self.a2]
            .iter()
            .all(|&v| (-BIQUAD_COEF_MAX..=BIQUAD_COEF_MAX).contains(&v))
    }
}

/// 相对图基准采样率的有理速率：`num / den` 个节点样本对应 1 个基准样本。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rate {
    /// 分子（必须非零）。
    pub num: u32,
    /// 分母（必须非零）。
    pub den: u32,
}

impl Rate {
    /// 1:1 基准速率。
    pub const BASE: Self = Self { num: 1, den: 1 };

    /// 构造并约分；任一分量为 0 返回 `None`。
    #[must_use]
    pub fn new(num: u32, den: u32) -> Option<Self> {
        if num == 0 || den == 0 {
            return None;
        }
        let g = gcd(num, den);
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

fn gcd64(mut a: u64, mut b: u64) -> u64 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// 图边的重采样模式。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ResampleMode {
    /// 确定性零阶保持：无额外延迟（显式选择；M2 早期默认行为）。
    ZeroOrderHold,
    /// 流式多相 FIR 重采样（默认）：`yue-resample` 的窗函数 sinc，因果前瞻
    /// `half_len` 个源样本计入边延迟与 PDC；同速率边不插入重采样器。
    PolyphaseFir,
}

/// 执行器支持的最小节点算子（刻意保持无状态、无 `dyn`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// 外部输入源节点；`inputs` 必须为空。
    Source,
    /// 单输入增益节点；增益是 Q31，必须在 `[-ONE, ONE]`。
    Gain(i32),
    /// 多输入求和节点；输入数 1..=[`MAX_VOICES`]。
    Mix,
    /// 单输入因果 FIR 节点；抽头存放在 [`ExecNode::taps`]，Q31 必须在 `[-ONE, ONE]`。
    /// 长度必须为奇数且不超过 [`MAX_FIR_TAPS`]；固有延迟为 `(len - 1) / 2` 个节点样本。
    Fir,
    /// 单输入双二阶 IIR 节点（转置直接 II 型，零固有延迟，饱和算术）；系数存放在
    /// [`ExecNode::biquad`]，Q1.30 定点且在 `[-2·ONE, 2·ONE]`。
    Biquad,
    /// 单输入单极点低通（指数平滑）节点（一阶 IIR，零固有延迟，饱和算术）；
    /// 平滑系数是 Q1.30 定点且在 `[0, ONE]`，`ONE` 为直通、`0` 为保持。
    OnePole(i32),
    /// 双输入 Q31 乘法（VCA / 环形调制）节点：输入必须恰好 2 路，零固有延迟，
    /// `y[n] = sat((a[n] * b[n] + HALF) >> 30)`，输出恒在 `[-ONE, ONE]`。
    Mul,
    /// 单输入压摆率限制（slew limiter / rate limiter）节点：零固有延迟，每步输出相对
    /// 上一输出最多变化 `step`（Q1.30 差值，`[0, MAX_SLEW_STEP]`）：
    /// 输出朝输入移动 `step`，差距不超过 `step` 时直接取输入。
    Slew(i64),
    /// 单输入隔直高通（DC blocker）节点：零固有延迟，一阶 IIR
    /// `y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`（Q1.30 定点）；
    /// 反馈系数 `r` 是 Q1.30 定点且在 `[0, ONE]`，`ONE` 在值域内是恒等直通、
    /// `0` 是一阶差分（零初态下首样本直通，其后 `sat(x[n] - x[n-1])`）。
    DcBlock(i32),
    /// 单输入硬限幅（clamp / hard clip）节点：零固有延迟、无状态；限幅值 `limit`
    /// 是 Q1.30 定点且在 `[0, ONE]`，输出 `y[n] = clamp(x[n], -limit, limit)`，
    /// 因此 `limit = ONE` 在值域内是恒等直通、`limit = 0` 恒为静音。
    Clamp(i32),
    /// 单输入全波整流（abs / full-wave rectifier）节点：零固有延迟、无状态；
    /// 输出 `y[n] = |x[n]|`，恒为非负且在 `[0, ONE]` 内。
    Abs,
    /// 单输入直流偏置（bias / DC offset）节点：零固有延迟、无状态；偏置值 `bias`
    /// 是 Q1.30 定点且在 `[-ONE, ONE]`，输出 `y[n] = sat(x[n] + bias)`。
    Bias(i32),
    /// 零输入内部常量源（constant / DC source）节点：零固有延迟、无状态；常量值
    /// `value` 是 Q1.30 定点且在 `[-ONE, ONE]`，每个节点样本输出 `value`。
    /// 与 [`Op::Source`] 不同，它不占用外部 `sources` 缓冲槽位。
    Const(i32),
    /// 双输入取小（min / lower selector）节点：零固有延迟、无状态；
    /// 输出 `y[n] = min(a[n], b[n])`。
    Min,
    /// 双输入取大（max / upper selector）节点：零固有延迟、无状态；
    /// 输出 `y[n] = max(a[n], b[n])`。
    Max,
    /// 单输入平方（square）节点：零固有延迟、无状态；
    /// 输出 `y[n] = sat((x[n] * x[n] + HALF) >> 30)`，恒为非负且在 `[0, ONE]` 内。
    Square,
}

/// 执行图节点定义。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecNode {
    /// 名字（诊断用）。
    pub name: String,
    /// 相对基准采样率的速率。
    pub rate: Rate,
    /// 自身延迟（节点采样率下的样本数）。
    pub latency: u32,
    /// 输入节点下标。
    pub inputs: Vec<usize>,
    /// 节点算子。
    pub op: Op,
    /// 仅 `Op::Fir` 使用：Q31 抽头 `h[0]..h[L-1]`，满足
    /// `y[n] = Σ h[k] · x[n-k]`；其他算子必须为空。
    pub taps: Vec<i32>,
    /// 仅 `Op::Biquad` 使用：转置直接 II 型系数；其他算子必须为 `None`。
    pub biquad: Option<BiquadCoeffs>,
}

impl ExecNode {
    /// 创建一个外部输入源节点（延迟 0）。
    #[must_use]
    pub fn source(name: impl Into<String>, rate: Rate) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: Vec::new(),
            op: Op::Source,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入增益节点（延迟 0）。
    #[must_use]
    pub fn gain(name: impl Into<String>, rate: Rate, input: usize, gain: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Gain(gain),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个多输入求和节点（延迟 0）。
    #[must_use]
    pub fn mix(name: impl Into<String>, rate: Rate, inputs: Vec<usize>) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs,
            op: Op::Mix,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入因果 FIR 节点。
    ///
    /// `taps` 是 Q31 抽头（`y[n] = Σ taps[k] · x[n-k]`），必须非空、奇数长度且
    /// 不超过 [`MAX_FIR_TAPS`]，每个值在 `[-ONE, ONE]`。节点固有延迟自动设为
    /// `(taps.len() - 1) / 2`（中心抽头位置），编译时若被 [`Self::with_latency`]
    /// 改成别的值会返回 [`ExecError::FirLatencyMismatch`]。
    #[must_use]
    pub fn fir(name: impl Into<String>, rate: Rate, input: usize, taps: Vec<i32>) -> Self {
        let latency = taps
            .len()
            .checked_sub(1)
            .map_or(0, |n| u32::try_from(n / 2).unwrap_or(u32::MAX));
        Self {
            name: name.into(),
            rate,
            latency,
            inputs: vec![input],
            op: Op::Fir,
            taps,
            biquad: None,
        }
    }

    /// 创建一个单输入双二阶 IIR 节点（转置直接 II 型，零固有延迟）。
    ///
    /// 系数为 Q1.30 定点 `[b0, b1, b2, a1, a2]`（`a0` 已归一化为 `ONE`），每个值必须
    /// 在 `[-BIQUAD_COEF_MAX, BIQUAD_COEF_MAX]`（即 `[-2·ONE, 2·ONE]`）内，越界在
    /// 编译时返回 [`ExecError::BiquadCoefOutOfRange`]。每步状态与输出都饱和到
    /// `[-ONE, ONE]`，因此任意合法系数下内部状态与输出都不会溢出 `i32`。
    #[must_use]
    pub fn biquad(name: impl Into<String>, rate: Rate, input: usize, coeffs: BiquadCoeffs) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Biquad,
            taps: Vec::new(),
            biquad: Some(coeffs),
        }
    }

    /// 创建一个单输入单极点低通（指数平滑）节点（零固有延迟）。
    ///
    /// 平滑系数 `k` 为 Q1.30 定点 `[0, ONE]`：`ONE` 是恒等直通，`0` 保持上一输出
    /// （初值 0）。差分方程为
    /// `y[n] = sat((k*x[n] + (ONE - k)*y[n-1] + HALF) >> 30)`，每步输出饱和到
    /// `[-ONE, ONE]`。越界系数在编译时返回 [`ExecError::OnePoleCoefOutOfRange`]。
    #[must_use]
    pub fn onepole(name: impl Into<String>, rate: Rate, input: usize, k: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::OnePole(k),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个双输入 Q31 乘法（VCA / 环形调制）节点（零固有延迟）。
    ///
    /// 两个输入分别为 `input_a` 与 `input_b`（顺序不影响结果），每个节点样本计算
    /// `y[n] = sat((a[n] * b[n] + HALF) >> 30)`，`HALF = 2^29`；`a`/`b` 在
    /// `[-ONE, ONE]` 时乘积绝对值不超过 `ONE²`，四舍五入右移后仍在 `[-ONE, ONE]`。
    /// 输入数量不是 2 时编译返回 [`ExecError::BadArity`]。
    #[must_use]
    pub fn mul(name: impl Into<String>, rate: Rate, input_a: usize, input_b: usize) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input_a, input_b],
            op: Op::Mul,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入压摆率限制（slew limiter）节点（零固有延迟）。
    ///
    /// `step` 是每个节点样本允许的最大变化量（Q1.30 差值，必须在
    /// `[0, MAX_SLEW_STEP]`，`MAX_SLEW_STEP = 2·ONE`；越界在编译时返回
    /// [`ExecError::SlewStepOutOfRange`]）。设上一输出为 `y`、输入为 `x`：
    /// `x - y > step` 时 `y' = y + step`，`x - y < -step` 时 `y' = y - step`，
    /// 否则 `y' = x`；结果削波到 `[-ONE, ONE]`。`step = 0` 保持上一输出（初值 0），
    /// `step = 2·ONE` 在值域内是恒等直通。
    #[must_use]
    pub fn slew(name: impl Into<String>, rate: Rate, input: usize, step: i64) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Slew(step),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入隔直高通（DC blocker）节点（零固有延迟）。
    ///
    /// 反馈系数 `r` 为 Q1.30 定点 `[0, ONE]`（越界在编译时返回
    /// [`ExecError::DcBlockCoefOutOfRange`]）。差分方程为
    /// `y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`，
    /// 初始状态 `x[-1] = y[-1] = 0`，每步输出饱和到 `[-ONE, ONE]`；
    /// 每节点保存 `(x1, y1)` 两个 `i32` 状态。`r = ONE` 在值域内是恒等直通，
    /// `r = 0` 是饱和一阶差分（`y[n] = sat(x[n] - x[n-1])`）。
    #[must_use]
    pub fn dcblock(name: impl Into<String>, rate: Rate, input: usize, r: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::DcBlock(r),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入硬限幅（clamp / hard clip）节点（零固有延迟、无状态）。
    ///
    /// `limit` 是 Q1.30 限幅值，必须在 `[0, ONE]`（越界在编译时返回
    /// [`ExecError::ClampLimitOutOfRange`]）。每个节点样本输出
    /// `y[n] = clamp(x[n], -limit, limit)`：`x > limit` 取 `limit`，`x < -limit`
    /// 取 `-limit`，否则直通。`limit = ONE` 在值域内是恒等直通，`limit = 0`
    /// 恒为静音；输出恒在 `[-limit, limit]`（也就在 `[-ONE, ONE]`）。
    #[must_use]
    pub fn clamp(name: impl Into<String>, rate: Rate, input: usize, limit: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Clamp(limit),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入全波整流（abs）节点（零固有延迟、无状态）。
    ///
    /// 每个节点样本输出 `y[n] = |x[n]|`：`x < 0` 取 `-x`，否则直通。输入在
    /// `[-ONE, ONE]` 时输出恒在 `[0, ONE]`（`-x` 不会在 `i32` 上溢出，因为
    /// `x != i32::MIN`）。`|x|` 关于 0 对称且幂等。
    #[must_use]
    pub fn abs(name: impl Into<String>, rate: Rate, input: usize) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Abs,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入直流偏置（bias / DC offset）节点（零固有延迟、无状态）。
    ///
    /// `bias` 是 Q1.30 偏置值，必须在 `[-ONE, ONE]`（越界在编译时返回
    /// [`ExecError::BiasOutOfRange`]）。每个节点样本输出
    /// `y[n] = sat(x[n] + bias)`：`x + bias > ONE` 取 `ONE`，`x + bias < -ONE`
    /// 取 `-ONE`，否则直通（`x`、`bias ∈ [-ONE, ONE]`，和不超过 `2·ONE`，用
    /// `i64` 计算后削波）。`bias = 0` 在值域内恒等，`bias = ONE` 把非负输入
    /// 推满幅、把 `-ONE` 推到 `0`，`bias = -ONE` 对称；`y` 恒在 `[-ONE, ONE]`。
    #[must_use]
    pub fn bias(name: impl Into<String>, rate: Rate, input: usize, bias: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Bias(bias),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个零输入内部常量源（constant / DC source）节点（零固有延迟、无状态）。
    ///
    /// `value` 是 Q1.30 常量值，必须在 `[-ONE, ONE]`（越界在编译时返回
    /// [`ExecError::ConstOutOfRange`]）。节点不接受输入（带输入返回
    /// [`ExecError::BadArity`]），也不占用外部 `sources` 缓冲槽位：每个节点样本
    /// 输出 `value`，声明的 `latency` 照常由节点延迟线实现（延迟期间输出 0）。
    #[must_use]
    pub fn constant(name: impl Into<String>, rate: Rate, value: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: Vec::new(),
            op: Op::Const(value),
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个双输入取小（min）节点（零固有延迟、无状态）。
    ///
    /// 输入必须恰好两路（否则在编译时返回 [`ExecError::BadArity`]）。每个节点
    /// 样本输出 `y[n] = min(a[n], b[n])`：交换两输入结果不变、幂等、结合、关于
    /// 两输入各自单调不降；`min(x, ONE) = x`、`min(x, -ONE) = -ONE`（值域内）。
    #[must_use]
    pub fn min(name: impl Into<String>, rate: Rate, a: usize, b: usize) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![a, b],
            op: Op::Min,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个双输入取大（max）节点（零固有延迟、无状态）。
    ///
    /// 输入必须恰好两路（否则在编译时返回 [`ExecError::BadArity`]）。每个节点
    /// 样本输出 `y[n] = max(a[n], b[n])`：交换两输入结果不变、幂等、结合、关于
    /// 两输入各自单调不降；`max(x, -ONE) = x`、`max(x, ONE) = ONE`（值域内）。
    #[must_use]
    pub fn max(name: impl Into<String>, rate: Rate, a: usize, b: usize) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![a, b],
            op: Op::Max,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 创建一个单输入平方（square）节点（零固有延迟、无状态）。
    ///
    /// 输入必须恰好一路（否则在编译时返回 [`ExecError::BadArity`]）。每个节点
    /// 样本输出 `y[n] = sat((x[n] * x[n] + HALF) >> 30)`：`x = ±ONE` 取 `ONE`、
    /// `x = 0` 取 `0`；输出恒非负且在 `[0, ONE]` 内，关于 0 对称。
    #[must_use]
    pub fn square(name: impl Into<String>, rate: Rate, input: usize) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Square,
            taps: Vec::new(),
            biquad: None,
        }
    }

    /// 设置节点自身延迟（节点采样率下的样本数）。
    #[must_use]
    pub fn with_latency(mut self, latency: u32) -> Self {
        self.latency = latency;
        self
    }
}

/// 图执行/编译错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecError {
    /// 空图。
    Empty,
    /// 有环。
    Cycle,
    /// 输入下标越界或自指。
    BadInput {
        /// 出错节点（原始下标）。
        node: usize,
        /// 出错输入。
        input: usize,
    },
    /// `master` 下标越界。
    BadOutput(usize),
    /// 节点算子与输入数量不匹配（Source/Const 带输入、Gain/Fir/Biquad/OnePole/Slew/DcBlock/Clamp/Abs/Bias/Square
    /// 非单输入、Mul/Min/Max 非双输入、Mix 空输入）。
    BadArity {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 增益不在 `[-ONE, ONE]`。
    GainOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 扇入超过 [`MAX_VOICES`]。
    TooManyInputs {
        /// 出错节点（原始下标）。
        node: usize,
        /// 实际输入数。
        count: usize,
    },
    /// 速率分子或分母为 0。
    BadRate {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 延迟或延迟换算溢出 `u64`/`usize`。
    LatencyOverflow {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// `prepare` 的 `max_base_block` 为 0 或超过 [`MAX_BASE_BLOCK`]。
    InvalidBlockSize,
    /// 预分配的工作缓冲、延迟线或重采样暂存超过 [`MAX_WORK_SAMPLES`]。
    ResourceLimit {
        /// 触发上限的原始节点下标。
        node: usize,
        /// 该次请求的样本数。
        samples: usize,
    },
    /// 请求的基准块长超过 `prepare` 时声明的上限。
    BlockTooLarge {
        /// 上限。
        max: usize,
        /// 本次请求。
        got: usize,
    },
    /// 提供的外部源切片数量与 Source 节点数量不一致。
    SourceCount {
        /// 期望数量。
        expected: usize,
        /// 实际数量。
        got: usize,
    },
    /// 输出缓冲区小于本次主节点输出样本数。
    OutputTooSmall {
        /// 需要的最少样本数。
        needed: usize,
        /// 提供的样本数。
        got: usize,
    },
    /// 块长超过预分配工作缓冲区（理论上不应发生）。
    BufferOverflow {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 全局样本位置/重采样索引溢出。
    PositionOverflow,
    /// 外部源样本不在 `[-ONE, ONE]`。
    SourceOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// `mix_into` 校验失败（正常路径不应发生，除非出现实现缺陷）。
    Mix {
        /// 出错节点（原始下标）。
        node: usize,
        /// 底层混音错误。
        error: MixError,
    },
    /// 边多相 FIR 重采样器构造或运行失败。
    Resample {
        /// 目的节点（原始下标）。
        node: usize,
        /// 源节点（原始下标）。
        input: usize,
        /// `yue-resample` 返回的错误。
        error: ResampleError,
    },
    /// 多相 FIR 边在目的块中缺少应有输出（内部因果不变量失效）。
    ResampleUnderrun {
        /// 目的节点（原始下标）。
        node: usize,
    },
    /// FIR 节点抽头不合法：空、偶数长度、超过 [`MAX_FIR_TAPS`]，或非 FIR 节点携带抽头。
    InvalidFirTaps {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// FIR 节点抽头不在 `[-ONE, ONE]`。
    FirTapOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// FIR 节点延迟与固有中心延迟 `(len - 1) / 2` 不一致。
    FirLatencyMismatch {
        /// 出错节点（原始下标）。
        node: usize,
        /// 期望延迟。
        expected: u32,
        /// 实际设置的延迟。
        got: u32,
    },
    /// 双二阶节点系数不合法：任一系数不在 `[-2·ONE, 2·ONE]`。
    BiquadCoefOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 双二阶节点缺少系数，或非双二阶节点携带了系数。
    InvalidBiquad {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 单极点节点系数不在 `[0, ONE]`。
    OnePoleCoefOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 压摆率限制节点步长不在 `[0, MAX_SLEW_STEP]`。
    SlewStepOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 隔直高通节点系数不在 `[0, ONE]`。
    DcBlockCoefOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 硬限幅节点限幅值不在 `[0, ONE]`。
    ClampLimitOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 直流偏置节点偏置值不在 `[-ONE, ONE]`。
    BiasOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 常量源节点常量值不在 `[-ONE, ONE]`。
    ConstOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
}

impl fmt::Display for ExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("empty graph"),
            Self::Cycle => f.write_str("graph has a cycle"),
            Self::BadInput { node, input } => write!(f, "node {node} has bad input {input}"),
            Self::BadOutput(m) => write!(f, "bad master node {m}"),
            Self::BadArity { node } => write!(f, "node {node} has invalid input arity"),
            Self::GainOutOfRange { node } => write!(f, "node {node} gain out of range"),
            Self::TooManyInputs { node, count } => {
                write!(f, "node {node} has {count} inputs (limit {MAX_VOICES})")
            }
            Self::BadRate { node } => write!(f, "node {node} has zero rate component"),
            Self::LatencyOverflow { node } => write!(f, "node {node} latency overflow"),
            Self::InvalidBlockSize => f.write_str("invalid max base block size"),
            Self::ResourceLimit { node, samples } => {
                write!(
                    f,
                    "node {node} preallocation of {samples} samples exceeds work limit"
                )
            }
            Self::BlockTooLarge { max, got } => {
                write!(f, "base block {got} exceeds prepared max {max}")
            }
            Self::SourceCount { expected, got } => {
                write!(f, "expected {expected} source buffers, got {got}")
            }
            Self::OutputTooSmall { needed, got } => {
                write!(f, "output buffer needs {needed} samples, got {got}")
            }
            Self::BufferOverflow { node } => write!(f, "node {node} work buffer overflow"),
            Self::PositionOverflow => f.write_str("sample position overflow"),
            Self::SourceOutOfRange { node } => {
                write!(f, "source node {node} sample outside [-ONE, ONE]")
            }
            Self::Mix { node, error } => write!(f, "node {node} mix failed: {error}"),
            Self::Resample { node, input, error } => {
                write!(f, "edge {input}->{node} resample failed: {error}")
            }
            Self::ResampleUnderrun { node } => {
                write!(f, "node {node} FIR resampler underrun")
            }
            Self::InvalidFirTaps { node } => {
                write!(f, "node {node} has invalid FIR taps")
            }
            Self::FirTapOutOfRange { node } => {
                write!(f, "node {node} FIR tap outside [-ONE, ONE]")
            }
            Self::FirLatencyMismatch {
                node,
                expected,
                got,
            } => write!(
                f,
                "node {node} FIR latency {got} does not match inherent latency {expected}"
            ),
            Self::BiquadCoefOutOfRange { node } => {
                write!(f, "node {node} biquad coefficient outside [-2*ONE, 2*ONE]")
            }
            Self::InvalidBiquad { node } => {
                write!(f, "node {node} has invalid biquad configuration")
            }
            Self::OnePoleCoefOutOfRange { node } => {
                write!(f, "node {node} one-pole coefficient outside [0, ONE]")
            }
            Self::SlewStepOutOfRange { node } => {
                write!(f, "node {node} slew step outside [0, MAX_SLEW_STEP]")
            }
            Self::DcBlockCoefOutOfRange { node } => {
                write!(f, "node {node} dc-block coefficient outside [0, ONE]")
            }
            Self::ClampLimitOutOfRange { node } => {
                write!(f, "node {node} clamp limit outside [0, ONE]")
            }
            Self::BiasOutOfRange { node } => {
                write!(f, "node {node} bias outside [-ONE, ONE]")
            }
            Self::ConstOutOfRange { node } => {
                write!(f, "node {node} constant outside [-ONE, ONE]")
            }
        }
    }
}

impl std::error::Error for ExecError {}

/// 多速率图的编译结果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecCompiled {
    /// 拓扑序（原始节点下标）。
    pub order: Vec<usize>,
    /// 每个节点的到达时刻，单位是该节点自身速率的样本数。
    pub arrival: Vec<u64>,
    /// `pad[i][k]` 是节点 `i` 第 `k` 条输入需要补的延迟，单位是节点 `i` 的样本数。
    pub pad: Vec<Vec<u64>>,
    /// 主节点输出相对图起点的延迟，单位是基准采样率样本数（向上取整）。
    pub total_latency_base: u64,
    /// Source 节点下标（升序，对应 `process_block` 的 `sources` 顺序）。
    pub source_nodes: Vec<usize>,
    /// 主节点下标。
    pub master: usize,
}

fn ceil_ratio(numer: u128, denom: u128) -> Option<u64> {
    if denom == 0 {
        return None;
    }
    let q = numer / denom + u128::from(!numer.is_multiple_of(denom));
    u64::try_from(q).ok()
}

/// 把源节点到达时刻（源速率样本数）换算为目的速率样本数，向上取整。
fn convert_arrival(arrival: u64, dst: Rate, src: Rate) -> Option<u64> {
    let numer = u128::from(arrival)
        .checked_mul(u128::from(src.den))?
        .checked_mul(u128::from(dst.num))?;
    let denom = u128::from(src.num) * u128::from(dst.den);
    ceil_ratio(numer, denom)
}

struct FirEdgePlan {
    up: u32,
    down: u32,
    delay_dst: u64,
}

/// 计算一条边的多相 FIR 方案；同速率返回 `None`（不插入重采样器）。
fn fir_edge_plan(src: Rate, dst: Rate) -> Result<Option<FirEdgePlan>, ResampleError> {
    let numer = u64::from(dst.num) * u64::from(src.den);
    let denom = u64::from(src.num) * u64::from(dst.den);
    let g = gcd64(numer, denom);
    let up64 = numer / g;
    let down64 = denom / g;
    if up64 == down64 {
        return Ok(None);
    }
    if up64 > u64::from(u32::MAX) || down64 > u64::from(u32::MAX) {
        return Err(ResampleError::RatioTooLarge {
            up: u32::try_from(up64).unwrap_or(u32::MAX),
            down: u32::try_from(down64).unwrap_or(u32::MAX),
        });
    }
    let (up, down, half) = Resampler::plan_default(up64 as u32, down64 as u32)?;
    let delay_dst = ceil_ratio((half as u128) * u128::from(up), u128::from(down))
        .ok_or(ResampleError::PositionOverflow)?;
    Ok(Some(FirEdgePlan {
        up,
        down,
        delay_dst,
    }))
}

/// 编译多速率执行图：校验、拓扑排序、延迟传播与 PDC 补齐（默认多相 FIR 边）。
///
/// # Errors
///
/// 空图、环、非法输入/速率/算子、扇入超限或延迟换算溢出时返回 [`ExecError`]。
pub fn compile_exec(nodes: &[ExecNode], master: usize) -> Result<ExecCompiled, ExecError> {
    compile_exec_with_resampling(nodes, master, ResampleMode::PolyphaseFir)
}

/// 按指定边重采样模式编译多速率执行图。
///
/// [`ResampleMode::PolyphaseFir`] 会把每条异速率边的因果前瞻 `half_len` 源样本
/// 换算到目的节点采样域（向上取整）并计入到达时刻与 PDC 补齐。
///
/// # Errors
///
/// 除 [`compile_exec`] 的错误外，FIR 重采样比例/系数表不受支持时返回
/// [`ExecError::Resample`]。
pub fn compile_exec_with_resampling(
    nodes: &[ExecNode],
    master: usize,
    mode: ResampleMode,
) -> Result<ExecCompiled, ExecError> {
    if nodes.is_empty() {
        return Err(ExecError::Empty);
    }
    let n = nodes.len();
    if master >= n {
        return Err(ExecError::BadOutput(master));
    }
    for (i, node) in nodes.iter().enumerate() {
        if node.rate.num == 0 || node.rate.den == 0 {
            return Err(ExecError::BadRate { node: i });
        }
        for &j in &node.inputs {
            if j >= n || j == i {
                return Err(ExecError::BadInput { node: i, input: j });
            }
        }
        if !matches!(node.op, Op::Fir) && !node.taps.is_empty() {
            return Err(ExecError::InvalidFirTaps { node: i });
        }
        if !matches!(node.op, Op::Biquad) && node.biquad.is_some() {
            return Err(ExecError::InvalidBiquad { node: i });
        }
        match node.op {
            Op::Source => {
                if !node.inputs.is_empty() {
                    return Err(ExecError::BadArity { node: i });
                }
            }
            Op::Const(value) => {
                if !node.inputs.is_empty() {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(-ONE..=ONE).contains(&value) {
                    return Err(ExecError::ConstOutOfRange { node: i });
                }
            }
            Op::Gain(gain) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(-ONE..=ONE).contains(&gain) {
                    return Err(ExecError::GainOutOfRange { node: i });
                }
            }
            Op::Mix => {
                if node.inputs.is_empty() {
                    return Err(ExecError::BadArity { node: i });
                }
                if node.inputs.len() > MAX_VOICES {
                    return Err(ExecError::TooManyInputs {
                        node: i,
                        count: node.inputs.len(),
                    });
                }
            }
            Op::Fir => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                let len = node.taps.len();
                if len == 0 || len % 2 == 0 || len > MAX_FIR_TAPS {
                    return Err(ExecError::InvalidFirTaps { node: i });
                }
                if node.taps.iter().any(|&t| !(-ONE..=ONE).contains(&t)) {
                    return Err(ExecError::FirTapOutOfRange { node: i });
                }
                let expected = ((len - 1) / 2) as u32;
                if node.latency != expected {
                    return Err(ExecError::FirLatencyMismatch {
                        node: i,
                        expected,
                        got: node.latency,
                    });
                }
            }
            Op::Biquad => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                let Some(coeffs) = node.biquad else {
                    return Err(ExecError::InvalidBiquad { node: i });
                };
                if !coeffs.in_range() {
                    return Err(ExecError::BiquadCoefOutOfRange { node: i });
                }
            }
            Op::OnePole(k) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(0..=ONE).contains(&k) {
                    return Err(ExecError::OnePoleCoefOutOfRange { node: i });
                }
            }
            Op::Mul => {
                if node.inputs.len() != 2 {
                    return Err(ExecError::BadArity { node: i });
                }
            }
            Op::Slew(step) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(0..=MAX_SLEW_STEP).contains(&step) {
                    return Err(ExecError::SlewStepOutOfRange { node: i });
                }
            }
            Op::DcBlock(r) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(0..=ONE).contains(&r) {
                    return Err(ExecError::DcBlockCoefOutOfRange { node: i });
                }
            }
            Op::Clamp(limit) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(0..=ONE).contains(&limit) {
                    return Err(ExecError::ClampLimitOutOfRange { node: i });
                }
            }
            Op::Abs => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
            }
            Op::Bias(bias) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(-ONE..=ONE).contains(&bias) {
                    return Err(ExecError::BiasOutOfRange { node: i });
                }
            }
            Op::Min | Op::Max => {
                if node.inputs.len() != 2 {
                    return Err(ExecError::BadArity { node: i });
                }
            }
            Op::Square => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
            }
        }
    }

    let mut indeg: Vec<usize> = nodes.iter().map(|x| x.inputs.len()).collect();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, node) in nodes.iter().enumerate() {
        for &j in &node.inputs {
            succ[j].push(i);
        }
    }
    let mut queue: VecDeque<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(i) = queue.pop_front() {
        order.push(i);
        for &s in &succ[i] {
            indeg[s] -= 1;
            if indeg[s] == 0 {
                queue.push_back(s);
            }
        }
    }
    if order.len() != n {
        return Err(ExecError::Cycle);
    }

    let mut arrival = vec![0u64; n];
    let mut pad: Vec<Vec<u64>> = vec![Vec::new(); n];
    for &i in &order {
        let dst = nodes[i].rate;
        if nodes[i].inputs.is_empty() {
            arrival[i] = u64::from(nodes[i].latency);
            continue;
        }
        let mut conv = Vec::with_capacity(nodes[i].inputs.len());
        let mut max_in = 0u64;
        for &j in &nodes[i].inputs {
            let mut v = convert_arrival(arrival[j], dst, nodes[j].rate)
                .ok_or(ExecError::LatencyOverflow { node: i })?;
            if mode == ResampleMode::PolyphaseFir {
                let plan =
                    fir_edge_plan(nodes[j].rate, dst).map_err(|error| ExecError::Resample {
                        node: i,
                        input: j,
                        error,
                    })?;
                if let Some(plan) = plan {
                    v = v
                        .checked_add(plan.delay_dst)
                        .ok_or(ExecError::LatencyOverflow { node: i })?;
                }
            }
            if v > max_in {
                max_in = v;
            }
            conv.push(v);
        }
        pad[i] = conv.iter().map(|&v| max_in - v).collect();
        arrival[i] = max_in
            .checked_add(u64::from(nodes[i].latency))
            .ok_or(ExecError::LatencyOverflow { node: i })?;
    }

    let master_rate = nodes[master].rate;
    let total_latency_base = ceil_ratio(
        u128::from(arrival[master]) * u128::from(master_rate.den),
        u128::from(master_rate.num),
    )
    .ok_or(ExecError::LatencyOverflow { node: master })?;

    let source_nodes: Vec<usize> = (0..n)
        .filter(|&i| matches!(nodes[i].op, Op::Source))
        .collect();

    Ok(ExecCompiled {
        order,
        arrival,
        pad,
        total_latency_base,
        source_nodes,
        master,
    })
}

struct DelayLine {
    buf: Vec<i32>,
    head: usize,
}

impl DelayLine {
    fn new(delay: usize) -> Self {
        Self {
            buf: vec![0; delay],
            head: 0,
        }
    }

    fn push(&mut self, x: i32) -> i32 {
        if self.buf.is_empty() {
            return x;
        }
        let out = self.buf[self.head];
        self.buf[self.head] = x;
        self.head += 1;
        if self.head == self.buf.len() {
            self.head = 0;
        }
        out
    }
}

struct EdgeState {
    scratch: Vec<i32>,
    delay: DelayLine,
    fir: Option<FirEdge>,
}

struct SampleRing {
    buf: Vec<i32>,
    head: usize,
    len: usize,
}

impl SampleRing {
    fn new(capacity: usize) -> Self {
        debug_assert!(capacity > 0);
        Self {
            buf: vec![0; capacity],
            head: 0,
            len: 0,
        }
    }

    fn len(&self) -> usize {
        self.len
    }

    fn capacity(&self) -> usize {
        self.buf.len()
    }

    fn push_slice(&mut self, data: &[i32]) -> bool {
        if data.len() > self.capacity() - self.len {
            return false;
        }
        for &x in data {
            let idx = (self.head + self.len) % self.capacity();
            self.buf[idx] = x;
            self.len += 1;
        }
        true
    }

    fn pop(&mut self) -> Option<i32> {
        if self.len == 0 {
            return None;
        }
        let x = self.buf[self.head];
        self.head += 1;
        if self.head == self.capacity() {
            self.head = 0;
        }
        self.len -= 1;
        Some(x)
    }
}

struct FirEdge {
    resampler: Resampler,
    fresh: Vec<i32>,
    pending: SampleRing,
    delay_dst: u64,
}

struct FirNodeState {
    history: Vec<i32>,
    head: usize,
}

/// 一个 FIR 输出样本：Q31 点积、四舍五入右移 30、出口削波到 `[-ONE, ONE]`。
///
/// `history` 长度为 `taps.len() - 1`，`head` 指向最近一次写入的输入；
/// `taps.len() == 1` 时 `history` 为空且不更新历史。
fn fir_step(taps: &[i32], history: &mut [i32], head: &mut usize, x: i32) -> i32 {
    debug_assert_eq!(history.len() + 1, taps.len());
    let mut acc = i128::from(taps[0]) * i128::from(x);
    let cap = history.len();
    if cap > 0 {
        for (k, &tap) in taps.iter().enumerate().skip(1) {
            let offset = k - 1;
            let idx = if *head >= offset {
                *head - offset
            } else {
                *head + cap - offset
            };
            acc += i128::from(tap) * i128::from(history[idx]);
        }
        *head += 1;
        if *head == cap {
            *head = 0;
        }
        history[*head] = x;
    }
    let rounded = (acc + (1i128 << 29)) >> 30;
    rounded.clamp(-i128::from(ONE), i128::from(ONE)) as i32
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct BiquadState {
    s1: i32,
    s2: i32,
}

/// 把 Q60 累加器四舍五入右移 30 并饱和到 `[-ONE, ONE]`（`i128` 中间量，先削波再转 `i32`）。
#[inline]
fn sat_shift_q30(acc: i128) -> i32 {
    let rounded = (acc + (1i128 << 29)) >> 30;
    rounded.clamp(-i128::from(ONE), i128::from(ONE)) as i32
}

/// 双二阶节点单个样本：转置直接 II 型、Q1.30 系数、每步状态与输出都饱和。
///
/// 方程（所有量均为 Q1.30，`x`/`y`/`s` 在 `[-ONE, ONE]`，系数在 `[-2·ONE, 2·ONE]`）：
///
/// ```text
/// y  = sat((b0*x + s1*ONE) >> 30)
/// s1 = sat((b1*x - a1*y + s2*ONE) >> 30)
/// s2 = sat((b2*x - a2*y) >> 30)
/// ```
///
/// 由于每一步都先饱和，即使系数对应不稳定极点，状态与输出也始终留在 `[-ONE, ONE]`。
fn biquad_step(c: &BiquadCoeffs, s: &mut BiquadState, x: i32) -> i32 {
    let x128 = i128::from(x);
    let y = sat_shift_q30(i128::from(c.b0) * x128 + i128::from(s.s1) * i128::from(ONE));
    let y128 = i128::from(y);
    let s1 = sat_shift_q30(
        i128::from(c.b1) * x128 - i128::from(c.a1) * y128 + i128::from(s.s2) * i128::from(ONE),
    );
    let s2 = sat_shift_q30(i128::from(c.b2) * x128 - i128::from(c.a2) * y128);
    s.s1 = s1;
    s.s2 = s2;
    y
}

/// 单极点节点单个样本：`y = sat((k*x + (ONE - k)*y_prev + HALF) >> 30)`。
///
/// `k` 在 `[0, ONE]`，`x` 与 `y_prev` 在 `[-ONE, ONE]`。两个权重非负且和为 `ONE`，
/// 累加器绝对值不超过 `ONE²`（加 `HALF` 后仍远小于 `i64` 上界），结果恒在
/// `[-ONE, ONE]`。`k = ONE` 时 `y = x`（直通）；`k = 0` 时 `y = y_prev`（保持）。
#[inline]
fn onepole_step(k: i32, state: &mut i32, x: i32) -> i32 {
    let acc = i128::from(k) * i128::from(x) + i128::from(ONE - k) * i128::from(*state);
    let y = sat_shift_q30(acc);
    *state = y;
    y
}

/// `Op::Mul` 节点单个样本：`y = sat((a * b + HALF) >> 30)`。
///
/// `a`/`b` 在 `[-ONE, ONE]` 时乘积绝对值不超过 `ONE²`（`i128` 中间量，加 `HALF`
/// 后连 `i64` 都不溢出），四舍五入右移 30 后结果恒在 `[-ONE, ONE]`。
#[inline]
fn mul_step(a: i32, b: i32) -> i32 {
    sat_shift_q30(i128::from(a) * i128::from(b))
}

/// `Op::Square` 节点单个样本：`y = sat((x * x + HALF) >> 30)`。
///
/// `x` 在 `[-ONE, ONE]` 时平方不超过 `ONE²`，四舍五入右移 30 后输出恒在
/// `[0, ONE]`，关于 0 对称。
#[inline]
fn square_step(x: i32) -> i32 {
    sat_shift_q30(i128::from(x) * i128::from(x))
}

/// `Op::Slew` 节点单个样本：把输出朝输入移动至多 `step`（`step ∈ [0, MAX_SLEW_STEP]`）。
///
/// 设上一输出为 `y`、输入为 `x`：`x - y > step` 时 `y + step`，`x - y < -step` 时
/// `y - step`，否则直接取 `x`；最后削波到 `[-ONE, ONE]`（在 `x`/`y` 值域内且 `step ≥ 0`
/// 时分支结果本就在 `y` 与 `x` 之间，削波不改变值）。中间量用 `i64`：`x - y` 最大
/// 可达 `2·ONE = 2^31`，超出 `i32` 范围。
#[inline]
fn slew_step(step: i64, state: &mut i32, x: i32) -> i32 {
    let y = i64::from(*state);
    let xi = i64::from(x);
    let delta = xi - y;
    let next = if delta > step {
        y + step
    } else if delta < -step {
        y - step
    } else {
        xi
    };
    let out = next.clamp(-i64::from(ONE), i64::from(ONE)) as i32;
    *state = out;
    out
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
struct DcBlockState {
    x1: i32,
    y1: i32,
}

/// `Op::DcBlock` 节点单个样本：`y = sat(((x - x1) * ONE + r * y1 + HALF) >> 30)`。
///
/// `r` 在 `[0, ONE]`，`x`/`x1`/`y1` 在 `[-ONE, ONE]`。`(x - x1)` 绝对值不超过
/// `2·ONE`，乘 `ONE` 后不超过 `2·ONE²`，再加 `r·y1`（不超过 `ONE²`），总和绝对值
/// 不超过 `3·ONE²`（加 `HALF` 后仍远小于 `i64` 上界）；结果经 `sat_shift_q30`
/// 四舍五入右移 30 并饱和到 `[-ONE, ONE]`。`r = ONE` 且 `y1 = x1` 时 `y = x`
/// （恒等直通）；`r = 0` 时 `y = sat(x - x1)`（一阶差分）。
#[inline]
fn dcblock_step(r: i32, state: &mut DcBlockState, x: i32) -> i32 {
    let acc = (i128::from(x) - i128::from(state.x1)) * i128::from(ONE)
        + i128::from(r) * i128::from(state.y1);
    let y = sat_shift_q30(acc);
    state.x1 = x;
    state.y1 = y;
    y
}

/// `Op::Clamp` 节点单个样本：`clamp(x, -limit, limit)`（`limit ∈ [0, ONE]`）。
///
/// `x > limit` 取 `limit`，`x < -limit` 取 `-limit`，否则直通；输出恒在
/// `[-limit, limit]`。由于 `limit ≥ 0`，`-limit` 不会在 `i32` 上溢出。
#[inline]
fn clamp_step(limit: i32, x: i32) -> i32 {
    if x > limit {
        limit
    } else if x < -limit {
        -limit
    } else {
        x
    }
}

/// `Op::Abs` 节点单个样本：`y = |x|`。
///
/// 执行器保证输入样本在 `[-ONE, ONE]`（`ONE = 2^30`，不等于 `i32::MIN`），
/// 因此 `-x` 不会在 `i32` 上溢出；输出恒在 `[0, ONE]`。
#[inline]
fn abs_step(x: i32) -> i32 {
    if x < 0 {
        -x
    } else {
        x
    }
}

/// `Op::Bias` 节点单个样本：`y = sat(x + bias)`。
///
/// `x`、`bias` 都在 `[-ONE, ONE]`，和落在 `[-2·ONE, 2·ONE]`（`2·ONE = 2^31`
/// 超出 `i32`，故用 `i64` 计算），超出 `[-ONE, ONE]` 时饱和到边界。
#[inline]
fn bias_step(bias: i32, x: i32) -> i32 {
    let sum = i64::from(x) + i64::from(bias);
    let one = i64::from(ONE);
    if sum > one {
        ONE
    } else if sum < -one {
        -ONE
    } else {
        sum as i32
    }
}

/// 预分配好的多速率图执行器。
pub struct Executor {
    compiled: ExecCompiled,
    rates: Vec<Rate>,
    ops: Vec<Op>,
    fir_taps: Vec<Vec<i32>>,
    fir_state: Vec<FirNodeState>,
    biquad_coeffs: Vec<Option<BiquadCoeffs>>,
    biquad_state: Vec<BiquadState>,
    onepole_state: Vec<i32>,
    slew_state: Vec<i32>,
    dcblock_state: Vec<DcBlockState>,
    orig: Vec<usize>,
    rank_of_node: Vec<usize>,
    inputs_rank: Vec<Vec<usize>>,
    source_slot: Vec<usize>,
    node_delay: Vec<DelayLine>,
    buffers: Vec<Vec<i32>>,
    edges: Vec<Vec<EdgeState>>,
    starts: Vec<u64>,
    lens: Vec<usize>,
    last: Vec<i32>,
    pending: Vec<Option<i32>>,
    max_base_block: usize,
    base_pos: u64,
    master_rank: usize,
    mode: ResampleMode,
}

fn fir_fresh_capacity(max_src_len: usize, up: u32, down: u32) -> Option<usize> {
    let numer = u128::try_from(max_src_len)
        .ok()?
        .checked_mul(u128::from(up))?;
    let cap = usize::try_from(ceil_ratio(numer, u128::from(down))?).ok()?;
    cap.checked_add(2)
}

fn charge_work(total: &mut usize, samples: usize, node: usize) -> Result<(), ExecError> {
    let next = total
        .checked_add(samples)
        .ok_or(ExecError::ResourceLimit { node, samples })?;
    if next > MAX_WORK_SAMPLES {
        return Err(ExecError::ResourceLimit { node, samples });
    }
    *total = next;
    Ok(())
}

fn max_block_len(rate: Rate, max_base_block: usize) -> Option<usize> {
    let numer = u128::try_from(max_base_block)
        .ok()?
        .checked_mul(u128::from(rate.num))?
        .checked_add(u128::from(rate.den) - 1)?;
    let len = numer / u128::from(rate.den) + 1;
    usize::try_from(len).ok()
}

fn samples_before(base_pos: u64, rate: Rate) -> Option<u64> {
    let numer = u128::from(base_pos).checked_mul(u128::from(rate.num))?;
    ceil_ratio(numer, u128::from(rate.den))
}

fn source_position(dest_idx: u64, dst: Rate, src: Rate) -> Option<u64> {
    let numer = u128::from(dest_idx)
        .checked_mul(u128::from(dst.den))?
        .checked_mul(u128::from(src.num))?;
    let denom = u128::from(dst.num) * u128::from(src.den);
    let q = numer / denom;
    u64::try_from(q).ok()
}

impl Executor {
    /// 编译图并预分配所有工作缓冲区。
    ///
    /// `max_base_block` 是单次 `process_block` 允许的最大基准块长（样本）。
    ///
    /// # Errors
    ///
    /// 图非法时返回 [`ExecError`]；`max_base_block` 为 0 或过大返回
    /// [`ExecError::InvalidBlockSize`]。
    pub fn prepare(
        nodes: &[ExecNode],
        master: usize,
        max_base_block: usize,
    ) -> Result<Self, ExecError> {
        Self::prepare_with_resampling(nodes, master, max_base_block, ResampleMode::PolyphaseFir)
    }

    /// 按指定边重采样模式编译图并预分配所有工作缓冲区。
    ///
    /// [`ResampleMode::PolyphaseFir`] 为每条异速率边构造独立的流式
    /// [`Resampler`]，并预分配输出暂存、待消费队列与 PDC 延迟线；配置阶段
    /// 可能因比例/系数表超限返回 [`ExecError::Resample`]。
    ///
    /// # Errors
    ///
    /// 图非法、块长非法、重采样比例不受支持或预分配容量溢出时返回 [`ExecError`]。
    pub fn prepare_with_resampling(
        nodes: &[ExecNode],
        master: usize,
        max_base_block: usize,
        mode: ResampleMode,
    ) -> Result<Self, ExecError> {
        if max_base_block == 0 || max_base_block > MAX_BASE_BLOCK {
            return Err(ExecError::InvalidBlockSize);
        }
        let compiled = compile_exec_with_resampling(nodes, master, mode)?;
        let n = nodes.len();
        let order = compiled.order.clone();
        let mut rank_of_node = vec![0usize; n];
        for (rank, &orig) in order.iter().enumerate() {
            rank_of_node[orig] = rank;
        }
        let rates: Vec<Rate> = order.iter().map(|&i| nodes[i].rate).collect();
        let ops: Vec<Op> = order.iter().map(|&i| nodes[i].op).collect();
        let orig = order.clone();
        let inputs_rank: Vec<Vec<usize>> = order
            .iter()
            .map(|&i| nodes[i].inputs.iter().map(|&j| rank_of_node[j]).collect())
            .collect();
        let mut source_slot = vec![usize::MAX; n];
        for (slot, &orig_i) in compiled.source_nodes.iter().enumerate() {
            source_slot[rank_of_node[orig_i]] = slot;
        }
        let mut total_work = 0usize;
        let fir_taps: Vec<Vec<i32>> = order.iter().map(|&i| nodes[i].taps.clone()).collect();
        let mut fir_state = Vec::with_capacity(n);
        for (rank, &orig_i) in order.iter().enumerate() {
            if matches!(nodes[orig_i].op, Op::Fir) {
                let tap_len = fir_taps[rank].len();
                charge_work(&mut total_work, tap_len, orig_i)?;
                let hist_len = tap_len - 1;
                charge_work(&mut total_work, hist_len, orig_i)?;
                fir_state.push(FirNodeState {
                    history: vec![0; hist_len],
                    head: 0,
                });
            } else {
                fir_state.push(FirNodeState {
                    history: Vec::new(),
                    head: 0,
                });
            }
        }
        let biquad_coeffs: Vec<Option<BiquadCoeffs>> =
            order.iter().map(|&i| nodes[i].biquad).collect();
        let biquad_state = vec![BiquadState::default(); n];
        let onepole_state = vec![0i32; n];
        let slew_state = vec![0i32; n];
        let dcblock_state = vec![DcBlockState::default(); n];
        let mut buffers = Vec::with_capacity(n);
        for (rank, &r) in rates.iter().enumerate() {
            let cap = max_block_len(r, max_base_block).ok_or(ExecError::InvalidBlockSize)?;
            charge_work(&mut total_work, cap, orig[rank])?;
            buffers.push(vec![0i32; cap]);
        }
        let mut node_delay = Vec::with_capacity(n);
        for &orig_i in &order {
            // FIR 节点的延迟已由因果卷积本身实现（原始输出相对输入中心晚 half 个样本），
            // 不再叠加额外延迟线；其余节点用延迟线实现声明的 latency。
            let d = if matches!(nodes[orig_i].op, Op::Fir) {
                0
            } else {
                usize::try_from(nodes[orig_i].latency)
                    .map_err(|_| ExecError::LatencyOverflow { node: orig_i })?
            };
            charge_work(&mut total_work, d, orig_i)?;
            node_delay.push(DelayLine::new(d));
        }
        let mut edges = Vec::with_capacity(n);
        for (rank, &orig_i) in order.iter().enumerate() {
            let mut row = Vec::with_capacity(inputs_rank[rank].len());
            for (k, &src_rank) in inputs_rank[rank].iter().enumerate() {
                let pad = usize::try_from(compiled.pad[orig_i][k])
                    .map_err(|_| ExecError::LatencyOverflow { node: orig_i })?;
                charge_work(&mut total_work, pad, orig_i)?;
                let mut fir = None;
                if mode == ResampleMode::PolyphaseFir {
                    let plan = fir_edge_plan(rates[src_rank], rates[rank]).map_err(|error| {
                        ExecError::Resample {
                            node: orig_i,
                            input: orig[src_rank],
                            error,
                        }
                    })?;
                    if let Some(plan) = plan {
                        let resampler_work = Resampler::default_work_samples(plan.up, plan.down)
                            .map_err(|error| ExecError::Resample {
                                node: orig_i,
                                input: orig[src_rank],
                                error,
                            })?;
                        charge_work(&mut total_work, resampler_work, orig_i)?;
                        let resampler = Resampler::new(plan.up, plan.down).map_err(|error| {
                            ExecError::Resample {
                                node: orig_i,
                                input: orig[src_rank],
                                error,
                            }
                        })?;
                        let fresh_cap =
                            fir_fresh_capacity(buffers[src_rank].len(), plan.up, plan.down)
                                .ok_or(ExecError::PositionOverflow)?;
                        let pending_cap = fresh_cap
                            .checked_add(plan.up as usize)
                            .and_then(|x| x.checked_add(16))
                            .ok_or(ExecError::PositionOverflow)?;
                        let fir_work =
                            fresh_cap
                                .checked_add(pending_cap)
                                .ok_or(ExecError::ResourceLimit {
                                    node: orig_i,
                                    samples: fresh_cap,
                                })?;
                        charge_work(&mut total_work, fir_work, orig_i)?;
                        fir = Some(FirEdge {
                            resampler,
                            fresh: vec![0i32; fresh_cap],
                            pending: SampleRing::new(pending_cap),
                            delay_dst: plan.delay_dst,
                        });
                    }
                }
                charge_work(&mut total_work, buffers[rank].len(), orig_i)?;
                row.push(EdgeState {
                    scratch: vec![0i32; buffers[rank].len()],
                    delay: DelayLine::new(pad),
                    fir,
                });
            }
            edges.push(row);
        }
        let master_rank = rank_of_node[master];
        Ok(Self {
            compiled,
            rates,
            ops,
            fir_taps,
            fir_state,
            biquad_coeffs,
            biquad_state,
            onepole_state,
            slew_state,
            dcblock_state,
            orig,
            rank_of_node,
            inputs_rank,
            source_slot,
            node_delay,
            buffers,
            edges,
            starts: vec![0; n],
            lens: vec![0; n],
            last: vec![0; n],
            pending: vec![None; n],
            max_base_block,
            base_pos: 0,
            master_rank,
            mode,
        })
    }

    /// 当前边重采样模式。
    #[must_use]
    pub fn resample_mode(&self) -> ResampleMode {
        self.mode
    }

    /// 编译结果。
    #[must_use]
    pub fn compiled(&self) -> &ExecCompiled {
        &self.compiled
    }

    /// 下一次 `process_block` 的基准起点。
    #[must_use]
    pub fn base_pos(&self) -> u64 {
        self.base_pos
    }

    /// 主节点在 `max_base_block` 下可能输出的最大样本数（输出缓冲区上界）。
    #[must_use]
    pub fn max_output_block(&self) -> usize {
        self.buffers[self.master_rank].len()
    }

    /// 处理一个基准块，把主节点输出写入 `out[..返回的样本数]`。
    ///
    /// `sources[slot]` 对应 `compiled().source_nodes[slot]` 的完整外部输入缓冲
    ///（按该源节点速率采样）；超出切片长度的部分按静音处理。`out` 的长度必须
    /// 至少为本次主节点输出样本数（可用 [`Self::max_output_block`] 分配）。
    ///
    /// 所有可预检的错误（块过大、源数量不符、输出缓冲过小、源样本越界）都在
    /// 修改执行器状态之前返回；成功时推进 `base_pos`。
    ///
    /// # Errors
    ///
    /// 输入缓冲/源样本不满足契约，或内部混音校验失败时返回 [`ExecError`]。
    pub fn process_block(
        &mut self,
        base_len: usize,
        sources: &[&[i32]],
        out: &mut [i32],
    ) -> Result<usize, ExecError> {
        if base_len > self.max_base_block {
            return Err(ExecError::BlockTooLarge {
                max: self.max_base_block,
                got: base_len,
            });
        }
        if sources.len() != self.compiled.source_nodes.len() {
            return Err(ExecError::SourceCount {
                expected: self.compiled.source_nodes.len(),
                got: sources.len(),
            });
        }
        let t0 = self.base_pos;
        let t1 = t0
            .checked_add(u64::try_from(base_len).map_err(|_| ExecError::PositionOverflow)?)
            .ok_or(ExecError::PositionOverflow)?;
        let n = self.rates.len();
        let mut master_len = 0usize;
        for r in 0..n {
            let start = samples_before(t0, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let end = samples_before(t1, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let len = usize::try_from(end - start).map_err(|_| ExecError::PositionOverflow)?;
            if len > self.buffers[r].len() {
                return Err(ExecError::BufferOverflow { node: self.orig[r] });
            }
            if r == self.master_rank {
                master_len = len;
            }
        }
        if out.len() < master_len {
            return Err(ExecError::OutputTooSmall {
                needed: master_len,
                got: out.len(),
            });
        }
        for (slot, &orig_i) in self.compiled.source_nodes.iter().enumerate() {
            let r = self.rank_of_node[orig_i];
            let start = samples_before(t0, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let end = samples_before(t1, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let len = usize::try_from(end - start).map_err(|_| ExecError::PositionOverflow)?;
            let src = sources[slot];
            let src_len = u64::try_from(src.len()).map_err(|_| ExecError::PositionOverflow)?;
            for t in 0..len {
                let idx = start + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                if idx < src_len {
                    let v = src[idx as usize];
                    if !(-ONE..=ONE).contains(&v) {
                        return Err(ExecError::SourceOutOfRange { node: orig_i });
                    }
                }
            }
        }
        // 所有可预检错误都已在修改执行器状态之前返回；现在才提交本次块范围。
        for r in 0..n {
            let start = samples_before(t0, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let end = samples_before(t1, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let len = usize::try_from(end - start).map_err(|_| ExecError::PositionOverflow)?;
            self.starts[r] = start;
            self.lens[r] = len;
        }
        for slot in self.pending.iter_mut() {
            *slot = None;
        }

        let master_rank = self.master_rank;
        let next_pos = t1;
        let Self {
            rates,
            ops,
            fir_taps,
            fir_state,
            biquad_coeffs,
            biquad_state,
            onepole_state,
            slew_state,
            dcblock_state,
            orig,
            inputs_rank,
            source_slot,
            node_delay,
            buffers,
            edges,
            starts,
            lens,
            last,
            pending,
            ..
        } = self;

        for r in 0..n {
            let len = lens[r];
            let start = starts[r];
            let op = ops[r];
            match op {
                Op::Source => {
                    let slot = source_slot[r];
                    let src = sources[slot];
                    let src_len =
                        u64::try_from(src.len()).map_err(|_| ExecError::PositionOverflow)?;
                    let out_buf = &mut buffers[r][..len];
                    let delay = &mut node_delay[r];
                    for (t, slot_out) in out_buf.iter_mut().enumerate() {
                        let idx =
                            start + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                        let raw = if idx < src_len { src[idx as usize] } else { 0 };
                        *slot_out = delay.push(raw);
                    }
                    if len > 0 {
                        pending[r] = Some(out_buf[len - 1]);
                    }
                }
                Op::Const(value) => {
                    let out_buf = &mut buffers[r][..len];
                    let delay = &mut node_delay[r];
                    for slot_out in out_buf.iter_mut() {
                        *slot_out = delay.push(value);
                    }
                    if len > 0 {
                        pending[r] = Some(out_buf[len - 1]);
                    }
                }
                Op::Gain(_)
                | Op::Mix
                | Op::Fir
                | Op::Biquad
                | Op::OnePole(_)
                | Op::Mul
                | Op::Slew(_)
                | Op::DcBlock(_)
                | Op::Clamp(_)
                | Op::Abs
                | Op::Bias(_)
                | Op::Min
                | Op::Max
                | Op::Square => {
                    let (prev_buffers, rest) = buffers.split_at_mut(r);
                    let out_buf = &mut rest[0][..len];
                    let gain = match op {
                        Op::Gain(g) => g,
                        _ => ONE,
                    };
                    let input_count = inputs_rank[r].len();
                    for k in 0..input_count {
                        let src_rank = inputs_rank[r][k];
                        let src_rate = rates[src_rank];
                        let dst_rate = rates[r];
                        let src_start = starts[src_rank];
                        let src_len = lens[src_rank];
                        let src_buf = &prev_buffers[src_rank];
                        let EdgeState {
                            scratch,
                            delay,
                            fir,
                        } = &mut edges[r][k];
                        let scratch = &mut scratch[..len];
                        if let Some(fir) = fir.as_mut() {
                            if src_len != 0 {
                                let needed =
                                    fir.resampler.output_capacity(src_len).map_err(|error| {
                                        ExecError::Resample {
                                            node: orig[r],
                                            input: orig[src_rank],
                                            error,
                                        }
                                    })?;
                                if needed > fir.fresh.len()
                                    || needed > fir.pending.capacity() - fir.pending.len()
                                {
                                    return Err(ExecError::BufferOverflow { node: orig[r] });
                                }
                                let got = fir
                                    .resampler
                                    .process_into(&src_buf[..src_len], &mut fir.fresh[..needed])
                                    .map_err(|error| ExecError::Resample {
                                        node: orig[r],
                                        input: orig[src_rank],
                                        error,
                                    })?;
                                if got != needed || !fir.pending.push_slice(&fir.fresh[..got]) {
                                    return Err(ExecError::BufferOverflow { node: orig[r] });
                                }
                            }
                            let mut zero_prefix = if start >= fir.delay_dst {
                                0
                            } else {
                                let remaining = fir.delay_dst - start;
                                let len64 =
                                    u64::try_from(len).map_err(|_| ExecError::PositionOverflow)?;
                                usize::try_from(remaining.min(len64))
                                    .map_err(|_| ExecError::PositionOverflow)?
                            };
                            let consume = len - zero_prefix;
                            if fir.pending.len() < consume {
                                return Err(ExecError::ResampleUnderrun { node: orig[r] });
                            }
                            for slot_in in scratch.iter_mut().take(len) {
                                let raw = if zero_prefix > 0 {
                                    zero_prefix -= 1;
                                    0
                                } else {
                                    fir.pending
                                        .pop()
                                        .ok_or(ExecError::ResampleUnderrun { node: orig[r] })?
                                };
                                *slot_in = delay.push(raw);
                            }
                        } else {
                            for (t, slot_in) in scratch.iter_mut().enumerate() {
                                let dest_idx = start
                                    + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                                let src_idx = source_position(dest_idx, dst_rate, src_rate)
                                    .ok_or(ExecError::PositionOverflow)?;
                                let sample = if src_idx < src_start {
                                    if src_idx + 1 == src_start {
                                        last[src_rank]
                                    } else {
                                        0
                                    }
                                } else {
                                    let off = usize::try_from(src_idx - src_start)
                                        .map_err(|_| ExecError::PositionOverflow)?;
                                    if off < src_len {
                                        src_buf[off]
                                    } else {
                                        0
                                    }
                                };
                                *slot_in = delay.push(sample);
                            }
                        }
                    }
                    if matches!(op, Op::Fir) {
                        let taps = &fir_taps[r];
                        let state = &mut fir_state[r];
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = fir_step(taps, &mut state.history, &mut state.head, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if matches!(op, Op::Biquad) {
                        let Some(coeffs) = biquad_coeffs[r] else {
                            return Err(ExecError::InvalidBiquad { node: orig[r] });
                        };
                        let state = &mut biquad_state[r];
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = biquad_step(&coeffs, state, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if let Op::OnePole(k) = op {
                        let state = &mut onepole_state[r];
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = onepole_step(k, state, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if matches!(op, Op::Mul) {
                        let a = &edges[r][0].scratch[..len];
                        let b = &edges[r][1].scratch[..len];
                        for ((slot_out, &sa), &sb) in out_buf.iter_mut().zip(a).zip(b) {
                            *slot_out = mul_step(sa, sb);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if let Op::Slew(step) = op {
                        let state = &mut slew_state[r];
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = slew_step(step, state, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if let Op::DcBlock(r_coef) = op {
                        let state = &mut dcblock_state[r];
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = dcblock_step(r_coef, state, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if let Op::Clamp(limit) = op {
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = clamp_step(limit, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if matches!(op, Op::Abs) {
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = abs_step(sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if let Op::Bias(bias) = op {
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = bias_step(bias, sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if matches!(op, Op::Min | Op::Max) {
                        let is_min = matches!(op, Op::Min);
                        let a = &edges[r][0].scratch[..len];
                        let b = &edges[r][1].scratch[..len];
                        for ((slot_out, &x), &y) in out_buf.iter_mut().zip(a).zip(b) {
                            *slot_out = if is_min { x.min(y) } else { x.max(y) };
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else if matches!(op, Op::Square) {
                        for (slot_out, &sample) in
                            out_buf.iter_mut().zip(&edges[r][0].scratch[..len])
                        {
                            *slot_out = square_step(sample);
                        }
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    } else {
                        let mut contribs = [Contribution {
                            id: 0,
                            gain: 0,
                            samples: &[],
                        }; MAX_VOICES];
                        for (k, slot) in contribs.iter_mut().enumerate().take(input_count) {
                            *slot = Contribution {
                                id: u32::try_from(k).map_err(|_| ExecError::PositionOverflow)?,
                                gain,
                                samples: &edges[r][k].scratch[..len],
                            };
                        }
                        mix_into(&contribs[..input_count], out_buf).map_err(|error| {
                            ExecError::Mix {
                                node: orig[r],
                                error,
                            }
                        })?;
                        let delay = &mut node_delay[r];
                        for x in out_buf.iter_mut() {
                            *x = delay.push(*x);
                        }
                    }
                    if len > 0 {
                        pending[r] = Some(out_buf[len - 1]);
                    }
                }
            }
        }
        for r in 0..n {
            if let Some(v) = pending[r] {
                last[r] = v;
            }
        }
        out[..master_len].copy_from_slice(&buffers[master_rank][..master_len]);
        self.base_pos = next_pos;
        Ok(master_len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn base() -> Rate {
        Rate::BASE
    }

    #[test]
    fn compile_exec_parallel_paths_get_exact_pads() {
        let nodes = vec![
            ExecNode::source("src", base()),
            ExecNode::gain("fast", base(), 0, ONE / 2).with_latency(10),
            ExecNode::gain("slow", base(), 0, ONE).with_latency(30),
            ExecNode::mix("bus", base(), vec![1, 2]),
        ];
        let c = compile_exec(&nodes, 3).unwrap();
        assert_eq!(c.order, vec![0, 1, 2, 3]);
        assert_eq!(c.arrival, vec![0, 10, 30, 30]);
        assert_eq!(c.pad[3], vec![20, 0]);
        assert_eq!(c.total_latency_base, 30);
        assert_eq!(c.source_nodes, vec![0]);
    }

    #[test]
    fn compile_exec_converts_latency_across_rates_with_ceil() {
        // src0 at 1/2 -> mix at 1/1; src1 at 2/1 latency 1 -> arrival 1 at 2x = 0.5 base -> ceil 1.
        let nodes = vec![
            ExecNode::source("half", Rate::new(1, 2).unwrap()),
            ExecNode::source("double", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let c = compile_exec_with_resampling(&nodes, 2, ResampleMode::ZeroOrderHold).unwrap();
        assert_eq!(c.arrival, vec![0, 1, 1]);
        assert_eq!(c.pad[2], vec![1, 0]);
        assert_eq!(c.total_latency_base, 1);
    }

    #[test]
    fn compile_exec_rejects_bad_shapes() {
        assert_eq!(compile_exec(&[], 0), Err(ExecError::Empty));
        let src = ExecNode::source("s", base());
        assert_eq!(
            compile_exec(std::slice::from_ref(&src), 1),
            Err(ExecError::BadOutput(1))
        );
        let bad_rate = ExecNode::source("s", Rate { num: 0, den: 1 });
        assert_eq!(
            compile_exec(&[bad_rate], 0),
            Err(ExecError::BadRate { node: 0 })
        );
        let bad_src = ExecNode {
            inputs: vec![1],
            ..src.clone()
        };
        assert_eq!(
            compile_exec(&[bad_src, src.clone()], 0),
            Err(ExecError::BadArity { node: 0 })
        );
        let gain_bad = ExecNode::gain("g", base(), 0, ONE + 1);
        assert_eq!(
            compile_exec(&[src.clone(), gain_bad], 1),
            Err(ExecError::GainOutOfRange { node: 1 })
        );
        let empty_mix = ExecNode::mix("m", base(), vec![]);
        assert_eq!(
            compile_exec(&[empty_mix], 0),
            Err(ExecError::BadArity { node: 0 })
        );
        let cyc = vec![
            ExecNode::mix("a", base(), vec![1]),
            ExecNode::mix("b", base(), vec![0]),
        ];
        assert_eq!(compile_exec(&cyc, 0), Err(ExecError::Cycle));
    }

    #[test]
    fn fan_in_over_max_voices_is_rejected() {
        let mut nodes = vec![ExecNode::source("s", base())];
        nodes.push(ExecNode::mix("bus", base(), vec![0; MAX_VOICES + 1]));
        assert_eq!(
            compile_exec(&nodes, 1),
            Err(ExecError::TooManyInputs {
                node: 1,
                count: MAX_VOICES + 1
            })
        );
    }

    #[test]
    fn executor_pdc_aligns_parallel_paths_and_applies_latency() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("fast", base(), 0, ONE).with_latency(0),
            ExecNode::gain("slow", base(), 0, ONE).with_latency(2),
            ExecNode::mix("mix", base(), vec![1, 2]),
        ];
        let mut ex = Executor::prepare(&nodes, 3, 16).unwrap();
        let s = [100, 200, 300, 400, 500, 600];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(6, &[&s], &mut out).unwrap();
        assert_eq!(&out[..n], &[0, 0, 200, 400, 600, 800]);
        assert_eq!(ex.compiled().total_latency_base, 2);
    }

    #[test]
    fn executor_upsampling_from_half_rate_uses_previous_sample() {
        // source at 1/2, master at 1/1: output holds each source sample for 2 base samples.
        let nodes = vec![
            ExecNode::source("s", Rate::new(1, 2).unwrap()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::ZeroOrderHold).unwrap();
        let s = [10, 20, 30, 40];
        let mut got = Vec::new();
        let mut out = vec![0; ex.max_output_block()];
        for _ in 0..8 {
            let n = ex.process_block(1, &[&s], &mut out).unwrap();
            got.extend_from_slice(&out[..n]);
        }
        assert_eq!(got, vec![10, 10, 20, 20, 30, 30, 40, 40]);
    }

    #[test]
    fn executor_downsampling_takes_even_source_samples() {
        // source at base, master at 1/2: take source samples at positions 0, 2, 4, ...
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(1, 2).unwrap(), 0, ONE),
        ];
        let mut ex =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::ZeroOrderHold).unwrap();
        let s = [10, 20, 30, 40, 50, 60];
        let mut got = Vec::new();
        let mut out = vec![0; ex.max_output_block()];
        for _ in 0..6 {
            let n = ex.process_block(1, &[&s], &mut out).unwrap();
            got.extend_from_slice(&out[..n]);
        }
        assert_eq!(got, vec![10, 30, 50]);
    }

    #[test]
    fn executor_block_partitioning_telescopes_for_multirate_master() {
        // 3/2 master rate: block lengths alternate/round via ceil partition; concatenation must match.
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(3, 2).unwrap(), 0, ONE),
        ];
        let s: Vec<i32> = (1..=24).map(|x| x * 7).collect();
        let total_base = 16usize;

        let mut chunked = Vec::new();
        {
            let mut ex = Executor::prepare(&nodes, 1, 1).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            for _ in 0..total_base {
                let n = ex.process_block(1, &[&s], &mut out).unwrap();
                chunked.extend_from_slice(&out[..n]);
            }
        }
        let mut whole = Vec::new();
        {
            let mut ex = Executor::prepare(&nodes, 1, total_base).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(total_base, &[&s], &mut out).unwrap();
            whole.extend_from_slice(&out[..n]);
        }
        assert_eq!(chunked, whole);
        assert_eq!(chunked.len(), 24);
    }

    #[test]
    fn executor_pdc_aligns_paths_from_different_rates() {
        // s0: rate 1/2, s1: rate 2/1 with latency 1 (0.5 base -> ceil 1 at mix rate 1/1).
        let nodes = vec![
            ExecNode::source("s0", Rate::new(1, 2).unwrap()),
            ExecNode::source("s1", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let mut ex =
            Executor::prepare_with_resampling(&nodes, 2, 4, ResampleMode::ZeroOrderHold).unwrap();
        assert_eq!(ex.compiled().pad[2], vec![1, 0]);
        let s0 = [100, 200, 300, 400];
        let s1: Vec<i32> = (1..=16).collect();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&s0, &s1], &mut out).unwrap();
        assert_eq!(&out[..n], &[0, 102, 104, 206]);
    }

    #[test]
    fn executor_gain_and_mix_numerics_match_mix_into() {
        let nodes = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::gain("ga", base(), 0, ONE / 2),
            ExecNode::gain("gb", base(), 1, -ONE / 4),
            ExecNode::mix("bus", base(), vec![2, 3]),
        ];
        let mut ex = Executor::prepare(&nodes, 4, 8).unwrap();
        let a = [ONE / 2, -ONE / 2, ONE, 0];
        let b = [ONE, ONE / 2, -ONE, 0];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&a, &b], &mut out).unwrap();
        let ca = Contribution {
            id: 0,
            gain: ONE / 2,
            samples: &a,
        };
        let cb = Contribution {
            id: 1,
            gain: -ONE / 4,
            samples: &b,
        };
        let mut expect = vec![0; 4];
        mix_into(&[ca, cb], &mut expect).unwrap();
        assert_eq!(&out[..n], &expect[..]);
    }

    #[test]
    fn executor_rejects_oversized_preallocation_requests() {
        let base_rate = Rate::BASE;
        let src = [ExecNode::source("s", base_rate)];
        assert_eq!(
            Executor::prepare(&src, 0, 0).err(),
            Some(ExecError::InvalidBlockSize)
        );
        assert_eq!(
            Executor::prepare(&src, 0, MAX_BASE_BLOCK + 1).err(),
            Some(ExecError::InvalidBlockSize)
        );
        let huge_rate = [ExecNode::source("s", Rate::new(u32::MAX, 1).unwrap())];
        assert!(matches!(
            Executor::prepare(&huge_rate, 0, 1),
            Err(ExecError::ResourceLimit { node: 0, .. })
        ));
        let huge_latency = [ExecNode::source("s", base_rate).with_latency(u32::MAX)];
        assert!(matches!(
            Executor::prepare(&huge_latency, 0, 4),
            Err(ExecError::ResourceLimit { node: 0, .. })
        ));
        let many = (0..6)
            .map(|i| ExecNode::source(format!("s{i}"), Rate::new(48, 1).unwrap()))
            .collect::<Vec<_>>();
        assert!(matches!(
            Executor::prepare(&many, 0, MAX_BASE_BLOCK),
            Err(ExecError::ResourceLimit { .. })
        ));
    }

    #[test]
    fn fir_resampler_coefficients_are_charged_to_work_budget() {
        let mut nodes = vec![ExecNode::source("s", Rate::BASE)];
        for i in 0..125 {
            nodes.push(ExecNode::mix(format!("bus{i}"), Rate::BASE, vec![0]));
        }
        nodes.push(ExecNode::mix(
            "fir",
            Rate::new(2047, 1_000_000).unwrap(),
            vec![0],
        ));
        let master = nodes.len() - 1;
        assert!(matches!(
            Executor::prepare_with_resampling(
                &nodes,
                master,
                MAX_BASE_BLOCK,
                ResampleMode::PolyphaseFir
            ),
            Err(ExecError::ResourceLimit { .. })
        ));
        // 单个重采样器仍在预算内，且编译期计划不再分配系数表。
        let pair = [
            ExecNode::source("s", Rate::BASE),
            ExecNode::mix("fir", Rate::new(2047, 1_000_000).unwrap(), vec![0]),
        ];
        assert!(Executor::prepare_with_resampling(
            &pair,
            1,
            MAX_BASE_BLOCK,
            ResampleMode::PolyphaseFir
        )
        .is_ok());
    }

    #[test]
    fn executor_validates_before_mutating_state() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 4).unwrap();
        let bad = [10, ONE + 1, 30, 40];
        let mut out = vec![0; ex.max_output_block()];
        assert_eq!(
            ex.process_block(4, &[&bad], &mut out),
            Err(ExecError::SourceOutOfRange { node: 0 })
        );
        assert_eq!(ex.base_pos(), 0);
        assert_eq!(
            ex.process_block(1, &[&bad, &bad], &mut out),
            Err(ExecError::SourceCount {
                expected: 1,
                got: 2
            })
        );
        assert_eq!(
            ex.process_block(5, &[&bad], &mut out),
            Err(ExecError::BlockTooLarge { max: 4, got: 5 })
        );
        let mut tiny = [];
        assert_eq!(
            ex.process_block(1, &[&[10, 20]], &mut tiny),
            Err(ExecError::OutputTooSmall { needed: 1, got: 0 })
        );
        assert_eq!(ex.base_pos(), 0);
        assert!(ex.starts.iter().all(|&v| v == 0));
        assert!(ex.lens.iter().all(|&v| v == 0));
        assert!(ex.pending.iter().all(Option::is_none));
        let good = [10, 20, 30, 40];
        let n = ex.process_block(4, &[&good], &mut out).unwrap();
        assert_eq!(&out[..n], &good[..]);
    }

    #[test]
    fn executor_short_source_is_zero_filled() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 8).unwrap();
        let s = [10, 20];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&s], &mut out).unwrap();
        assert_eq!(&out[..n], &[10, 20, 0, 0]);
    }

    #[test]
    fn compile_fir_adds_edge_latency_to_arrival_and_pad() {
        let nodes = vec![
            ExecNode::source("half", Rate::new(1, 2).unwrap()),
            ExecNode::source("double", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let zoh = compile_exec_with_resampling(&nodes, 2, ResampleMode::ZeroOrderHold).unwrap();
        assert_eq!(zoh.arrival, vec![0, 1, 1]);
        assert_eq!(zoh.pad[2], vec![1, 0]);
        assert_eq!(zoh.total_latency_base, 1);

        let fir = compile_exec_with_resampling(&nodes, 2, ResampleMode::PolyphaseFir).unwrap();
        // 1/2 -> 1/1: up/down = 2/1, half = 16, delay = 32.
        // 2/1 -> 1/1: latency 1 -> ceil(1/2) = 1; up/down = 1/2, half = 32, delay = 16.
        assert_eq!(fir.arrival, vec![0, 1, 32]);
        assert_eq!(fir.pad[2], vec![0, 15]);
        assert_eq!(fir.total_latency_base, 32);
    }

    #[test]
    fn default_edge_mode_is_polyphase_fir_and_zoh_stays_explicit() {
        let nodes = vec![
            ExecNode::source("half", Rate::new(1, 2).unwrap()),
            ExecNode::source("double", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let default = compile_exec(&nodes, 2).unwrap();
        let fir = compile_exec_with_resampling(&nodes, 2, ResampleMode::PolyphaseFir).unwrap();
        assert_eq!(default, fir);
        assert_eq!(default.total_latency_base, 32);

        let ex = Executor::prepare(&nodes, 2, 4).unwrap();
        assert_eq!(ex.resample_mode(), ResampleMode::PolyphaseFir);
        let zoh =
            Executor::prepare_with_resampling(&nodes, 2, 4, ResampleMode::ZeroOrderHold).unwrap();
        assert_eq!(zoh.resample_mode(), ResampleMode::ZeroOrderHold);
        assert_eq!(zoh.compiled().total_latency_base, 1);

        // 同速率图两种模式编译结果完全一致（无重采样器）。
        let same = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE / 2),
        ];
        assert_eq!(
            compile_exec(&same, 1).unwrap(),
            compile_exec_with_resampling(&same, 1, ResampleMode::ZeroOrderHold).unwrap()
        );
    }

    #[test]
    fn fir_edge_matches_standalone_resampler_with_latency_shift() {
        let cases = [
            (Rate::new(2, 1).unwrap(), 32usize),
            (Rate::new(1, 2).unwrap(), 16usize),
            (Rate::new(3, 2).unwrap(), 24usize),
        ];
        let src: Vec<i32> = (0..100).map(|i| ((i * 37) % 2001) - 1000).collect();
        for (dst_rate, expected_delay) in cases {
            let up = dst_rate.num;
            let down = dst_rate.den;
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::gain("g", dst_rate, 0, ONE),
            ];
            let mut ex =
                Executor::prepare_with_resampling(&nodes, 1, 100, ResampleMode::PolyphaseFir)
                    .unwrap();
            assert_eq!(ex.resample_mode(), ResampleMode::PolyphaseFir);
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(100, &[&src], &mut out).unwrap();
            let master_len = (100u128 * u128::from(up)).div_ceil(u128::from(down)) as usize;
            assert_eq!(n, master_len, "rate {up}/{down}");

            let mut rs = Resampler::new(up, down).unwrap();
            let delay = (rs.latency_input_samples() as u128 * u128::from(up))
                .div_ceil(u128::from(down)) as usize;
            assert_eq!(delay, expected_delay, "rate {up}/{down}");
            let cap = rs.output_capacity(src.len()).unwrap();
            let mut y = vec![0; cap];
            let m = rs.process_into(&src, &mut y).unwrap();
            assert_eq!(m, cap);
            let mut expect = vec![0; master_len];
            let available = master_len.saturating_sub(delay).min(m);
            expect[delay..delay + available].copy_from_slice(&y[..available]);
            assert_eq!(&out[..n], &expect[..], "rate {up}/{down}");
        }
    }

    #[test]
    fn fir_edge_supports_max_phase_upsampling() {
        let src: Vec<i32> = (0..17).map(|i| (i * 11) - 90).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(2048, 1).unwrap(), 0, ONE),
        ];
        let mut ex =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        for _ in 0..src.len() {
            let n = ex.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), 17 * 2048);
        let mut rs = Resampler::new(2048, 1).unwrap();
        assert_eq!(rs.latency_input_samples(), 16);
        let cap = rs.output_capacity(src.len()).unwrap();
        assert_eq!(cap, 2048);
        let mut y = vec![0; cap];
        assert_eq!(rs.process_into(&src, &mut y).unwrap(), cap);
        let delay = 16 * 2048;
        assert!(got[..delay].iter().all(|&x| x == 0));
        assert_eq!(&got[delay..], &y[..]);
    }

    #[test]
    fn fir_executor_chunking_matches_whole_block() {
        let src: Vec<i32> = (0..96).map(|i| ((i * 53) % 2001) - 1000).collect();
        for dst_rate in [
            Rate::new(2, 1).unwrap(),
            Rate::new(1, 2).unwrap(),
            Rate::new(3, 2).unwrap(),
            Rate::new(2, 3).unwrap(),
        ] {
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::gain("g", dst_rate, 0, ONE),
            ];
            let mut whole =
                Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                    .unwrap();
            let mut whole_out = vec![0; whole.max_output_block()];
            let wn = whole
                .process_block(src.len(), &[&src], &mut whole_out)
                .unwrap();

            let mut chunked =
                Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir)
                    .unwrap();
            let mut got = Vec::new();
            let mut buf = vec![0; chunked.max_output_block()];
            for _ in 0..src.len() {
                let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
                got.extend_from_slice(&buf[..n]);
            }
            assert_eq!(
                got,
                &whole_out[..wn],
                "rate {}/{}",
                dst_rate.num,
                dst_rate.den
            );
        }
    }

    #[test]
    fn fir_mode_same_rate_edge_stays_identity() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let compiled = compile_exec_with_resampling(&nodes, 1, ResampleMode::PolyphaseFir).unwrap();
        assert_eq!(compiled.total_latency_base, 0);
        assert_eq!(compiled.pad[1], vec![0]);
        let mut ex =
            Executor::prepare_with_resampling(&nodes, 1, 4, ResampleMode::PolyphaseFir).unwrap();
        assert_eq!(ex.compiled(), &compiled);
        let s = [10, -20, 30, -40];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&s], &mut out).unwrap();
        assert_eq!(&out[..n], &s);
    }

    #[test]
    fn fir_mode_rejects_unsupported_ratio() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(4097, 1).unwrap(), 0, ONE),
        ];
        assert_eq!(
            compile_exec_with_resampling(&nodes, 1, ResampleMode::PolyphaseFir),
            Err(ExecError::Resample {
                node: 1,
                input: 0,
                error: ResampleError::RatioTooLarge { up: 4097, down: 1 },
            })
        );
        assert_eq!(
            Executor::prepare_with_resampling(&nodes, 1, 4, ResampleMode::PolyphaseFir)
                .err()
                .unwrap(),
            ExecError::Resample {
                node: 1,
                input: 0,
                error: ResampleError::RatioTooLarge { up: 4097, down: 1 },
            }
        );
        // 零阶保持不构造 FIR，仍可编译；默认（多相 FIR）应拒绝该比例。
        assert!(compile_exec(&nodes, 1).is_err());
        assert!(compile_exec_with_resampling(&nodes, 1, ResampleMode::ZeroOrderHold).is_ok());
    }

    #[test]
    fn fir_pdc_pads_parallel_paths_to_same_arrival() {
        let src: Vec<i32> = (0..64).map(|i| ((i * 41) % 401) - 200).collect();
        let fast_rate = Rate::new(2, 1).unwrap();
        let solo_nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("slow", fast_rate, 0, ONE).with_latency(5),
        ];
        let mut solo = Executor::prepare_with_resampling(
            &solo_nodes,
            1,
            src.len(),
            ResampleMode::PolyphaseFir,
        )
        .unwrap();
        let mut solo_out = vec![0; solo.max_output_block()];
        let solo_n = solo
            .process_block(src.len(), &[&src], &mut solo_out)
            .unwrap();

        let parallel_nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("fast", fast_rate, 0, ONE),
            ExecNode::gain("slow", fast_rate, 0, ONE).with_latency(5),
            ExecNode::mix("mix", fast_rate, vec![1, 2]),
        ];
        let parallel_compiled =
            compile_exec_with_resampling(&parallel_nodes, 3, ResampleMode::PolyphaseFir).unwrap();
        assert_eq!(parallel_compiled.pad[3], vec![5, 0]);
        let mut parallel = Executor::prepare_with_resampling(
            &parallel_nodes,
            3,
            src.len(),
            ResampleMode::PolyphaseFir,
        )
        .unwrap();
        let mut parallel_out = vec![0; parallel.max_output_block()];
        let parallel_n = parallel
            .process_block(src.len(), &[&src], &mut parallel_out)
            .unwrap();
        assert_eq!(parallel_n, solo_n);
        for (a, &b) in parallel_out[..parallel_n].iter().zip(&solo_out[..solo_n]) {
            let expect = (2i64 * i64::from(b)).clamp(i64::from(-ONE), i64::from(ONE)) as i32;
            assert_eq!(*a, expect);
        }
    }

    fn direct_fir(taps: &[i32], xs: &[i32]) -> Vec<i32> {
        let mut out = Vec::with_capacity(xs.len());
        for n in 0..xs.len() {
            let mut acc = 0i128;
            for (k, &tap) in taps.iter().enumerate() {
                if k <= n {
                    acc += i128::from(tap) * i128::from(xs[n - k]);
                }
            }
            let rounded = (acc + (1i128 << 29)) >> 30;
            out.push(rounded.clamp(-i128::from(ONE), i128::from(ONE)) as i32);
        }
        out
    }

    #[test]
    fn fir_node_validates_taps_and_inherent_latency() {
        let src = ExecNode::source("s", base());
        for taps in [vec![], vec![ONE, 0], vec![0; MAX_FIR_TAPS + 2]] {
            let node = ExecNode::fir("f", base(), 0, taps);
            assert_eq!(
                compile_exec(&[src.clone(), node], 1),
                Err(ExecError::InvalidFirTaps { node: 1 })
            );
        }
        let bad_tap = ExecNode::fir("f", base(), 0, vec![0, ONE + 1, 0]);
        assert_eq!(
            compile_exec(&[src.clone(), bad_tap], 1),
            Err(ExecError::FirTapOutOfRange { node: 1 })
        );
        let wrong_latency = ExecNode::fir("f", base(), 0, vec![0, ONE, 0]).with_latency(0);
        assert_eq!(
            compile_exec(&[src.clone(), wrong_latency], 1),
            Err(ExecError::FirLatencyMismatch {
                node: 1,
                expected: 1,
                got: 0
            })
        );
        let mut stray = src.clone();
        stray.taps = vec![ONE];
        assert_eq!(
            compile_exec(&[stray], 0),
            Err(ExecError::InvalidFirTaps { node: 0 })
        );
        let one_tap = ExecNode::fir("f", base(), 0, vec![ONE]);
        assert_eq!(one_tap.latency, 0);
        assert!(compile_exec(&[src.clone(), one_tap], 1).is_ok());
        let max_taps = ExecNode::fir("f", base(), 0, vec![0; MAX_FIR_TAPS]);
        assert_eq!(max_taps.latency, 128);
        assert!(compile_exec(&[src, max_taps], 1).is_ok());
    }

    #[test]
    fn fir_node_matches_direct_convolution_and_inherent_delay() {
        let taps = vec![ONE / 8, ONE / 4, ONE / 4, ONE / 4, ONE / 8];
        let xs: Vec<i32> = (0..37).map(|i| ((i * 97) % 801) - 400).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::fir("f", base(), 0, taps.clone()),
        ];
        let compiled = compile_exec(&nodes, 1).unwrap();
        assert_eq!(compiled.arrival, vec![0, 2]);
        assert_eq!(compiled.total_latency_base, 2);
        assert_eq!(compiled.pad[1], vec![0]);
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &direct_fir(&taps, &xs)[..]);

        // 1-tap FIR 是零延迟 Q31 增益（四舍五入 + 削波）。
        let one = vec![
            ExecNode::source("s", base()),
            ExecNode::fir("f", base(), 0, vec![ONE]),
        ];
        let mut ex = Executor::prepare(&one, 1, 4).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(4, &[&[10, -20, 30, -40]], &mut out)
            .unwrap();
        assert_eq!(&out[..n], &[10, -20, 30, -40]);
    }

    #[test]
    fn fir_node_inherent_latency_enters_pdc_without_double_delay() {
        // 5-tap centered identity (center tap at k=2): y[n] = x[n-2].
        let taps = vec![0, 0, ONE, 0, 0];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("dry", base(), 0, ONE),
            ExecNode::fir("delayed", base(), 0, taps),
            ExecNode::mix("bus", base(), vec![1, 2]),
        ];
        let compiled = compile_exec(&nodes, 3).unwrap();
        assert_eq!(compiled.arrival, vec![0, 0, 2, 2]);
        assert_eq!(compiled.pad[3], vec![2, 0]);
        assert_eq!(compiled.total_latency_base, 2);
        let mut ex = Executor::prepare(&nodes, 3, 6).unwrap();
        let s = [100, 200, 300, 400, 500, 600];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(6, &[&s], &mut out).unwrap();
        // dry path is padded by 2, FIR path is already delayed 2 by convolution; no extra delay.
        assert_eq!(&out[..n], &[0, 0, 200, 400, 600, 800]);
    }

    #[test]
    fn fir_node_chunking_matches_whole_block_across_empty_chunks() {
        let taps = vec![
            ONE / 16,
            -ONE / 8,
            ONE / 4,
            ONE / 2,
            ONE / 4,
            -ONE / 8,
            ONE / 16,
        ];
        let xs: Vec<i32> = (0..89).map(|i| ((i * 53) % 1001) - 500).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::fir("f", base(), 0, taps.clone()),
        ];
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        let expect = direct_fir(&taps, &xs);
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 7).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 3, 0, 5, 2, 7, 1, 0, 4];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let want = sizes[idx % sizes.len()];
            idx += 1;
            let len = want.min(xs.len() - pos);
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);
    }

    #[test]
    fn fir_node_works_after_polyphase_resampling_edge() {
        let taps = vec![ONE / 4, ONE / 2, ONE / 4];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::fir("f", Rate::new(3, 2).unwrap(), 0, taps),
        ];
        let xs: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, xs.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..xs.len() {
            let n = chunked.process_block(1, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        // 边重采样延迟 24 个 3/2 域样本 + FIR 固有延迟 1，换算到基准域 ceil(25 / 1.5) = 17。
        assert_eq!(chunked.compiled().total_latency_base, 17);
    }

    fn direct_biquad(c: &BiquadCoeffs, xs: &[i32]) -> Vec<i32> {
        let mut s1 = 0i128;
        let mut s2 = 0i128;
        let one = i128::from(ONE);
        let half = 1i128 << 29;
        let mut out = Vec::with_capacity(xs.len());
        for &x in xs {
            let x = i128::from(x);
            let y = ((i128::from(c.b0) * x + s1 * one + half) >> 30).clamp(-one, one);
            let n1 = ((i128::from(c.b1) * x - i128::from(c.a1) * y + s2 * one + half) >> 30)
                .clamp(-one, one);
            let n2 = ((i128::from(c.b2) * x - i128::from(c.a2) * y + half) >> 30).clamp(-one, one);
            s1 = n1;
            s2 = n2;
            out.push(y as i32);
        }
        out
    }

    #[test]
    fn biquad_node_validates_coefficients_and_shape() {
        let src = ExecNode::source("s", base());
        let zero = BiquadCoeffs::new(0, 0, 0, 0, 0);
        let max = BIQUAD_COEF_MAX;

        let mut stray = src.clone();
        stray.biquad = Some(zero);
        assert_eq!(
            compile_exec(&[stray], 0),
            Err(ExecError::InvalidBiquad { node: 0 })
        );

        let mut missing = ExecNode::biquad("b", base(), 0, zero);
        missing.biquad = None;
        assert_eq!(
            compile_exec(&[src.clone(), missing], 1),
            Err(ExecError::InvalidBiquad { node: 1 })
        );

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::biquad("b", base(), 0, zero)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let bad_shapes = [
            BiquadCoeffs::new(max + 1, 0, 0, 0, 0),
            BiquadCoeffs::new(0, -max - 1, 0, 0, 0),
            BiquadCoeffs::new(0, 0, max + 1, 0, 0),
            BiquadCoeffs::new(0, 0, 0, -max - 1, 0),
            BiquadCoeffs::new(0, 0, 0, 0, max + 1),
        ];
        for coeffs in bad_shapes {
            assert_eq!(
                compile_exec(&[src.clone(), ExecNode::biquad("b", base(), 0, coeffs)], 1),
                Err(ExecError::BiquadCoefOutOfRange { node: 1 })
            );
        }

        let boundary = BiquadCoeffs::new(max, -max, max, -max, max);
        let nodes = vec![src, ExecNode::biquad("b", base(), 0, boundary)];
        let compiled = compile_exec(&nodes, 1).unwrap();
        assert_eq!(compiled.total_latency_base, 0);
        assert_eq!(compiled.pad[1], vec![0]);
    }

    #[test]
    fn biquad_node_identity_and_one_pole_impulse() {
        let identity = BiquadCoeffs::new(i64::from(ONE), 0, 0, 0, 0);
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 1001) - 500).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", base(), 0, identity),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &xs[..]);
        assert_eq!(direct_biquad(&identity, &xs), xs);

        // y[n] = x[n] + 0.5*y[n-1]：单位脉冲响应为 1, 1/2, 1/4, ...
        let one_pole = BiquadCoeffs::new(i64::from(ONE), 0, 0, -i64::from(ONE / 2), 0);
        let impulse = [ONE, 0, 0, 0, 0, 0];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", base(), 0, one_pole),
        ];
        let mut ex = Executor::prepare(&nodes, 1, impulse.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(impulse.len(), &[&impulse], &mut out)
            .unwrap();
        assert_eq!(
            &out[..n],
            &[ONE, ONE / 2, ONE / 4, ONE / 8, ONE / 16, ONE / 32]
        );
        assert_eq!(&out[..n], &direct_biquad(&one_pole, &impulse)[..]);
    }

    #[test]
    fn biquad_node_saturates_and_stays_bounded_for_extreme_feedback() {
        let max = BIQUAD_COEF_MAX;
        let unstable = BiquadCoeffs::new(max, max, max, -max, -max);
        let xs: Vec<i32> = (0..512)
            .map(|i| if i % 3 == 0 { -ONE } else { ONE })
            .collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", base(), 0, unstable),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &direct_biquad(&unstable, &xs)[..]);
        assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        assert!(out[..n].contains(&ONE));
        assert!(out[..n].contains(&-ONE));

        // 确定性伪随机系数（含不稳定极点）与输入：逐样本对拍参考实现且输出有界。
        let mut seed = 0x0b19a7du64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let sample_span = 2 * (ONE as u32) + 1;
        for _ in 0..12 {
            let mut coeff = || i64::from(lcg()) - max;
            let c = BiquadCoeffs::new(coeff(), coeff(), coeff(), coeff(), coeff());
            let xs: Vec<i32> = (0..96)
                .map(|_| (lcg() % sample_span) as i32 - ONE)
                .collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::biquad("b", base(), 0, c),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_biquad(&c, &xs)[..]);
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn biquad_node_chunking_latency_and_polyphase_edge() {
        let c = BiquadCoeffs::new(
            i64::from(ONE / 2),
            i64::from(ONE / 4),
            i64::from(ONE / 8),
            -i64::from(ONE / 3),
            i64::from(ONE / 16),
        );
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", base(), 0, c),
        ];
        let expect = direct_biquad(&c, &xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（双二阶本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", base(), 0, c).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接双二阶：整块与逐块一致；边延迟 ceil(24 / 1.5) = 16。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::biquad("b", Rate::new(3, 2).unwrap(), 0, c),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_onepole(k: i32, xs: &[i32]) -> Vec<i32> {
        let one = i128::from(ONE);
        let half = 1i128 << 29;
        let k128 = i128::from(k);
        let mut y = 0i128;
        xs.iter()
            .map(|&x| {
                y = ((k128 * i128::from(x) + (one - k128) * y + half) >> 30).clamp(-one, one);
                y as i32
            })
            .collect()
    }

    #[test]
    fn onepole_node_validates_coefficient_and_shape() {
        let src = ExecNode::source("s", base());

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::onepole("p", base(), 0, ONE / 2)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        for bad in [-1, ONE + 1, i32::MIN, i32::MAX] {
            assert_eq!(
                compile_exec(&[src.clone(), ExecNode::onepole("p", base(), 0, bad)], 1),
                Err(ExecError::OnePoleCoefOutOfRange { node: 1 })
            );
        }

        for k in [0, 1, ONE / 2, ONE] {
            let nodes = vec![src.clone(), ExecNode::onepole("p", base(), 0, k)];
            let compiled = compile_exec(&nodes, 1).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[1], vec![0]);
        }
    }

    #[test]
    fn onepole_node_identity_hold_and_impulse_response() {
        // k = ONE：值域内恒等直通。
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 2001) - 1000).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &xs[..]);
        assert_eq!(direct_onepole(ONE, &xs), xs);

        // k = 0：保持上一输出；零初态下对任意输入保持静音。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", base(), 0, 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert!(out[..n].iter().all(|&v| v == 0));
        assert_eq!(direct_onepole(0, &xs), vec![0; xs.len()]);

        // k = ONE/2：单位脉冲响应为 1/2, 1/4, 1/8, ...（指数衰减）。
        let impulse = [ONE, 0, 0, 0, 0, 0];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", base(), 0, ONE / 2),
        ];
        let mut ex = Executor::prepare(&nodes, 1, impulse.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(impulse.len(), &[&impulse], &mut out)
            .unwrap();
        assert_eq!(
            &out[..n],
            &[ONE / 2, ONE / 4, ONE / 8, ONE / 16, ONE / 32, ONE / 64]
        );
        assert_eq!(&out[..n], &direct_onepole(ONE / 2, &impulse)[..]);
    }

    #[test]
    fn onepole_node_matches_reference_and_stays_bounded() {
        let mut seed = 0x0e1e_7a1bu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let sample_span = 2 * (ONE as u32) + 1;
        for case in 0..16 {
            let k = match case {
                0 => 0,
                1 => ONE,
                2 => ONE / 2,
                _ => (lcg() % (ONE as u32 + 1)) as i32,
            };
            let xs: Vec<i32> = (0..96)
                .map(|_| (lcg() % sample_span) as i32 - ONE)
                .collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::onepole("p", base(), 0, k),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_onepole(k, &xs)[..]);
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }

        // 常值输入从相同初值的状态出发是不动点：先喂到稳定后再喂同值，输出不变。
        let k = ONE / 3;
        let c = ONE / 4;
        let xs = vec![c; 64];
        let expect = direct_onepole(k, &xs);
        let mut ex = Executor::prepare(
            &[
                ExecNode::source("s", base()),
                ExecNode::onepole("p", base(), 0, k),
            ],
            1,
            xs.len(),
        )
        .unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &expect[..]);
        // 收敛到常值附近：末样本与常值之差不大于 1。
        assert!((out[n - 1] - c).abs() <= 1);
    }

    #[test]
    fn onepole_node_chunking_latency_and_polyphase_edge() {
        let k = ONE / 3;
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", base(), 0, k),
        ];
        let expect = direct_onepole(k, &xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（单极点本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", base(), 0, k).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接单极点：整块与逐块一致；边延迟 ceil(24 / 1.5) = 16。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::onepole("p", Rate::new(3, 2).unwrap(), 0, k),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_mul(a: &[i32], b: &[i32]) -> Vec<i32> {
        let one = i128::from(ONE);
        let half = 1i128 << 29;
        a.iter()
            .zip(b)
            .map(|(&x, &y)| ((i128::from(x) * i128::from(y) + half) >> 30).clamp(-one, one) as i32)
            .collect()
    }

    #[test]
    fn mul_node_validates_shape() {
        let src = ExecNode::source("s", base());
        for bad_inputs in [Vec::new(), vec![0], vec![0, 0, 0]] {
            let node = ExecNode {
                inputs: bad_inputs,
                ..ExecNode::mul("m", base(), 0, 0)
            };
            assert_eq!(
                compile_exec(&[src.clone(), node], 1),
                Err(ExecError::BadArity { node: 1 })
            );
        }
        let nodes = vec![src.clone(), ExecNode::mul("m", base(), 0, 0)];
        let compiled = compile_exec(&nodes, 1).unwrap();
        assert_eq!(compiled.total_latency_base, 0);
        assert_eq!(compiled.pad[1], vec![0, 0]);
    }

    #[test]
    fn mul_node_boundaries_and_symmetry() {
        let one = ONE;
        let half = ONE / 2;
        let a = vec![
            one,
            one,
            -one,
            -one,
            0,
            half,
            -half,
            one / 3,
            123_456_789,
            -123_456_789,
        ];
        let b = vec![
            one,
            -one,
            -one,
            one,
            one,
            half,
            half,
            -one,
            987_654_321,
            -987_654_321,
        ];
        let expect = direct_mul(&a, &b);
        // 关键边界：ONE*ONE=ONE，ONE*(-ONE)=-ONE，(-ONE)^2=ONE，0*x=0，HALF*HALF=ONE/4。
        assert_eq!(expect[0], one);
        assert_eq!(expect[1], -one);
        assert_eq!(expect[2], one);
        assert_eq!(expect[4], 0);
        assert_eq!(expect[5], one / 4);

        let nodes = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::mul("m", base(), 0, 1),
        ];
        let mut ex = Executor::prepare(&nodes, 2, a.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(a.len(), &[&a, &b], &mut out).unwrap();
        assert_eq!(&out[..n], &expect[..]);
        assert!(out[..n].iter().all(|&v| (-one..=one).contains(&v)));

        // 交换两个输入（含接线顺序互换）结果相同：乘法交换律。
        let swapped = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::mul("m", base(), 1, 0),
        ];
        let mut ex = Executor::prepare(&swapped, 2, b.len()).unwrap();
        let mut out2 = vec![0; ex.max_output_block()];
        let n2 = ex.process_block(b.len(), &[&a, &b], &mut out2).unwrap();
        assert_eq!(&out2[..n2], &expect[..]);
    }

    #[test]
    fn mul_node_matches_reference_and_stays_bounded() {
        let mut seed = 0x0e1e_7a1bu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        for case in 0..16 {
            let xs: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let ys: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let expect = direct_mul(&xs, &ys);
            let nodes = vec![
                ExecNode::source("a", base()),
                ExecNode::source("b", base()),
                ExecNode::mul("m", base(), 0, 1),
            ];
            let mut ex = Executor::prepare(&nodes, 2, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs, &ys], &mut out).unwrap();
            assert_eq!(&out[..n], &expect[..], "mul case {case}");
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn mul_node_chunking_latency_and_polyphase_edge() {
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let ys: Vec<i32> = (0..73).map(|i| ((i * 67) % 1701) - 850).collect();
        let nodes = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::mul("m", base(), 0, 1),
        ];
        let expect = direct_mul(&xs, &ys);
        let mut whole = Executor::prepare(&nodes, 2, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs, &ys], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 2, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex
                .process_block(len, &[&xs[..pos + len], &ys[..pos + len]], &mut buf)
                .unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（乘法本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::mul("m", base(), 0, 1).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 2, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(8, &[&xs[..8], &ys[..8]], &mut out)
            .unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边（1/1 -> 3/2）后接乘法：整块与逐块一致；边延迟 16 基准样本。
        let src_a: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let src_b: Vec<i32> = (0..48).map(|i| ((i * 53) % 701) - 350).collect();
        let nodes = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", Rate::new(3, 2).unwrap()),
            ExecNode::mul("m", Rate::new(3, 2).unwrap(), 0, 1),
        ];
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 2, src_a.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src_a.len(), &[&src_a, &src_b], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 2, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src_a.len() {
            let n = chunked
                .process_block(1, &[&src_a, &src_b], &mut buf)
                .unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_slew(step: i64, xs: &[i32]) -> Vec<i32> {
        let mut y = 0i64;
        xs.iter()
            .map(|&x| {
                let xi = i64::from(x);
                let delta = xi - y;
                y = if delta > step {
                    y + step
                } else if delta < -step {
                    y - step
                } else {
                    xi
                };
                y = y.clamp(-i64::from(ONE), i64::from(ONE));
                y as i32
            })
            .collect()
    }

    #[test]
    fn slew_node_validates_step_and_shape() {
        let src = ExecNode::source("s", base());
        for bad_inputs in [Vec::new(), vec![0, 0]] {
            let node = ExecNode {
                inputs: bad_inputs,
                ..ExecNode::slew("r", base(), 0, 1)
            };
            assert_eq!(
                compile_exec(&[src.clone(), node], 1),
                Err(ExecError::BadArity { node: 1 })
            );
        }
        for bad in [-1, MAX_SLEW_STEP + 1, i64::MIN, i64::MAX] {
            assert_eq!(
                compile_exec(&[src.clone(), ExecNode::slew("r", base(), 0, bad)], 1),
                Err(ExecError::SlewStepOutOfRange { node: 1 })
            );
        }
        for step in [0, 1, i64::from(ONE), MAX_SLEW_STEP] {
            let nodes = vec![src.clone(), ExecNode::slew("r", base(), 0, step)];
            let compiled = compile_exec(&nodes, 1).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[1], vec![0]);
        }
    }

    #[test]
    fn slew_node_hold_identity_and_ramp_response() {
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 2001) - 1000).collect();

        // step = 0：保持上一输出；零初态下对任意输入保持静音。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", base(), 0, 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert!(out[..n].iter().all(|&v| v == 0));
        assert_eq!(direct_slew(0, &xs), vec![0; xs.len()]);

        // step = MAX_SLEW_STEP：值域内恒等直通。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", base(), 0, MAX_SLEW_STEP),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &xs[..]);
        assert_eq!(direct_slew(MAX_SLEW_STEP, &xs), xs);

        // 固定目标 ONE、step = ONE/4：每步上升 ONE/4，4 步到达并保持。
        let step = i64::from(ONE / 4);
        let ramp = [ONE; 6];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", base(), 0, step),
        ];
        let mut ex = Executor::prepare(&nodes, 1, ramp.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(ramp.len(), &[&ramp], &mut out).unwrap();
        assert_eq!(&out[..n], &[ONE / 4, ONE / 2, ONE - ONE / 4, ONE, ONE, ONE]);
        assert_eq!(&out[..n], &direct_slew(step, &ramp)[..]);
    }

    #[test]
    fn slew_node_matches_reference_and_stays_bounded() {
        let mut seed = 0x51e0_7a1bu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        let max_step = MAX_SLEW_STEP as u64;
        for case in 0..16 {
            let step = match case {
                0 => 0,
                1 => 1,
                2 => i64::from(ONE / 3),
                3 => MAX_SLEW_STEP,
                _ => {
                    let wide = (u64::from(lcg()) << 32) | u64::from(lcg());
                    (wide % (max_step + 1)) as i64
                }
            };
            let xs: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let expect = direct_slew(step, &xs);
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::slew("r", base(), 0, step),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &expect[..], "slew case {case}");
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
            let mut prev = 0i64;
            for &v in &out[..n] {
                let diff = (i64::from(v) - prev).abs();
                assert!(diff <= step, "slew step bound case {case}: {diff} > {step}");
                prev = i64::from(v);
            }
        }
    }

    #[test]
    fn slew_node_chunking_latency_and_polyphase_edge() {
        let step = i64::from(ONE / 3);
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let expect = direct_slew(step, &xs);
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", base(), 0, step),
        ];
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（压摆率限制本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", base(), 0, step).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接压摆率限制：整块与逐块一致；边延迟 16 基准样本。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::slew("r", Rate::new(3, 2).unwrap(), 0, step),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_dcblock(r: i32, xs: &[i32]) -> Vec<i32> {
        let one = i128::from(ONE);
        let half = 1i128 << 29;
        let r128 = i128::from(r);
        let mut x1 = 0i128;
        let mut y1 = 0i128;
        xs.iter()
            .map(|&x| {
                let acc = (i128::from(x) - x1) * one + r128 * y1;
                let y = ((acc + half) >> 30).clamp(-one, one);
                x1 = i128::from(x);
                y1 = y;
                y as i32
            })
            .collect()
    }

    #[test]
    fn dcblock_node_validates_coefficient_and_shape() {
        let src = ExecNode::source("s", base());

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::dcblock("p", base(), 0, ONE / 2)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let two_inputs = ExecNode {
            inputs: vec![0, 0],
            ..ExecNode::dcblock("p", base(), 0, ONE / 2)
        };
        assert_eq!(
            compile_exec(&[src.clone(), two_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        for bad in [-1, ONE + 1, i32::MIN, i32::MAX] {
            assert_eq!(
                compile_exec(&[src.clone(), ExecNode::dcblock("p", base(), 0, bad)], 1),
                Err(ExecError::DcBlockCoefOutOfRange { node: 1 })
            );
        }

        for r in [0, 1, ONE / 2, ONE] {
            let nodes = vec![src.clone(), ExecNode::dcblock("p", base(), 0, r)];
            let compiled = compile_exec(&nodes, 1).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[1], vec![0]);
        }
    }

    #[test]
    fn dcblock_node_identity_difference_and_dc_response() {
        // r = ONE：值域内恒等直通。
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 2001) - 1000).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &xs[..]);
        assert_eq!(direct_dcblock(ONE, &xs), xs);

        // r = 0：饱和一阶差分；零初态下单位脉冲输出 [ONE, -ONE, 0, ...]。
        let impulse = [ONE, 0, 0, 0, 0];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, impulse.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(impulse.len(), &[&impulse], &mut out)
            .unwrap();
        assert_eq!(&out[..n], &[ONE, -ONE, 0, 0, 0]);
        assert_eq!(&out[..n], &direct_dcblock(0, &impulse)[..]);

        // r = 0：常值输入零初态首样本直通，其后恒为 0（差分消去直流）。
        let c = ONE / 2;
        let constant = [c; 6];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, constant.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex
            .process_block(constant.len(), &[&constant], &mut out)
            .unwrap();
        assert_eq!(&out[..n], &[c, 0, 0, 0, 0, 0]);

        // r = ONE/2：常值 c = ONE/2 零初态输出 c, c/2, c/4, ...（指数衰减）。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, ONE / 2),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 6).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(6, &[&constant], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[ONE / 2, ONE / 4, ONE / 8, ONE / 16, ONE / 32, ONE / 64]
        );
        assert_eq!(&out[..n], &direct_dcblock(ONE / 2, &constant)[..]);
    }

    #[test]
    fn dcblock_node_matches_reference_and_stays_bounded() {
        let mut seed = 0xdcb1_0c5bu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let sample_span = 2 * (ONE as u32) + 1;
        for case in 0..16 {
            let r = match case {
                0 => 0,
                1 => ONE,
                2 => ONE / 2,
                _ => (lcg() % (ONE as u32 + 1)) as i32,
            };
            let xs: Vec<i32> = (0..96)
                .map(|_| (lcg() % sample_span) as i32 - ONE)
                .collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::dcblock("p", base(), 0, r),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_dcblock(r, &xs)[..]);
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn dcblock_node_chunking_latency_and_polyphase_edge() {
        let r = ONE / 3;
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, r),
        ];
        let expect = direct_dcblock(r, &xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（隔直高通本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", base(), 0, r).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接隔直高通：整块与逐块一致；边延迟 ceil(24 / 1.5) = 16。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::dcblock("p", Rate::new(3, 2).unwrap(), 0, r),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_clamp(limit: i32, xs: &[i32]) -> Vec<i32> {
        xs.iter()
            .map(|&x| {
                if x > limit {
                    limit
                } else if x < -limit {
                    -limit
                } else {
                    x
                }
            })
            .collect()
    }

    #[test]
    fn clamp_node_validates_limit_and_shape() {
        let src = ExecNode::source("s", base());

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::clamp("c", base(), 0, ONE / 2)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let two_inputs = ExecNode {
            inputs: vec![0, 0],
            ..ExecNode::clamp("c", base(), 0, ONE / 2)
        };
        assert_eq!(
            compile_exec(&[src.clone(), two_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        for bad in [-1, ONE + 1, i32::MIN, i32::MAX] {
            assert_eq!(
                compile_exec(&[src.clone(), ExecNode::clamp("c", base(), 0, bad)], 1),
                Err(ExecError::ClampLimitOutOfRange { node: 1 })
            );
        }

        for limit in [0, 1, ONE / 2, ONE] {
            let nodes = vec![src.clone(), ExecNode::clamp("c", base(), 0, limit)];
            let compiled = compile_exec(&nodes, 1).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[1], vec![0]);
        }
    }

    #[test]
    fn clamp_node_identity_silence_and_symmetry() {
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 2001) - 1000).collect();

        // limit = ONE：值域内恒等直通。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &xs[..]);
        assert_eq!(direct_clamp(ONE, &xs), xs);

        // limit = 0：任意输入恒为静音。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", base(), 0, 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert!(out[..n].iter().all(|&v| v == 0));
        assert_eq!(direct_clamp(0, &xs), vec![0; xs.len()]);

        // limit = ONE/2：超出部分削到 ±limit，内部直通。
        let half = ONE / 2;
        let probe = [ONE, ONE - 1, half, half + 1, 0, -half - 1, -half, -ONE];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", base(), 0, half),
        ];
        let mut ex = Executor::prepare(&nodes, 1, probe.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(probe.len(), &[&probe], &mut out).unwrap();
        assert_eq!(&out[..n], &[half, half, half, half, 0, -half, -half, -half]);
        assert_eq!(&out[..n], &direct_clamp(half, &probe)[..]);

        // 对称性 clamp(-x) = -clamp(x) 与幂等性 clamp(clamp(x)) = clamp(x)。
        let neg: Vec<i32> = xs.iter().map(|&x| -x).collect();
        let clamped = direct_clamp(ONE / 3, &xs);
        let clamped_neg = direct_clamp(ONE / 3, &neg);
        assert!(clamped_neg.iter().zip(&clamped).all(|(&a, &b)| a == -b));
        assert_eq!(direct_clamp(ONE / 3, &clamped), clamped);
    }

    #[test]
    fn clamp_node_matches_reference_and_stays_bounded() {
        let mut seed = 0xc1a0_5eedu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let sample_span = 2 * (ONE as u32) + 1;
        for case in 0..16 {
            let limit = match case {
                0 => 0,
                1 => ONE,
                2 => ONE / 2,
                _ => (lcg() % (ONE as u32 + 1)) as i32,
            };
            let xs: Vec<i32> = (0..96)
                .map(|_| (lcg() % sample_span) as i32 - ONE)
                .collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::clamp("c", base(), 0, limit),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_clamp(limit, &xs)[..]);
            assert!(out[..n].iter().all(|&v| (-limit..=limit).contains(&v)));
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn clamp_node_chunking_latency_and_polyphase_edge() {
        let limit = ONE / 3;
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", base(), 0, limit),
        ];
        let expect = direct_clamp(limit, &xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（硬限幅本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", base(), 0, limit).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接硬限幅：整块与逐块一致；边延迟 ceil(24 / 1.5) = 16。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::clamp("c", Rate::new(3, 2).unwrap(), 0, limit),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_abs(xs: &[i32]) -> Vec<i32> {
        xs.iter().map(|&x| if x < 0 { -x } else { x }).collect()
    }

    #[test]
    fn abs_node_validates_shape() {
        let src = ExecNode::source("s", base());

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::abs("a", base(), 0)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let two_inputs = ExecNode {
            inputs: vec![0, 0],
            ..ExecNode::abs("a", base(), 0)
        };
        assert_eq!(
            compile_exec(&[src.clone(), two_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let nodes = vec![src, ExecNode::abs("a", base(), 0)];
        let compiled = compile_exec(&nodes, 1).unwrap();
        assert_eq!(compiled.total_latency_base, 0);
        assert_eq!(compiled.pad[1], vec![0]);
    }

    #[test]
    fn abs_node_semantics_and_symmetry() {
        let probe = [-ONE, -ONE / 2, -1, 0, 1, ONE / 2, ONE];
        let nodes = vec![ExecNode::source("s", base()), ExecNode::abs("a", base(), 0)];
        let mut ex = Executor::prepare(&nodes, 1, probe.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(probe.len(), &[&probe], &mut out).unwrap();
        assert_eq!(&out[..n], &[ONE, ONE / 2, 1, 0, 1, ONE / 2, ONE]);
        assert_eq!(&out[..n], &direct_abs(&probe)[..]);

        // 对称性 | -x | = |x|、幂等性与输出非负。
        let xs: Vec<i32> = (0..41).map(|i| ((i * 73) % 2001) - 1000).collect();
        let neg: Vec<i32> = xs.iter().map(|&x| -x).collect();
        let abs_xs = direct_abs(&xs);
        assert_eq!(direct_abs(&neg), abs_xs);
        assert_eq!(direct_abs(&abs_xs), abs_xs);
        assert!(abs_xs.iter().all(|&v| (0..=ONE).contains(&v)));
    }

    #[test]
    fn abs_node_matches_reference_and_stays_bounded() {
        let mut seed = 0xab5a_11eeu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let sample_span = 2 * (ONE as u32) + 1;
        for _case in 0..16 {
            let xs: Vec<i32> = (0..96)
                .map(|_| (lcg() % sample_span) as i32 - ONE)
                .collect();
            let nodes = vec![ExecNode::source("s", base()), ExecNode::abs("a", base(), 0)];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_abs(&xs)[..]);
            assert!(out[..n].iter().all(|&v| (0..=ONE).contains(&v)));
        }
    }

    #[test]
    fn abs_node_chunking_latency_and_polyphase_edge() {
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![ExecNode::source("s", base()), ExecNode::abs("a", base(), 0)];
        let expect = direct_abs(&xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        // 声明的 latency 由节点延迟线实现（全波整流本身零固有延迟）。
        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::abs("a", base(), 0).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        // 多相 FIR 重采样边后接全波整流：整块与逐块一致；边延迟 ceil(24 / 1.5) = 16。
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::abs("a", Rate::new(3, 2).unwrap(), 0),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    fn direct_bias(bias: i32, xs: &[i32]) -> Vec<i32> {
        let one = i64::from(ONE);
        xs.iter()
            .map(|&x| (i64::from(x) + i64::from(bias)).clamp(-one, one) as i32)
            .collect()
    }

    #[test]
    fn bias_node_validates_bias_and_shape() {
        let src = ExecNode::source("s", base());

        let no_inputs = ExecNode {
            inputs: Vec::new(),
            ..ExecNode::bias("b", base(), 0, 0)
        };
        assert_eq!(
            compile_exec(&[src.clone(), no_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        let two_inputs = ExecNode {
            inputs: vec![0, 0],
            ..ExecNode::bias("b", base(), 0, 0)
        };
        assert_eq!(
            compile_exec(&[src.clone(), two_inputs], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        for bad in [-ONE - 1, ONE + 1, i32::MIN, i32::MAX] {
            let nodes = vec![src.clone(), ExecNode::bias("b", base(), 0, bad)];
            assert_eq!(
                compile_exec(&nodes, 1),
                Err(ExecError::BiasOutOfRange { node: 1 }),
                "bias {bad}"
            );
        }

        for bias in [-ONE, 0, ONE / 2, ONE] {
            let nodes = vec![src.clone(), ExecNode::bias("b", base(), 0, bias)];
            let compiled = compile_exec(&nodes, 1).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[1], vec![0]);
        }
    }

    #[test]
    fn bias_node_semantics_and_saturation() {
        let probe = [-ONE, -ONE / 2, 0, ONE / 2, ONE];
        let run_probe = |bias: i32, xs: &[i32]| -> Vec<i32> {
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::bias("b", base(), 0, bias),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[xs], &mut out).unwrap();
            out[..n].to_vec()
        };

        assert_eq!(run_probe(0, &probe), probe);
        assert_eq!(
            run_probe(ONE / 4, &probe),
            vec![-3 * (ONE / 4), -ONE / 4, ONE / 4, 3 * (ONE / 4), ONE]
        );
        assert_eq!(run_probe(ONE, &probe), vec![0, ONE / 2, ONE, ONE, ONE]);
        assert_eq!(run_probe(-ONE, &probe), vec![-ONE, -ONE, -ONE, -ONE / 2, 0]);

        // 关于输入单调不降；同时对偏置与输入取负等价于输出取负。
        let xs: Vec<i32> = (-1000..=1000).step_by(50).collect();
        let b = ONE / 3;
        let ys = direct_bias(b, &xs);
        assert!(ys.windows(2).all(|w| w[0] <= w[1]));
        let neg_all = direct_bias(-b, &xs.iter().map(|&x| -x).collect::<Vec<_>>());
        assert_eq!(neg_all, ys.iter().map(|&y| -y).collect::<Vec<_>>());
        assert!(ys.iter().all(|&v| (-ONE..=ONE).contains(&v)));
    }

    #[test]
    fn bias_node_matches_reference_and_stays_bounded() {
        let mut seed = 0xb1a5_11eeu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        for _case in 0..16 {
            let bias = (lcg() % span) as i32 - ONE;
            let xs: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::bias("b", base(), 0, bias),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_bias(bias, &xs)[..]);
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn bias_node_chunking_latency_and_polyphase_edge() {
        let bias = ONE / 3;
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::bias("b", base(), 0, bias),
        ];
        let expect = direct_bias(bias, &xs);
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::bias("b", base(), 0, bias).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::bias("b", Rate::new(3, 2).unwrap(), 0, bias),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }

    #[test]
    fn const_node_validates_value_and_shape() {
        let src = ExecNode::source("s", base());
        let with_input = ExecNode {
            inputs: vec![0],
            ..ExecNode::constant("c", base(), 0)
        };
        assert_eq!(
            compile_exec(&[src, with_input], 1),
            Err(ExecError::BadArity { node: 1 })
        );

        for bad in [-ONE - 1, ONE + 1, i32::MIN, i32::MAX] {
            let nodes = vec![ExecNode::constant("c", base(), bad)];
            assert_eq!(
                compile_exec(&nodes, 0),
                Err(ExecError::ConstOutOfRange { node: 0 }),
                "value {bad}"
            );
        }

        for value in [-ONE, 0, ONE / 3, ONE] {
            let compiled = compile_exec(&[ExecNode::constant("c", base(), value)], 0).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert!(compiled.source_nodes.is_empty());
            assert!(compiled.pad[0].is_empty());
        }
    }

    #[test]
    fn const_node_emits_constant_without_sources() {
        let sources: [&[i32]; 0] = [];
        for value in [-ONE, 0, ONE / 3, ONE] {
            let nodes = vec![ExecNode::constant("c", base(), value)];
            let mut ex = Executor::prepare(&nodes, 0, 5).unwrap();
            let mut got = Vec::new();
            let mut buf = vec![0; ex.max_output_block()];
            let sizes = [0usize, 3, 0, 5, 2];
            let total = 10usize;
            let mut pos = 0usize;
            let mut idx = 0usize;
            while pos < total {
                let len = sizes[idx % sizes.len()].min(total - pos);
                idx += 1;
                let n = ex.process_block(len, &sources, &mut buf).unwrap();
                got.extend_from_slice(&buf[..n]);
                pos += len;
            }
            assert_eq!(got, vec![value; total], "value {value}");
        }

        // 内部常量与外部源一起进 Mix：等价于饱和加 bias，且源槽位只计 Source 节点。
        let bias = ONE / 4;
        let xs = [-ONE, -ONE / 2, -100, 0, 100, ONE / 2, ONE];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::constant("c", base(), bias),
            ExecNode::mix("m", base(), vec![0, 1]),
        ];
        let compiled = compile_exec(&nodes, 2).unwrap();
        assert_eq!(compiled.source_nodes, vec![0]);
        assert_eq!(compiled.total_latency_base, 0);
        let mut ex = Executor::prepare(&nodes, 2, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
        assert_eq!(&out[..n], &direct_bias(bias, &xs)[..]);
    }

    #[test]
    fn const_node_matches_reference_and_stays_bounded() {
        let mut seed = 0xc0a5_11eeu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        let sources: [&[i32]; 0] = [];
        for _case in 0..16 {
            let value = (lcg() % span) as i32 - ONE;
            let len = 1 + (lcg() % 80) as usize;
            let nodes = vec![ExecNode::constant("c", base(), value)];
            let mut ex = Executor::prepare(&nodes, 0, len).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(len, &sources, &mut out).unwrap();
            assert_eq!(n, len);
            assert_eq!(&out[..n], &vec![value; len][..]);
            assert!(out[..n].iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }
    }

    #[test]
    fn const_node_chunking_latency_and_polyphase_edge() {
        let value = ONE / 2;
        let nodes = vec![ExecNode::constant("c", base(), value).with_latency(2)];
        let mut ex = Executor::prepare(&nodes, 0, 5).unwrap();
        assert_eq!(ex.compiled().total_latency_base, 2);
        let sources: [&[i32]; 0] = [];
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2];
        let total = 8usize;
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < total {
            let len = sizes[idx % sizes.len()].min(total - pos);
            idx += 1;
            let n = ex.process_block(len, &sources, &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, vec![0, 0, value, value, value, value, value, value]);

        // 常量源经多相 FIR 上采样边后接单位增益：整块与逐块一致，边延迟 16。
        let nodes = vec![
            ExecNode::constant("c", base(), value),
            ExecNode::gain("g", Rate::new(3, 2).unwrap(), 0, ONE),
        ];
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, 48, ResampleMode::PolyphaseFir).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole.process_block(48, &sources, &mut whole_out).unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..48 {
            let n = chunked.process_block(1, &sources, &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(whole.compiled().total_latency_base, 16);
    }

    fn minmax_node(is_min: bool, rate: Rate, a: usize, b: usize) -> ExecNode {
        if is_min {
            ExecNode::min("mm", rate, a, b)
        } else {
            ExecNode::max("mm", rate, a, b)
        }
    }

    fn run_minmax_graph(nodes: &[ExecNode], master: usize, xs: &[i32], ys: &[i32]) -> Vec<i32> {
        let mut ex = Executor::prepare(nodes, master, xs.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(xs.len(), &[xs, ys], &mut out).unwrap();
        out[..n].to_vec()
    }

    #[test]
    fn minmax_node_validates_shape() {
        for is_min in [true, false] {
            let with_inputs = |inputs: Vec<usize>| ExecNode {
                inputs,
                ..minmax_node(is_min, base(), 0, 1)
            };
            for bad in [Vec::new(), vec![0], vec![0, 1, 0]] {
                let nodes = vec![
                    ExecNode::source("s0", base()),
                    ExecNode::source("s1", base()),
                    with_inputs(bad),
                ];
                assert_eq!(
                    compile_exec(&nodes, 2),
                    Err(ExecError::BadArity { node: 2 })
                );
            }
            let nodes = vec![
                ExecNode::source("s0", base()),
                ExecNode::source("s1", base()),
                minmax_node(is_min, base(), 0, 1),
            ];
            let compiled = compile_exec(&nodes, 2).unwrap();
            assert_eq!(compiled.total_latency_base, 0);
            assert_eq!(compiled.pad[2], vec![0, 0]);
        }
    }

    #[test]
    fn minmax_node_semantics_and_lattice() {
        let xs = [-ONE, -ONE / 2, 0, ONE / 2, ONE, -ONE, 300];
        let ys = [ONE, -ONE / 3, 0, ONE, -ONE / 2, -ONE, -300];
        for is_min in [true, false] {
            let nodes = vec![
                ExecNode::source("s0", base()),
                ExecNode::source("s1", base()),
                minmax_node(is_min, base(), 0, 1),
            ];
            let got = run_minmax_graph(&nodes, 2, &xs, &ys);
            let expect: Vec<i32> = if is_min {
                xs.iter().zip(&ys).map(|(&a, &b)| a.min(b)).collect()
            } else {
                xs.iter().zip(&ys).map(|(&a, &b)| a.max(b)).collect()
            };
            assert_eq!(got, expect);
            // 交换两输入结果不变；与自身运算幂等。
            let swapped = run_minmax_graph(&nodes, 2, &ys, &xs);
            assert_eq!(swapped, got);
            let same = run_minmax_graph(&nodes, 2, &xs, &xs);
            assert_eq!(same, xs.to_vec());
            assert!(got.iter().all(|&v| (-ONE..=ONE).contains(&v)));
        }

        // 吸收律：min(a, max(a, b)) = a，max(a, min(a, b)) = a。
        let absorb_min = vec![
            ExecNode::source("s0", base()),
            ExecNode::source("s1", base()),
            ExecNode::max("mx", base(), 0, 1),
            ExecNode::min("mn", base(), 2, 0),
        ];
        assert_eq!(run_minmax_graph(&absorb_min, 3, &xs, &ys), xs.to_vec());
        let absorb_max = vec![
            ExecNode::source("s0", base()),
            ExecNode::source("s1", base()),
            ExecNode::min("mn", base(), 0, 1),
            ExecNode::max("mx", base(), 2, 0),
        ];
        assert_eq!(run_minmax_graph(&absorb_max, 3, &xs, &ys), xs.to_vec());
    }

    #[test]
    fn minmax_node_matches_reference_and_stays_bounded() {
        let mut seed = 0x4d1a_11eeu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        for _case in 0..16 {
            let xs: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let ys: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            for is_min in [true, false] {
                let nodes = vec![
                    ExecNode::source("s0", base()),
                    ExecNode::source("s1", base()),
                    minmax_node(is_min, base(), 0, 1),
                ];
                let got = run_minmax_graph(&nodes, 2, &xs, &ys);
                let expect: Vec<i32> = if is_min {
                    xs.iter().zip(&ys).map(|(&a, &b)| a.min(b)).collect()
                } else {
                    xs.iter().zip(&ys).map(|(&a, &b)| a.max(b)).collect()
                };
                assert_eq!(got, expect);
                assert!(got.iter().all(|&v| (-ONE..=ONE).contains(&v)));
            }
        }
    }

    #[test]
    fn minmax_node_chunking_latency_and_polyphase_edge() {
        let xs: Vec<i32> = (0..73).map(|i| ((i * 41) % 1201) - 600).collect();
        let ys: Vec<i32> = (0..73).map(|i| ((i * 97) % 1201) - 600).collect();
        for is_min in [true, false] {
            let base_nodes = vec![
                ExecNode::source("s0", base()),
                ExecNode::source("s1", base()),
                minmax_node(is_min, base(), 0, 1),
            ];
            let expect: Vec<i32> = if is_min {
                xs.iter().zip(&ys).map(|(&a, &b)| a.min(b)).collect()
            } else {
                xs.iter().zip(&ys).map(|(&a, &b)| a.max(b)).collect()
            };
            let mut whole = Executor::prepare(&base_nodes, 2, xs.len()).unwrap();
            let mut whole_out = vec![0; whole.max_output_block()];
            let wn = whole
                .process_block(xs.len(), &[&xs, &ys], &mut whole_out)
                .unwrap();
            assert_eq!(&whole_out[..wn], &expect[..]);

            // with_latency 延迟线 + 跨空块分块。
            let mut del = minmax_node(is_min, base(), 0, 1);
            del = del.with_latency(2);
            let nodes = vec![
                ExecNode::source("s0", base()),
                ExecNode::source("s1", base()),
                del,
            ];
            let mut ex = Executor::prepare(&nodes, 2, 5).unwrap();
            let mut got = Vec::new();
            let mut buf = vec![0; ex.max_output_block()];
            let sizes = [0usize, 1, 4, 0, 5, 2];
            let mut pos = 0usize;
            let mut idx = 0usize;
            while pos < 8 {
                let len = sizes[idx % sizes.len()].min(8 - pos);
                idx += 1;
                let n = ex.process_block(len, &[&xs, &ys], &mut buf).unwrap();
                got.extend_from_slice(&buf[..n]);
                pos += len;
            }
            assert_eq!(
                got,
                vec![0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
            );

            // 两路 48 kHz 源经多相 FIR 边到 72 kHz 后接 Min/Max：整块与逐块一致，边延迟 16。
            let nodes = vec![
                ExecNode::source("s0", base()),
                ExecNode::source("s1", base()),
                minmax_node(is_min, Rate::new(3, 2).unwrap(), 0, 1),
            ];
            let src0: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
            let src1: Vec<i32> = (0..48).map(|i| ((i * 59) % 701) - 350).collect();
            let mut whole =
                Executor::prepare_with_resampling(&nodes, 2, 48, ResampleMode::PolyphaseFir)
                    .unwrap();
            let mut whole_out = vec![0; whole.max_output_block()];
            let wn = whole
                .process_block(48, &[&src0, &src1], &mut whole_out)
                .unwrap();
            let mut chunked =
                Executor::prepare_with_resampling(&nodes, 2, 1, ResampleMode::PolyphaseFir)
                    .unwrap();
            let mut got = Vec::new();
            let mut buf = vec![0; chunked.max_output_block()];
            for _ in 0..48 {
                let n = chunked.process_block(1, &[&src0, &src1], &mut buf).unwrap();
                got.extend_from_slice(&buf[..n]);
            }
            assert_eq!(got.len(), wn);
            assert_eq!(got, &whole_out[..wn]);
            assert_eq!(chunked.compiled().total_latency_base, 16);
        }
    }

    fn direct_square(xs: &[i32]) -> Vec<i32> {
        xs.iter()
            .map(|&x| {
                let v = i128::from(x) * i128::from(x);
                ((v + i128::from(ONE / 2)) >> 30).clamp(-i128::from(ONE), i128::from(ONE)) as i32
            })
            .collect()
    }

    #[test]
    fn square_node_validates_shape() {
        let src = ExecNode::source("s", base());
        for bad in [Vec::new(), vec![0, 0]] {
            let nodes = vec![
                src.clone(),
                ExecNode {
                    inputs: bad,
                    ..ExecNode::square("q", base(), 0)
                },
            ];
            assert_eq!(
                compile_exec(&nodes, 1),
                Err(ExecError::BadArity { node: 1 })
            );
        }
        let nodes = vec![src, ExecNode::square("q", base(), 0)];
        let compiled = compile_exec(&nodes, 1).unwrap();
        assert_eq!(compiled.total_latency_base, 0);
        assert_eq!(compiled.pad[1], vec![0]);
    }

    #[test]
    fn square_node_semantics_and_symmetry() {
        let half = ONE / 2;
        let probe = [-ONE, -ONE / 2, -half, -1, 0, 1, half, ONE / 2, ONE];
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::square("q", base(), 0),
        ];
        let mut ex = Executor::prepare(&nodes, 1, probe.len()).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(probe.len(), &[&probe], &mut out).unwrap();
        let got = &out[..n];
        assert_eq!(got, &direct_square(&probe)[..]);
        assert_eq!(got[0], ONE);
        assert_eq!(got[1], ONE / 4);
        assert_eq!(got[4], 0);
        assert_eq!(got[8], ONE);
        assert!(got.iter().all(|&v| (0..=ONE).contains(&v)));

        // 关于 0 对称；非负区间单调不降；与独立平方再取绝对值一致。
        let xs: Vec<i32> = (-1000..=1000).step_by(25).collect();
        let ys = direct_square(&xs);
        let neg: Vec<i32> = xs.iter().map(|&x| -x).collect();
        assert_eq!(direct_square(&neg), ys);
        let nonneg: Vec<i32> = (0..=1000).step_by(25).collect();
        let ys_nn = direct_square(&nonneg);
        assert!(ys_nn.windows(2).all(|w| w[0] <= w[1]));
    }

    #[test]
    fn square_node_matches_reference_and_stays_bounded() {
        let mut seed = 0x5a17_11eeu64;
        let mut lcg = || {
            seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
            (seed >> 33) as u32
        };
        let span = 2 * (ONE as u32) + 1;
        for _case in 0..16 {
            let xs: Vec<i32> = (0..96).map(|_| (lcg() % span) as i32 - ONE).collect();
            let nodes = vec![
                ExecNode::source("s", base()),
                ExecNode::square("q", base(), 0),
            ];
            let mut ex = Executor::prepare(&nodes, 1, xs.len()).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(xs.len(), &[&xs], &mut out).unwrap();
            assert_eq!(&out[..n], &direct_square(&xs)[..]);
            assert!(out[..n].iter().all(|&v| (0..=ONE).contains(&v)));
        }
    }

    #[test]
    fn square_node_chunking_latency_and_polyphase_edge() {
        let xs: Vec<i32> = (0..73).map(|i| ((i * 37) % 1201) - 600).collect();
        let expect = direct_square(&xs);
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::square("q", base(), 0),
        ];
        let mut whole = Executor::prepare(&nodes, 1, xs.len()).unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(xs.len(), &[&xs], &mut whole_out)
            .unwrap();
        assert_eq!(&whole_out[..wn], &expect[..]);

        let mut ex = Executor::prepare(&nodes, 1, 5).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; ex.max_output_block()];
        let sizes = [0usize, 1, 4, 0, 5, 2, 0, 3];
        let mut pos = 0usize;
        let mut idx = 0usize;
        while pos < xs.len() {
            let len = sizes[idx % sizes.len()].min(xs.len() - pos);
            idx += 1;
            let n = ex.process_block(len, &[&xs], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
            pos += len;
        }
        assert_eq!(got, expect);

        let delayed = vec![
            ExecNode::source("s", base()),
            ExecNode::square("q", base(), 0).with_latency(2),
        ];
        let mut ex = Executor::prepare(&delayed, 1, 8).unwrap();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(8, &[&xs], &mut out).unwrap();
        assert_eq!(
            &out[..n],
            &[0, 0, expect[0], expect[1], expect[2], expect[3], expect[4], expect[5]]
        );

        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::square("q", Rate::new(3, 2).unwrap(), 0),
        ];
        let src: Vec<i32> = (0..48).map(|i| ((i * 31) % 601) - 300).collect();
        let mut whole =
            Executor::prepare_with_resampling(&nodes, 1, src.len(), ResampleMode::PolyphaseFir)
                .unwrap();
        let mut whole_out = vec![0; whole.max_output_block()];
        let wn = whole
            .process_block(src.len(), &[&src], &mut whole_out)
            .unwrap();
        let mut chunked =
            Executor::prepare_with_resampling(&nodes, 1, 1, ResampleMode::PolyphaseFir).unwrap();
        let mut got = Vec::new();
        let mut buf = vec![0; chunked.max_output_block()];
        for _ in 0..src.len() {
            let n = chunked.process_block(1, &[&src], &mut buf).unwrap();
            got.extend_from_slice(&buf[..n]);
        }
        assert_eq!(got.len(), wn);
        assert_eq!(got, &whole_out[..wn]);
        assert_eq!(chunked.compiled().total_latency_base, 16);
    }
}
