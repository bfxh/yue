//! 与 PHYS-AUDIO 的离线桥（C0 数据契约 + C1 参考渲染与对拍）。
//!
//! 本 crate 只消费物理侧输出的离散 `Impulse` 事件，不实现波动方程、房间声学或
//! 感知模型。它提供四件事：
//!
//! 1. 解析并严格校验 C0 的 `manifest.json` 与 JSONL 事件流（零第三方依赖的
//!    最小 JSON 解析器）；
//! 2. 把事件按确定性参考脉冲渲染为 Q31 → PCM16 `Wav`（每个有效事件在
//!    `frame` 处贡献 `energy * 0.25` 的单样本脉冲，出口饱和）；
//! 3. 解码 C1 草案里的 64 字节 `yue_phys_impulse_v1` 小端结构体字节（纯安全
//!    Rust，不提供 C FFI）；
//! 4. 对两份 WAV 做固定延迟对齐与逐样本相对误差 / 整段 SNR 判据对拍。
//!
//! 规范见 `docs/integration/PHYS-AUDIO.md` 与 `docs/specs/PHYS.md`。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

use std::fmt;

use yue_bank::{hex, parse_hex, sha256};
use yue_codec::Wav;
use yue_core::{ONE, Q31};

/// 当前 C0 Manifest 与事件契约版本。
pub const PHYS_CONTRACT_VERSION: u32 = 1;
/// 当前 C1 字节结构体布局版本。
pub const PHYS_ABI_VERSION: u32 = 1;
/// C1 草案中 `yue_phys_impulse_v1` 的固定字节数。
pub const PHYS_ABI_BYTES: usize = 64;
/// C1 字段字节偏移：`abi_version`（4 字节）。
pub const ABI_OFFSET_VERSION: usize = 0;
/// C1 字段字节偏移：`flags`（4 字节）。
pub const ABI_OFFSET_FLAGS: usize = 4;
/// C1 字段字节偏移：`frame`（8 字节）。
pub const ABI_OFFSET_FRAME: usize = 8;
/// C1 字段字节偏移：`position[3]`（12 字节）。
pub const ABI_OFFSET_POSITION: usize = 16;
/// C1 字段字节偏移：`normal[3]`（12 字节）。
pub const ABI_OFFSET_NORMAL: usize = 28;
/// C1 字段字节偏移：`energy`（4 字节）。
pub const ABI_OFFSET_ENERGY: usize = 40;
/// C1 字段字节偏移：`material_id`（4 字节）。
pub const ABI_OFFSET_MATERIAL_ID: usize = 44;
/// C1 字段字节偏移：`reserved0`（4 字节）。
pub const ABI_OFFSET_RESERVED0: usize = 48;
/// C1 字段字节偏移：`reserved1[12]`（12 字节）。
pub const ABI_OFFSET_RESERVED1: usize = 52;
/// C1 字段宽度表（按布局顺序；与 Lean `Yue.Wire.abiV1Widths` 一致）。
pub const ABI_FIELD_WIDTHS: [usize; 9] = [4, 4, 8, 12, 12, 4, 4, 4, 12];
/// 法线长度与 1.0 的最大允许偏差。
pub const NORMAL_UNIT_TOLERANCE: f64 = 1e-6;
/// 参考脉冲的峰值（Q31 幅度因子）；双事件叠加后为 0.5，不触发削波。
pub const REFERENCE_PEAK: f32 = 0.25;
/// 渲染帧数上限，避免畸形 manifest 触发超大分配（10,000,000 样本）。
pub const MAX_RENDER_FRAMES: u64 = 10_000_000;
/// JSON 对象/数组嵌套深度上限（含最外层容器，共 64 层）。
///
/// 手写 JSON 解析器使用递归下降；超过此上限的输入在继续递归前即返回
/// [`PhysError::JsonTooDeep`]，避免恶意深层嵌套触发栈溢出。
pub const MAX_JSON_DEPTH: usize = 64;
/// 最大采样率（与编解码层保持一致）。
pub const MAX_SAMPLE_RATE: u32 = 192_000;
/// 事件 JSONL 允许的最大事件条数（1,000,000）。
pub const MAX_EVENTS: usize = 1_000_000;
/// 事件 JSONL 单行允许的最大字节数（64 KiB）。
pub const MAX_EVENT_LINE_BYTES: usize = 64 * 1024;
/// 默认逐样本相对误差上限。
pub const DEFAULT_MAX_RELATIVE_ERROR: f64 = 1e-4;
/// 默认整段 SNR 下限（dB）。
pub const DEFAULT_MIN_SNR_DB: f64 = 80.0;

/// 物理音频桥错误。
#[derive(Clone, Debug, PartialEq)]
pub enum PhysError {
    /// JSON 语法错误（含尾随字符、非法转义、非法数字）。
    MalformedJson,
    /// JSON 对象/数组嵌套超过 [`MAX_JSON_DEPTH`] 层。
    JsonTooDeep,
    /// 缺少必需字段。
    MissingField(&'static str),
    /// 已知字段出现多次，无法确定权威值。
    DuplicateField(&'static str),
    /// 字段类型不符。
    WrongFieldType(&'static str),
    /// 数字字段无法解析或超出类型范围。
    InvalidNumber(&'static str),
    /// 契约版本不受支持。
    UnsupportedVersion(u32),
    /// manifest 配置不受支持（采样率、声道数或帧数上限）。
    InvalidConfig(&'static str),
    /// `frame` 不在 `[0, frame_count)` 内。
    FrameOutOfRange {
        /// 事件帧号。
        frame: u64,
        /// manifest 声明的总帧数。
        frame_count: u64,
    },
    /// 浮点字段不是有限值。
    NonFinite(&'static str),
    /// `energy` 不在 `0.0..=1.0`。
    EnergyOutOfRange,
    /// 法线长度不在 `1 ± NORMAL_UNIT_TOLERANCE` 内。
    NormalNotUnit,
    /// 事件没有按 `frame` 非降序排列。
    NotSorted {
        /// 上一条事件的帧号。
        prev: u64,
        /// 当前事件的帧号。
        current: u64,
    },
    /// manifest 的 `checksum` 不是 64 位十六进制。
    BadChecksumField,
    /// 事件流 SHA-256 与 manifest 声明不一致。
    ChecksumMismatch {
        /// manifest 声明的摘要。
        expected: [u8; 32],
        /// 实际计算出的摘要。
        actual: [u8; 32],
    },
    /// C1 结构体字节数不是 64。
    AbiLength {
        /// 期望字节数。
        expected: usize,
        /// 实际字节数。
        got: usize,
    },
    /// C1 `flags` 含未定义位。
    AbiBadFlags(u32),
    /// C1 保留字节非零。
    AbiBadReserved,
    /// 两份 WAV 的采样率或声道不匹配，或不是单声道。
    WavFormatMismatch,
    /// 延迟样本数超过对应 WAV 的总帧数。
    DelayOutOfRange {
        /// 声明的延迟。
        delay: u64,
        /// WAV 总帧数。
        frames: u64,
    },
    /// 对拍容差参数非法（负数、非有限）。
    InvalidTolerance,
    /// 事件单行超过 [`MAX_EVENT_LINE_BYTES`]。
    EventLineTooLong {
        /// 行号（从 1 开始）。
        line: usize,
        /// 实际字节数。
        bytes: usize,
        /// 上限。
        limit: usize,
    },
    /// 事件条数超过 [`MAX_EVENTS`]。
    TooManyEvents {
        /// 上限。
        limit: usize,
        /// 当前尝试写入的条数。
        got: usize,
    },
    /// 渲染缓冲区无法分配。
    OutOfMemory,
}

impl fmt::Display for PhysError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::MalformedJson => f.write_str("malformed json"),
            Self::JsonTooDeep => f.write_str("json nesting too deep"),
            Self::MissingField(name) => write!(f, "missing field: {name}"),
            Self::DuplicateField(name) => write!(f, "duplicate field: {name}"),
            Self::WrongFieldType(name) => write!(f, "wrong field type: {name}"),
            Self::InvalidNumber(name) => write!(f, "invalid number: {name}"),
            Self::UnsupportedVersion(v) => write!(f, "unsupported contract version {v}"),
            Self::InvalidConfig(name) => write!(f, "unsupported manifest field: {name}"),
            Self::FrameOutOfRange { frame, frame_count } => {
                write!(f, "frame {frame} outside frame_count {frame_count}")
            }
            Self::NonFinite(name) => write!(f, "field is not finite: {name}"),
            Self::EnergyOutOfRange => f.write_str("energy outside 0.0..=1.0"),
            Self::NormalNotUnit => f.write_str("normal is not a unit vector"),
            Self::NotSorted { prev, current } => {
                write!(f, "events not sorted by frame: {current} after {prev}")
            }
            Self::BadChecksumField => f.write_str("manifest checksum must be 64 hex chars"),
            Self::ChecksumMismatch { expected, actual } => write!(
                f,
                "event stream checksum mismatch: manifest {}, actual {}",
                hex(expected),
                hex(actual)
            ),
            Self::AbiLength { expected, got } => {
                write!(f, "abi impulse must be {expected} bytes, got {got}")
            }
            Self::AbiBadFlags(flags) => write!(f, "unsupported abi flags {flags:#x}"),
            Self::AbiBadReserved => f.write_str("abi reserved bytes must be zero"),
            Self::WavFormatMismatch => {
                f.write_str("wav files must both be mono with the same sample rate")
            }
            Self::DelayOutOfRange { delay, frames } => {
                write!(f, "delay {delay} exceeds wav frames {frames}")
            }
            Self::InvalidTolerance => {
                f.write_str("compare tolerance must be finite and non-negative")
            }
            Self::EventLineTooLong { line, bytes, limit } => {
                write!(f, "event line {line} has {bytes} bytes, limit is {limit}")
            }
            Self::TooManyEvents { limit, got } => {
                write!(f, "too many events: {got} exceeds limit {limit}")
            }
            Self::OutOfMemory => f.write_str("render allocation failed"),
        }
    }
}

impl std::error::Error for PhysError {}

/// C0 `manifest.json`。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct PhysManifest {
    /// 契约版本（必须为 [`PHYS_CONTRACT_VERSION`]）。
    pub version: u32,
    /// 采样率（Hz）。
    pub sample_rate: u32,
    /// 声道数（当前只支持 1）。
    pub channels: u16,
    /// 总样本帧数。
    pub frame_count: u64,
    /// 来源标识（例如 `phys-audio`）。
    pub source: String,
    /// 事件 JSONL 字节的 SHA-256。
    pub checksum: [u8; 32],
    /// 可选声明延迟（样本数），默认 0。
    pub delay_samples: u64,
}

/// 一条 C0 `Impulse` 事件。
#[derive(Clone, Debug, PartialEq)]
pub struct Impulse {
    /// 契约版本（必须为 1）。
    pub version: u32,
    /// 事件发生的样本帧（0 基）。
    pub frame: u64,
    /// 撞击点（米，右手系，+Y 向上）。
    pub position: [f32; 3],
    /// 表面法线（单位向量，指向离开表面方向）。
    pub normal: [f32; 3],
    /// 归一化能量（`0.0..=1.0`）。
    pub energy: f32,
    /// 材质逻辑名（不透明字符串）。
    pub material: String,
}

/// C1 草案 64 字节小端结构体解出的只读字段。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct AbiImpulseV1 {
    /// ABI 版本（必须为 1）。
    pub abi_version: u32,
    /// 标志位（当前只定义 bit0：normal 已归一化）。
    pub flags: u32,
    /// 样本帧号。
    pub frame: u64,
    /// 撞击点。
    pub position: [f32; 3],
    /// 表面法线。
    pub normal: [f32; 3],
    /// 归一化能量。
    pub energy: f32,
    /// 物理侧拥有的不透明材质 id。
    pub material_id: u32,
}

/// 对拍容差配置。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CompareTolerance {
    /// 逐样本相对误差上限（分母取 `max(|参考样本|, 1.0)`）。
    pub max_relative_error: f64,
    /// 整段 SNR 下限（dB）。
    pub min_snr_db: f64,
}

impl Default for CompareTolerance {
    fn default() -> Self {
        Self {
            max_relative_error: DEFAULT_MAX_RELATIVE_ERROR,
            min_snr_db: DEFAULT_MIN_SNR_DB,
        }
    }
}

/// 两份 WAV 的对拍报告。
#[derive(Clone, Copy, Debug, PartialEq)]
pub struct CompareReport {
    /// 实际参与比较的帧数。
    pub compared_frames: usize,
    /// 对齐后第一份 WAV 未参与比较的尾部帧数。
    pub a_tail_frames: usize,
    /// 对齐后第二份 WAV 未参与比较的尾部帧数。
    pub b_tail_frames: usize,
    /// 最大绝对样本差（以 i16 单位为量纲）。
    pub max_abs_diff: f64,
    /// 最大逐样本相对误差。
    pub max_relative_error: f64,
    /// 整段 SNR（dB）；`None` 表示误差全零（无限 SNR）。
    pub snr_db: Option<f64>,
    /// 是否满足逐样本相对误差判据。
    pub passes_relative: bool,
    /// 是否满足整段 SNR 判据。
    pub passes_snr: bool,
    /// `passes_relative || passes_snr`。
    pub passed: bool,
}

mod json;

use json::{
    as_f32, as_str, as_u32, as_u64, as_vec3, field, object_entries, parse_json, required, Json,
};

fn validate_manifest_config(manifest: &PhysManifest) -> Result<(), PhysError> {
    if manifest.version != PHYS_CONTRACT_VERSION {
        return Err(PhysError::UnsupportedVersion(manifest.version));
    }
    if manifest.sample_rate == 0 || manifest.sample_rate > MAX_SAMPLE_RATE {
        return Err(PhysError::InvalidConfig("sample_rate"));
    }
    if manifest.channels != 1 {
        return Err(PhysError::InvalidConfig("channels"));
    }
    if manifest.frame_count > MAX_RENDER_FRAMES {
        return Err(PhysError::InvalidConfig("frame_count"));
    }
    Ok(())
}

/// 解析 C0 `manifest.json`。
///
/// # Errors
///
/// JSON 非法、缺少字段、版本不支持、校验和字段不是 64 位十六进制，或配置
/// （采样率、声道数、帧数上限）不受支持。
pub fn parse_manifest(text: &str) -> Result<PhysManifest, PhysError> {
    let value = parse_json(text)?;
    let entries = object_entries(&value)?;
    let version = as_u32(required(entries, "v")?, "v")?;
    let sample_rate = as_u32(required(entries, "sample_rate")?, "sample_rate")?;
    let channels_raw = as_u32(required(entries, "channels")?, "channels")?;
    let channels = u16::try_from(channels_raw).map_err(|_| PhysError::InvalidNumber("channels"))?;
    let frame_count = as_u64(required(entries, "frame_count")?, "frame_count")?;
    let source = as_str(required(entries, "source")?, "source")?.to_string();
    let checksum_text = as_str(required(entries, "checksum")?, "checksum")?;
    let checksum = parse_hex(checksum_text).ok_or(PhysError::BadChecksumField)?;
    let delay_samples = match field(entries, "delay_samples")? {
        Some(v) => as_u64(v, "delay_samples")?,
        None => 0,
    };
    let manifest = PhysManifest {
        version,
        sample_rate,
        channels,
        frame_count,
        source,
        checksum,
        delay_samples,
    };
    validate_manifest_config(&manifest)?;
    Ok(manifest)
}

/// 校验事件流字节的 SHA-256 是否与 manifest 声明一致。
///
/// # Errors
///
/// 摘要不一致时返回 [`PhysError::ChecksumMismatch`]。
pub fn verify_manifest_checksum(
    manifest: &PhysManifest,
    events_bytes: &[u8],
) -> Result<(), PhysError> {
    let actual = sha256(events_bytes);
    if actual == manifest.checksum {
        Ok(())
    } else {
        Err(PhysError::ChecksumMismatch {
            expected: manifest.checksum,
            actual,
        })
    }
}

fn parse_single_impulse(value: &Json) -> Result<Impulse, PhysError> {
    let entries = object_entries(value)?;
    let version = as_u32(required(entries, "v")?, "v")?;
    let frame = as_u64(required(entries, "frame")?, "frame")?;
    let position = as_vec3(required(entries, "position")?, "position")?;
    let normal = as_vec3(required(entries, "normal")?, "normal")?;
    let energy = as_f32(required(entries, "energy")?, "energy")?;
    let material = as_str(required(entries, "material")?, "material")?.to_string();
    Ok(Impulse {
        version,
        frame,
        position,
        normal,
        energy,
        material,
    })
}

fn normal_is_unit(normal: [f32; 3]) -> bool {
    let len_sq =
        f64::from(normal[0]).powi(2) + f64::from(normal[1]).powi(2) + f64::from(normal[2]).powi(2);
    let len = len_sq.sqrt();
    (len - 1.0).abs() <= NORMAL_UNIT_TOLERANCE
}

fn validate_impulse(event: &Impulse, frame_count: u64) -> Result<(), PhysError> {
    if event.version != PHYS_CONTRACT_VERSION {
        return Err(PhysError::UnsupportedVersion(event.version));
    }
    if event.frame >= frame_count {
        return Err(PhysError::FrameOutOfRange {
            frame: event.frame,
            frame_count,
        });
    }
    if event.position.iter().any(|x| !x.is_finite()) {
        return Err(PhysError::NonFinite("position"));
    }
    if event.normal.iter().any(|x| !x.is_finite()) {
        return Err(PhysError::NonFinite("normal"));
    }
    if !event.energy.is_finite() {
        return Err(PhysError::NonFinite("energy"));
    }
    if !(0.0..=1.0).contains(&event.energy) {
        return Err(PhysError::EnergyOutOfRange);
    }
    if !normal_is_unit(event.normal) {
        return Err(PhysError::NormalNotUnit);
    }
    Ok(())
}

/// 解析 JSONL 事件流并逐条校验（帧越界、有限性、能量范围、单位法线、帧序）。
///
/// 空行忽略；同一帧多条事件保持输入顺序。未知字段忽略。
///
/// # Errors
///
/// 任一事件 JSON 非法、缺少/重复字段、版本不支持或字段校验失败。
pub fn parse_events(text: &str, frame_count: u64) -> Result<Vec<Impulse>, PhysError> {
    let mut events = Vec::new();
    let mut prev: Option<u64> = None;
    for (i, line) in text.lines().enumerate() {
        let line_no = i + 1;
        if line.len() > MAX_EVENT_LINE_BYTES {
            return Err(PhysError::EventLineTooLong {
                line: line_no,
                bytes: line.len(),
                limit: MAX_EVENT_LINE_BYTES,
            });
        }
        let line = line.trim();
        if line.is_empty() {
            continue;
        }
        let value = parse_json(line)?;
        let event = parse_single_impulse(&value)?;
        validate_impulse(&event, frame_count)?;
        if let Some(prev_frame) = prev {
            if event.frame < prev_frame {
                return Err(PhysError::NotSorted {
                    prev: prev_frame,
                    current: event.frame,
                });
            }
        }
        prev = Some(event.frame);
        if events.len() >= MAX_EVENTS {
            return Err(PhysError::TooManyEvents {
                limit: MAX_EVENTS,
                got: events.len() + 1,
            });
        }
        events.push(event);
    }
    Ok(events)
}

/// 解析 manifest 与事件文本，先核对 SHA-256，再解析并校验事件。
///
/// # Errors
///
/// 任一 manifest/事件错误或校验和不匹配。
pub fn parse_bundle(
    manifest_text: &str,
    events_text: &str,
) -> Result<(PhysManifest, Vec<Impulse>), PhysError> {
    let manifest = parse_manifest(manifest_text)?;
    verify_manifest_checksum(&manifest, events_text.as_bytes())?;
    let events = parse_events(events_text, manifest.frame_count)?;
    Ok((manifest, events))
}

fn read_u32_le(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

fn read_u64_le(bytes: &[u8], offset: usize) -> u64 {
    let mut buf = [0u8; 8];
    buf.copy_from_slice(&bytes[offset..offset + 8]);
    u64::from_le_bytes(buf)
}

fn read_f32_le(bytes: &[u8], offset: usize) -> f32 {
    f32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

/// 解码 C1 草案的 64 字节小端 `yue_phys_impulse_v1` 字节并校验字段。
///
/// 布局：`abi_version(4) flags(4) frame(8) position[3](12) normal[3](12)
/// energy(4) material_id(4) reserved0(4) reserved1[12]`。
///
/// # Errors
///
/// 字节数不是 64、版本/标志/保留字节非法、浮点非有限、能量越界、法线非单位
/// 长度或 `frame >= frame_count`。
pub fn decode_abi_impulse_v1(bytes: &[u8], frame_count: u64) -> Result<AbiImpulseV1, PhysError> {
    if bytes.len() != PHYS_ABI_BYTES {
        return Err(PhysError::AbiLength {
            expected: PHYS_ABI_BYTES,
            got: bytes.len(),
        });
    }
    let abi_version = read_u32_le(bytes, ABI_OFFSET_VERSION);
    if abi_version != PHYS_ABI_VERSION {
        return Err(PhysError::UnsupportedVersion(abi_version));
    }
    let flags = read_u32_le(bytes, ABI_OFFSET_FLAGS);
    if flags & !1 != 0 {
        return Err(PhysError::AbiBadFlags(flags));
    }
    let frame = read_u64_le(bytes, ABI_OFFSET_FRAME);
    if frame >= frame_count {
        return Err(PhysError::FrameOutOfRange { frame, frame_count });
    }
    let position = [
        read_f32_le(bytes, ABI_OFFSET_POSITION),
        read_f32_le(bytes, ABI_OFFSET_POSITION + 4),
        read_f32_le(bytes, ABI_OFFSET_POSITION + 8),
    ];
    let normal = [
        read_f32_le(bytes, ABI_OFFSET_NORMAL),
        read_f32_le(bytes, ABI_OFFSET_NORMAL + 4),
        read_f32_le(bytes, ABI_OFFSET_NORMAL + 8),
    ];
    let energy = read_f32_le(bytes, ABI_OFFSET_ENERGY);
    let material_id = read_u32_le(bytes, ABI_OFFSET_MATERIAL_ID);
    let reserved0 = read_u32_le(bytes, ABI_OFFSET_RESERVED0);
    if reserved0 != 0
        || bytes[ABI_OFFSET_RESERVED1..PHYS_ABI_BYTES]
            .iter()
            .any(|&b| b != 0)
    {
        return Err(PhysError::AbiBadReserved);
    }
    if position.iter().any(|x| !x.is_finite()) {
        return Err(PhysError::NonFinite("position"));
    }
    if normal.iter().any(|x| !x.is_finite()) {
        return Err(PhysError::NonFinite("normal"));
    }
    if !energy.is_finite() {
        return Err(PhysError::NonFinite("energy"));
    }
    if !(0.0..=1.0).contains(&energy) {
        return Err(PhysError::EnergyOutOfRange);
    }
    if !normal_is_unit(normal) {
        return Err(PhysError::NormalNotUnit);
    }
    Ok(AbiImpulseV1 {
        abi_version,
        flags,
        frame,
        position,
        normal,
        energy,
        material_id,
    })
}

/// 把事件按确定性参考脉冲渲染为 48 kHz 级单声道 PCM16 `Wav`。
///
/// 参考语义：每个事件在 `frame` 处贡献一个样本，Q31 幅度为
/// `Q31::from_f32(energy * REFERENCE_PEAK)`；同一帧的事件用 `i64` 累加，
/// 出口钳到 `[-ONE, ONE]` 再转 `i16`。这是 C1 对拍的参考桥，不是物理模型。
///
/// # Errors
///
/// manifest 配置非法、事件字段非法、帧越界、事件未按帧非降序排列或渲染缓冲区分配失败。
pub fn render_impulses(manifest: &PhysManifest, events: &[Impulse]) -> Result<Wav, PhysError> {
    validate_manifest_config(manifest)?;
    let len = usize::try_from(manifest.frame_count)
        .map_err(|_| PhysError::InvalidConfig("frame_count"))?;
    let mut acc = Vec::new();
    acc.try_reserve_exact(len)
        .map_err(|_| PhysError::OutOfMemory)?;
    acc.resize(len, 0i64);
    let mut prev: Option<u64> = None;
    for event in events {
        validate_impulse(event, manifest.frame_count)?;
        if let Some(prev_frame) = prev {
            if event.frame < prev_frame {
                return Err(PhysError::NotSorted {
                    prev: prev_frame,
                    current: event.frame,
                });
            }
        }
        prev = Some(event.frame);
        let gain = Q31::from_f32(event.energy * REFERENCE_PEAK);
        acc[event.frame as usize] += i64::from(gain.0);
    }
    let mut samples = Vec::new();
    samples
        .try_reserve_exact(len)
        .map_err(|_| PhysError::OutOfMemory)?;
    for value in acc {
        let q = Q31(value.clamp(-i64::from(ONE), i64::from(ONE)) as i32);
        samples.push(i16::from(q));
    }
    Ok(Wav {
        sample_rate: manifest.sample_rate,
        channels: manifest.channels,
        samples,
    })
}

/// 对两份单声道 WAV 做固定延迟对齐与逐样本 / SNR 对拍。
///
/// 延迟语义：分别丢弃 `delay_a` / `delay_b` 个前导样本后，比较较短一方长度内的
/// 全部样本。逐样本相对误差的分母为 `max(|参考样本|, 1.0)`；通过判据为
/// “最大相对误差 ≤ `max_relative_error`” **或** “整段 SNR ≥ `min_snr_db`”。
///
/// # Errors
///
/// 任一份不是单声道、采样率不同、延迟超过总帧数或容差为负/非有限。
pub fn compare_wav(
    reference: &Wav,
    candidate: &Wav,
    delay_reference: u64,
    delay_candidate: u64,
    tolerance: CompareTolerance,
) -> Result<CompareReport, PhysError> {
    if reference.channels != 1
        || candidate.channels != 1
        || reference.sample_rate != candidate.sample_rate
    {
        return Err(PhysError::WavFormatMismatch);
    }
    if !tolerance.max_relative_error.is_finite()
        || tolerance.max_relative_error < 0.0
        || !tolerance.min_snr_db.is_finite()
        || tolerance.min_snr_db < 0.0
    {
        return Err(PhysError::InvalidTolerance);
    }
    let reference_frames = reference.samples.len();
    let candidate_frames = candidate.samples.len();
    let skip_ref = usize::try_from(delay_reference).map_err(|_| PhysError::DelayOutOfRange {
        delay: delay_reference,
        frames: reference_frames as u64,
    })?;
    let skip_cand = usize::try_from(delay_candidate).map_err(|_| PhysError::DelayOutOfRange {
        delay: delay_candidate,
        frames: candidate_frames as u64,
    })?;
    if skip_ref > reference_frames {
        return Err(PhysError::DelayOutOfRange {
            delay: delay_reference,
            frames: reference_frames as u64,
        });
    }
    if skip_cand > candidate_frames {
        return Err(PhysError::DelayOutOfRange {
            delay: delay_candidate,
            frames: candidate_frames as u64,
        });
    }
    let a = &reference.samples[skip_ref..];
    let b = &candidate.samples[skip_cand..];
    let compared_frames = a.len().min(b.len());
    let mut max_abs_diff = 0.0f64;
    let mut max_relative_error = 0.0f64;
    let mut signal_power = 0.0f64;
    let mut error_power = 0.0f64;
    for (&ref_sample, &cand_sample) in a.iter().zip(b.iter()).take(compared_frames) {
        let x = f64::from(ref_sample);
        let y = f64::from(cand_sample);
        let diff = (y - x).abs();
        max_abs_diff = max_abs_diff.max(diff);
        max_relative_error = max_relative_error.max(diff / x.abs().max(1.0));
        signal_power += x * x;
        error_power += diff * diff;
    }
    let passes_relative = max_relative_error <= tolerance.max_relative_error;
    let snr_db = if error_power == 0.0 {
        None
    } else if signal_power == 0.0 {
        Some(f64::NEG_INFINITY)
    } else {
        Some(10.0 * (signal_power / error_power).log10())
    };
    let passes_snr = match snr_db {
        None => true,
        Some(snr) => snr >= tolerance.min_snr_db,
    };
    Ok(CompareReport {
        compared_frames,
        a_tail_frames: a.len() - compared_frames,
        b_tail_frames: b.len() - compared_frames,
        max_abs_diff,
        max_relative_error,
        snr_db,
        passes_relative,
        passes_snr,
        passed: passes_relative || passes_snr,
    })
}

#[cfg(test)]
mod tests;
