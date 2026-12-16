//! 有损编码后端适配层与内置 IMA ADPCM 后端。
//!
//! `LossyEncoder` / `LossyDecoder` 把任意外部或内置有损后端包装成
//! [`FrameEncoder`] / [`FrameDecoder`]，统一负责 `YLA1` 容器头、32 位序号、
//! CRC32、严格错误预检与错误映射；后端只处理不透明载荷。
//!
//! **边界**：本模块不实现 Opus 位流，也不与 Opus 包互通。`ImaAdpcmBackend`
//! 是纯整数、确定性、无第三方依赖的 IMA ADPCM（4 bit/样本）后端，用来提供
//! 真实有损压缩路径与码流对拍；外部 Opus 适配器只需实现 [`LossyBackend`]，
//! 不需要改动容器与调用方。规范见 `docs/specs/ADAPTER.md`。

#![forbid(unsafe_code)]

use crate::frame::{
    crc32_parts, BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError, FrameInfo,
    FRAME_HEADER_BYTES,
};

/// 适配容器魔数。
pub const LOSSY_MAGIC: [u8; 4] = *b"YLA1";
/// 适配容器版本。
pub const LOSSY_VERSION: u8 = 1;
/// 适配容器固定头部字节数（偏移布局与 `YFR1` 相同）。
pub const LOSSY_HEADER_BYTES: usize = FRAME_HEADER_BYTES;
/// IMA ADPCM 4-bit 载荷格式号。
pub const LOSSY_FORMAT_IMA_ADPCM: u8 = 1;

/// 适配层错误码：编码载荷超过 `u32` 可表示长度。
pub const ADAPTER_ERR_TOO_LARGE: u16 = 0xFFFE;
/// 适配层错误码：后端解码/补偿输出的样本数不等于配置的一帧样本数。
pub const ADAPTER_ERR_OUTPUT_SIZE: u16 = 0xFFFD;
/// IMA ADPCM 后端错误码：载荷长度与配置不符。
pub const IMA_ERR_PAYLOAD_SIZE: u16 = 0x0101;

const OFFSET_VERSION: usize = 4;
const OFFSET_FORMAT: usize = 5;
const OFFSET_CHANNELS: usize = 6;
const OFFSET_RESERVED: usize = 7;
const OFFSET_SAMPLE_RATE: usize = 8;
const OFFSET_SAMPLES: usize = 12;
const OFFSET_INDEX: usize = 14;
const OFFSET_PAYLOAD_LEN: usize = 18;
const OFFSET_CRC: usize = 22;

/// 有损编码后端返回的错误。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackendError {
    /// 配置不在后端支持范围。
    UnsupportedConfig,
    /// 后端失败；错误码由后端定义，适配层原样放进 [`FrameError::Backend`]。
    Failed(u16),
}

/// 有损编码后端接口。
///
/// 实现约定：
///
/// - `encode_payload` 把载荷**追加**到 `payload`（适配层调用前会清空它）。
/// - `decode_payload` 与 `conceal_payload` 把样本**追加**到 `out`（适配层使用
///   临时缓冲，因此失败时不会污染调用方缓冲）。
/// - 返回 `Err` 时，后端内部状态必须保持不变，便于调用方重试或隔离坏包。
/// - `decode_payload` 成功时追加的样本数必须等于 `config().sample_count()`。
pub trait LossyBackend {
    /// 后端配置。
    fn config(&self) -> FrameConfig;

    /// 该后端使用的 `format` 字段值（写入并校验 `YLA1` 头）。
    fn format(&self) -> u8;

    /// 编码一帧 PCM 为有损载荷。
    ///
    /// # Errors
    ///
    /// 配置不支持或后端内部失败。
    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError>;

    /// 解码一帧有损载荷为 PCM。
    ///
    /// # Errors
    ///
    /// 载荷畸形或后端内部失败。
    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError>;

    /// 为丢失的一帧生成补偿 PCM。
    ///
    /// # Errors
    ///
    /// 后端内部失败。
    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError>;

    /// 复位后端帧间状态（不改变配置）。
    fn reset_state(&mut self);
}

fn map_backend_error(stage: BackendStage, error: BackendError) -> FrameError {
    match error {
        BackendError::UnsupportedConfig => FrameError::UnsupportedConfig,
        BackendError::Failed(code) => FrameError::Backend { stage, code },
    }
}

/// 把有损后端包装成 [`FrameEncoder`]，负责 `YLA1` 头、序号与 CRC32。
#[derive(Clone, Debug)]
pub struct LossyEncoder<B: LossyBackend> {
    config: FrameConfig,
    next_index: u32,
    backend: B,
}

impl<B: LossyBackend> LossyEncoder<B> {
    /// 从序号 0 开始构造适配编码器。
    ///
    /// # Errors
    ///
    /// 配置非法或与后端配置不一致时返回 [`FrameError::UnsupportedConfig`] /
    /// [`FrameError::ConfigMismatch`]。
    pub fn new(config: FrameConfig, backend: B) -> Result<Self, FrameError> {
        Self::with_start_index(config, backend, 0)
    }

    /// 从指定序号开始构造适配编码器。
    ///
    /// # Errors
    ///
    /// 配置非法或与后端配置不一致。
    pub fn with_start_index(
        config: FrameConfig,
        backend: B,
        start_index: u32,
    ) -> Result<Self, FrameError> {
        let valid = FrameConfig::new(
            config.sample_rate,
            config.channels,
            config.samples_per_channel,
        )?;
        if valid != config || backend.config() != config {
            return Err(FrameError::ConfigMismatch);
        }
        Ok(Self {
            config,
            next_index: start_index,
            backend,
        })
    }

    /// 当前帧配置。
    #[must_use]
    pub fn config(&self) -> FrameConfig {
        self.config
    }

    /// 下一帧将使用的序号。
    #[must_use]
    pub fn next_index(&self) -> u32 {
        self.next_index
    }

    /// 只读访问后端。
    pub fn backend(&self) -> &B {
        &self.backend
    }

    /// 可变访问后端（调用方负责保持其帧状态与序号一致）。
    pub fn backend_mut(&mut self) -> &mut B {
        &mut self.backend
    }
}

impl<B: LossyBackend> FrameEncoder for LossyEncoder<B> {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn encode_into(&mut self, pcm: &[i16], out: &mut Vec<u8>) -> Result<FrameInfo, FrameError> {
        let expected = self.config.sample_count();
        if pcm.len() != expected {
            return Err(FrameError::WrongFrameSize {
                expected,
                got: pcm.len(),
            });
        }
        let mut payload = Vec::new();
        self.backend
            .encode_payload(pcm, &mut payload)
            .map_err(|e| map_backend_error(BackendStage::Encode, e))?;
        let payload_len = u32::try_from(payload.len()).map_err(|_| FrameError::Backend {
            stage: BackendStage::Encode,
            code: ADAPTER_ERR_TOO_LARGE,
        })?;
        let header = build_header(
            &self.config,
            self.backend.format(),
            self.next_index,
            payload_len,
        );
        let crc = crc32_parts(&header, &payload);
        out.reserve(LOSSY_HEADER_BYTES + payload.len());
        out.extend_from_slice(&header);
        out.extend_from_slice(&crc.to_le_bytes());
        out.extend_from_slice(&payload);
        let frame_index = self.next_index;
        self.next_index = self.next_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index,
            payload_bytes: payload_len,
            concealed: false,
        })
    }

    fn reset(&mut self) {
        self.next_index = 0;
        self.backend.reset_state();
    }
}

/// 把有损后端包装成 [`FrameDecoder`]，负责容器校验、序号与错误映射。
#[derive(Clone, Debug)]
pub struct LossyDecoder<B: LossyBackend> {
    config: FrameConfig,
    expected_index: u32,
    backend: B,
}

impl<B: LossyBackend> LossyDecoder<B> {
    /// 从期待序号 0 开始构造适配解码器。
    ///
    /// # Errors
    ///
    /// 配置非法或与后端配置不一致。
    pub fn new(config: FrameConfig, backend: B) -> Result<Self, FrameError> {
        Self::with_start_index(config, backend, 0)
    }

    /// 从指定期待序号开始构造适配解码器。
    ///
    /// # Errors
    ///
    /// 配置非法或与后端配置不一致。
    pub fn with_start_index(
        config: FrameConfig,
        backend: B,
        start_index: u32,
    ) -> Result<Self, FrameError> {
        let valid = FrameConfig::new(
            config.sample_rate,
            config.channels,
            config.samples_per_channel,
        )?;
        if valid != config || backend.config() != config {
            return Err(FrameError::ConfigMismatch);
        }
        Ok(Self {
            config,
            expected_index: start_index,
            backend,
        })
    }

    /// 当前帧配置。
    #[must_use]
    pub fn config(&self) -> FrameConfig {
        self.config
    }

    /// 解码器期待的下一个序号。
    #[must_use]
    pub fn expected_index(&self) -> u32 {
        self.expected_index
    }

    /// 只读访问后端。
    pub fn backend(&self) -> &B {
        &self.backend
    }

    /// 可变访问后端（调用方负责保持其帧状态与序号一致）。
    pub fn backend_mut(&mut self) -> &mut B {
        &mut self.backend
    }
}

impl<B: LossyBackend> FrameDecoder for LossyDecoder<B> {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn decode_into(&mut self, packet: &[u8], out: &mut Vec<i16>) -> Result<FrameInfo, FrameError> {
        let parsed = parse_packet(packet, &self.config, self.backend.format())?;
        if parsed.frame_index != self.expected_index {
            return Err(FrameError::OutOfOrder {
                expected: self.expected_index,
                got: parsed.frame_index,
            });
        }
        let mut decoded = Vec::with_capacity(self.config.sample_count());
        self.backend
            .decode_payload(parsed.payload, &mut decoded)
            .map_err(|e| map_backend_error(BackendStage::Decode, e))?;
        if decoded.len() != self.config.sample_count() {
            return Err(FrameError::Backend {
                stage: BackendStage::Decode,
                code: ADAPTER_ERR_OUTPUT_SIZE,
            });
        }
        out.extend_from_slice(&decoded);
        self.expected_index = self.expected_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index: parsed.frame_index,
            payload_bytes: parsed.payload_bytes,
            concealed: false,
        })
    }

    fn conceal_into(&mut self, out: &mut Vec<i16>) -> Result<FrameInfo, FrameError> {
        let mut concealed = Vec::with_capacity(self.config.sample_count());
        self.backend
            .conceal_payload(&mut concealed)
            .map_err(|e| map_backend_error(BackendStage::Conceal, e))?;
        if concealed.len() != self.config.sample_count() {
            return Err(FrameError::Backend {
                stage: BackendStage::Conceal,
                code: ADAPTER_ERR_OUTPUT_SIZE,
            });
        }
        out.extend_from_slice(&concealed);
        let frame_index = self.expected_index;
        self.expected_index = self.expected_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index,
            payload_bytes: 0,
            concealed: true,
        })
    }

    fn reset(&mut self) {
        self.expected_index = 0;
        self.backend.reset_state();
    }
}

struct ParsedLossy<'a> {
    frame_index: u32,
    payload_bytes: u32,
    payload: &'a [u8],
}

fn build_header(
    config: &FrameConfig,
    format: u8,
    frame_index: u32,
    payload_len: u32,
) -> [u8; LOSSY_HEADER_BYTES - 4] {
    let mut header = [0u8; LOSSY_HEADER_BYTES - 4];
    header[0..4].copy_from_slice(&LOSSY_MAGIC);
    header[OFFSET_VERSION] = LOSSY_VERSION;
    header[OFFSET_FORMAT] = format;
    header[OFFSET_CHANNELS] = config.channels;
    header[OFFSET_RESERVED] = 0;
    header[OFFSET_SAMPLE_RATE..OFFSET_SAMPLE_RATE + 4]
        .copy_from_slice(&config.sample_rate.to_le_bytes());
    header[OFFSET_SAMPLES..OFFSET_SAMPLES + 2]
        .copy_from_slice(&config.samples_per_channel.to_le_bytes());
    header[OFFSET_INDEX..OFFSET_INDEX + 4].copy_from_slice(&frame_index.to_le_bytes());
    header[OFFSET_PAYLOAD_LEN..OFFSET_PAYLOAD_LEN + 4].copy_from_slice(&payload_len.to_le_bytes());
    header
}

fn parse_packet<'a>(
    packet: &'a [u8],
    config: &FrameConfig,
    expected_format: u8,
) -> Result<ParsedLossy<'a>, FrameError> {
    if packet.len() < LOSSY_HEADER_BYTES {
        return Err(FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES,
            got: packet.len(),
        });
    }
    if packet[..4] != LOSSY_MAGIC {
        return Err(FrameError::BadMagic);
    }
    if packet[OFFSET_VERSION] != LOSSY_VERSION {
        return Err(FrameError::BadVersion(packet[OFFSET_VERSION]));
    }
    if packet[OFFSET_FORMAT] != expected_format {
        return Err(FrameError::BadFormat(packet[OFFSET_FORMAT]));
    }
    if packet[OFFSET_RESERVED] != 0 {
        return Err(FrameError::BadReserved(packet[OFFSET_RESERVED]));
    }
    let channels = packet[OFFSET_CHANNELS];
    let sample_rate = u32::from_le_bytes([
        packet[OFFSET_SAMPLE_RATE],
        packet[OFFSET_SAMPLE_RATE + 1],
        packet[OFFSET_SAMPLE_RATE + 2],
        packet[OFFSET_SAMPLE_RATE + 3],
    ]);
    let samples_per_channel =
        u16::from_le_bytes([packet[OFFSET_SAMPLES], packet[OFFSET_SAMPLES + 1]]);
    if channels != config.channels
        || sample_rate != config.sample_rate
        || samples_per_channel != config.samples_per_channel
    {
        return Err(FrameError::ConfigMismatch);
    }
    let frame_index = u32::from_le_bytes([
        packet[OFFSET_INDEX],
        packet[OFFSET_INDEX + 1],
        packet[OFFSET_INDEX + 2],
        packet[OFFSET_INDEX + 3],
    ]);
    let payload_len = u32::from_le_bytes([
        packet[OFFSET_PAYLOAD_LEN],
        packet[OFFSET_PAYLOAD_LEN + 1],
        packet[OFFSET_PAYLOAD_LEN + 2],
        packet[OFFSET_PAYLOAD_LEN + 3],
    ]) as usize;
    let expected_total =
        LOSSY_HEADER_BYTES
            .checked_add(payload_len)
            .ok_or(FrameError::Truncated {
                expected: usize::MAX,
                got: packet.len(),
            })?;
    if packet.len() < expected_total {
        return Err(FrameError::Truncated {
            expected: expected_total,
            got: packet.len(),
        });
    }
    if packet.len() > expected_total {
        return Err(FrameError::TrailingBytes {
            expected: expected_total,
            got: packet.len(),
        });
    }
    let expected_crc = u32::from_le_bytes([
        packet[OFFSET_CRC],
        packet[OFFSET_CRC + 1],
        packet[OFFSET_CRC + 2],
        packet[OFFSET_CRC + 3],
    ]);
    let actual_crc = crc32_parts(&packet[..OFFSET_CRC], &packet[LOSSY_HEADER_BYTES..]);
    if actual_crc != expected_crc {
        return Err(FrameError::BadCrc {
            expected: expected_crc,
            got: actual_crc,
        });
    }
    Ok(ParsedLossy {
        frame_index,
        payload_bytes: payload_len as u32,
        payload: &packet[LOSSY_HEADER_BYTES..],
    })
}

/// IMA ADPCM 步长表（89 项）。
const STEP_TABLE: [i32; 89] = [
    7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45, 50, 55, 60, 66,
    73, 80, 88, 97, 107, 118, 130, 143, 157, 173, 190, 209, 230, 253, 279, 307, 337, 371, 408, 449,
    494, 544, 598, 658, 724, 796, 876, 963, 1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272,
    2499, 2749, 3024, 3327, 3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493,
    10442, 11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086, 29794, 32767,
];

/// IMA ADPCM 步长索引增量表（16 项，按 4-bit nibble 索引）。
const INDEX_TABLE: [i32; 16] = [-1, -1, -1, -1, 2, 4, 6, 8, -1, -1, -1, -1, 2, 4, 6, 8];

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct ImaState {
    predictor: i32,
    step_index: i32,
}

impl ImaState {
    const ZERO: Self = Self {
        predictor: 0,
        step_index: 0,
    };
}

/// 内置 IMA ADPCM（4 bit/样本）有损后端。
///
/// 每声道维护预测器与步长索引，状态跨帧保持；载荷把所有样本的 4-bit nibble
/// 顺序打包装进字节（高半字节在前，样本总数为奇数时末尾低半字节补 0）。
/// 编解码全程使用整数运算，结果不依赖平台浮点或 libm。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ImaAdpcmBackend {
    config: FrameConfig,
    states: Vec<ImaState>,
}

impl ImaAdpcmBackend {
    /// 构造后端（所有声道的预测器与步长索引从 0 开始）。
    ///
    /// # Errors
    ///
    /// 配置非法时返回 [`FrameError::UnsupportedConfig`]。
    pub fn new(config: FrameConfig) -> Result<Self, FrameError> {
        let config = FrameConfig::new(
            config.sample_rate,
            config.channels,
            config.samples_per_channel,
        )?;
        let states = vec![ImaState::ZERO; usize::from(config.channels)];
        Ok(Self { config, states })
    }

    /// 给定配置下 IMA ADPCM 载荷的字节数：`ceil(sample_count / 2)`。
    #[must_use]
    pub fn payload_bytes(config: &FrameConfig) -> usize {
        config.sample_count().div_ceil(2)
    }

    fn encode_sample(state: &mut ImaState, sample: i16) -> u8 {
        let step = STEP_TABLE[state.step_index as usize];
        let mut diff = i32::from(sample) - state.predictor;
        let mut nibble = 0u8;
        if diff < 0 {
            nibble = 8;
            diff = -diff;
        }
        let mut vpdiff = step >> 3;
        if diff >= step {
            nibble |= 4;
            diff -= step;
            vpdiff += step;
        }
        if diff >= (step >> 1) {
            nibble |= 2;
            diff -= step >> 1;
            vpdiff += step >> 1;
        }
        if diff >= (step >> 2) {
            nibble |= 1;
            vpdiff += step >> 2;
        }
        if nibble & 8 != 0 {
            state.predictor -= vpdiff;
        } else {
            state.predictor += vpdiff;
        }
        state.predictor = state
            .predictor
            .clamp(i32::from(i16::MIN), i32::from(i16::MAX));
        let next_index = state.step_index + INDEX_TABLE[usize::from(nibble)];
        state.step_index = next_index.clamp(0, 88);
        nibble
    }

    fn decode_sample(state: &mut ImaState, nibble: u8) -> i16 {
        let step = STEP_TABLE[state.step_index as usize];
        let mut vpdiff = step >> 3;
        if nibble & 4 != 0 {
            vpdiff += step;
        }
        if nibble & 2 != 0 {
            vpdiff += step >> 1;
        }
        if nibble & 1 != 0 {
            vpdiff += step >> 2;
        }
        if nibble & 8 != 0 {
            state.predictor -= vpdiff;
        } else {
            state.predictor += vpdiff;
        }
        state.predictor = state
            .predictor
            .clamp(i32::from(i16::MIN), i32::from(i16::MAX));
        let next_index = state.step_index + INDEX_TABLE[usize::from(nibble)];
        state.step_index = next_index.clamp(0, 88);
        state.predictor as i16
    }
}

impl LossyBackend for ImaAdpcmBackend {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn format(&self) -> u8 {
        LOSSY_FORMAT_IMA_ADPCM
    }

    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
        if pcm.len() != self.config.sample_count() {
            return Err(BackendError::Failed(IMA_ERR_PAYLOAD_SIZE));
        }
        let channels = usize::from(self.config.channels);
        payload.reserve(Self::payload_bytes(&self.config));
        let mut pending: Option<u8> = None;
        for (index, &sample) in pcm.iter().enumerate() {
            let state = &mut self.states[index % channels];
            let nibble = Self::encode_sample(state, sample);
            if let Some(high) = pending.take() {
                payload.push((high << 4) | nibble);
            } else {
                pending = Some(nibble);
            }
        }
        if let Some(high) = pending {
            payload.push(high << 4);
        }
        Ok(())
    }

    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
        if payload.len() != Self::payload_bytes(&self.config) {
            return Err(BackendError::Failed(IMA_ERR_PAYLOAD_SIZE));
        }
        let total = self.config.sample_count();
        let channels = usize::from(self.config.channels);
        out.reserve(total);
        let mut produced = 0usize;
        'outer: for &byte in payload {
            for nibble in [byte >> 4, byte & 0x0F] {
                if produced >= total {
                    break 'outer;
                }
                let state = &mut self.states[produced % channels];
                out.push(Self::decode_sample(state, nibble));
                produced += 1;
            }
        }
        Ok(())
    }

    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
        out.resize(out.len() + self.config.sample_count(), 0);
        self.states.fill(ImaState::ZERO);
        Ok(())
    }

    fn reset_state(&mut self) {
        self.states.fill(ImaState::ZERO);
    }
}

#[cfg(test)]
#[path = "adapter_tests.rs"]
mod tests;
