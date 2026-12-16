//! Opus 级帧编码接口与 PCM16 参考帧容器。
//!
//! 这一层定义“按固定帧长逐包编解码”的接口与可验证的参考实现，目标是让后续
//! 的真实帧编码器（例如 Opus 适配器）在不改动调用方的前提下接入；本模块
//! **不实现 Opus 位流、不提供有损压缩**，参考实现只是带帧头、序号与 CRC32 的
//! 未压缩 PCM16 分包格式。格式与语义见 `docs/specs/FRAME.md`。

#![forbid(unsafe_code)]

use std::fmt;

/// 参考帧容器魔数。
pub const FRAME_MAGIC: [u8; 4] = *b"YFR1";
/// 参考帧容器版本。
pub const FRAME_VERSION: u8 = 1;
/// 参考帧容器固定头部字节数。
pub const FRAME_HEADER_BYTES: usize = 26;
/// 单帧每声道的最大样本数（传输层上限，覆盖 48 kHz 的 120 ms）。
pub const MAX_FRAME_SAMPLES: u16 = 5760;
/// 参考容器允许的最大采样率。
pub const MAX_SAMPLE_RATE: u32 = 192_000;
/// Opus 类接口认可的采样率集合。
pub const OPUS_CLASS_SAMPLE_RATES: [u32; 5] = [8_000, 12_000, 16_000, 24_000, 48_000];
/// Opus 类接口认可的帧时长（微秒）集合。
pub const OPUS_CLASS_FRAME_US: [u32; 6] = [2_500, 5_000, 10_000, 20_000, 40_000, 60_000];

const FORMAT_PCM16: u8 = 1;
const OFFSET_VERSION: usize = 4;
const OFFSET_FORMAT: usize = 5;
const OFFSET_CHANNELS: usize = 6;
const OFFSET_RESERVED: usize = 7;
const OFFSET_SAMPLE_RATE: usize = 8;
const OFFSET_SAMPLES: usize = 12;
const OFFSET_INDEX: usize = 14;
const OFFSET_PAYLOAD_LEN: usize = 18;
const OFFSET_CRC: usize = 22;

/// 固定帧长配置。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameConfig {
    /// 采样率（Hz）。
    pub sample_rate: u32,
    /// 声道数（1 或 2）。
    pub channels: u8,
    /// 每声道每帧的样本数。
    pub samples_per_channel: u16,
}

impl FrameConfig {
    /// 校验并构造配置。
    ///
    /// # Errors
    ///
    /// 采样率为 0 或超过 [`MAX_SAMPLE_RATE`]、声道数不在 1..=2、每帧样本数为 0
    /// 或超过 [`MAX_FRAME_SAMPLES`] 时返回 [`FrameError::UnsupportedConfig`]。
    pub fn new(
        sample_rate: u32,
        channels: u8,
        samples_per_channel: u16,
    ) -> Result<Self, FrameError> {
        let config = Self {
            sample_rate,
            channels,
            samples_per_channel,
        };
        config.validate()?;
        Ok(config)
    }

    /// 按 Opus 类采样率、声道数与帧时长构造配置。
    ///
    /// 只接受 [`OPUS_CLASS_SAMPLE_RATES`] 与 [`OPUS_CLASS_FRAME_US`] 中的组合，
    /// 并把时长换算为每声道样本数（例如 48 kHz / 20 ms → 960）。
    ///
    /// # Errors
    ///
    /// 组合不在集合内、声道非法或换算结果为零时返回
    /// [`FrameError::UnsupportedConfig`]。
    pub fn opus_class(
        sample_rate: u32,
        channels: u8,
        duration_us: u32,
    ) -> Result<Self, FrameError> {
        if !OPUS_CLASS_SAMPLE_RATES.contains(&sample_rate)
            || !OPUS_CLASS_FRAME_US.contains(&duration_us)
        {
            return Err(FrameError::UnsupportedConfig);
        }
        let total = u64::from(sample_rate) * u64::from(duration_us);
        if total % 1_000_000 != 0 {
            return Err(FrameError::UnsupportedConfig);
        }
        let samples = total / 1_000_000;
        let samples_per_channel =
            u16::try_from(samples).map_err(|_| FrameError::UnsupportedConfig)?;
        Self::new(sample_rate, channels, samples_per_channel)
    }

    /// 一帧总样本数（交错后，含所有声道）。
    #[must_use]
    pub fn sample_count(&self) -> usize {
        usize::from(self.channels) * usize::from(self.samples_per_channel)
    }

    /// 一帧 PCM16 载荷字节数。
    #[must_use]
    pub fn payload_bytes(&self) -> u32 {
        (self.sample_count() * 2) as u32
    }

    fn validate(&self) -> Result<(), FrameError> {
        if self.sample_rate == 0
            || self.sample_rate > MAX_SAMPLE_RATE
            || !(1..=2).contains(&self.channels)
            || self.samples_per_channel == 0
            || self.samples_per_channel > MAX_FRAME_SAMPLES
        {
            return Err(FrameError::UnsupportedConfig);
        }
        Ok(())
    }
}

/// 单帧编解码返回的元信息。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameInfo {
    /// 帧序号（32 位回绕）。
    pub frame_index: u32,
    /// 线上载荷字节数；丢包补偿产生的静音帧为 0。
    pub payload_bytes: u32,
    /// 是否由 [`FrameDecoder::conceal_into`] 产生。
    pub concealed: bool,
}

/// 有损后端适配层报告错误时所在阶段。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BackendStage {
    /// 编码。
    Encode,
    /// 解码。
    Decode,
    /// 丢包补偿。
    Conceal,
}

/// 帧编解码错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum FrameError {
    /// 采样率、声道数或每帧样本数不在支持范围。
    UnsupportedConfig,
    /// 输入 PCM 数量不等于 `channels * samples_per_channel`。
    WrongFrameSize {
        /// 需要的样本数。
        expected: usize,
        /// 实际样本数。
        got: usize,
    },
    /// 数据短于头部或声明的总长度。
    Truncated {
        /// 至少需要的字节数。
        expected: usize,
        /// 实际字节数。
        got: usize,
    },
    /// 魔数不是预期容器魔数（参考容器为 `YFR1`，适配容器为 `YLA1`）。
    BadMagic,
    /// 不支持的容器版本。
    BadVersion(u8),
    /// 不支持的载荷格式。
    BadFormat(u8),
    /// 保留字节非零。
    BadReserved(u8),
    /// 帧头中的采样率/声道数/每帧样本数与解码器配置不一致。
    ConfigMismatch,
    /// 声明的载荷长度与配置计算值不一致。
    PayloadSize {
        /// 配置要求的字节数。
        expected: usize,
        /// 帧头声明的字节数。
        got: usize,
    },
    /// 载荷之后还有多余字节。
    TrailingBytes {
        /// 帧头声明的总字节数。
        expected: usize,
        /// 实际字节数。
        got: usize,
    },
    /// CRC32 校验失败。
    BadCrc {
        /// 帧头中的校验值。
        expected: u32,
        /// 对实际内容重算的校验值。
        got: u32,
    },
    /// 帧序号不是解码器期待的下一个序号。
    OutOfOrder {
        /// 期待的序号。
        expected: u32,
        /// 实际收到的序号。
        got: u32,
    },
    /// 有损编码后端失败；错误码由后端定义（0 保留为“无具体码”）。
    Backend {
        /// 失败发生的阶段。
        stage: BackendStage,
        /// 后端错误码。
        code: u16,
    },
}

impl fmt::Display for FrameError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::UnsupportedConfig => f.write_str("unsupported frame configuration"),
            Self::WrongFrameSize { expected, got } => {
                write!(
                    f,
                    "wrong frame size: expected {expected} samples, got {got}"
                )
            }
            Self::Truncated { expected, got } => {
                write!(
                    f,
                    "truncated frame: expected at least {expected} bytes, got {got}"
                )
            }
            Self::BadMagic => f.write_str("bad frame magic"),
            Self::BadVersion(v) => write!(f, "unsupported frame version {v}"),
            Self::BadFormat(v) => write!(f, "unsupported frame payload format {v}"),
            Self::BadReserved(v) => write!(f, "frame reserved byte must be zero, got {v}"),
            Self::ConfigMismatch => f.write_str("frame configuration does not match decoder"),
            Self::PayloadSize { expected, got } => {
                write!(f, "frame payload size is {got}, expected {expected}")
            }
            Self::TrailingBytes { expected, got } => {
                write!(
                    f,
                    "frame has trailing bytes: expected {expected}, got {got}"
                )
            }
            Self::BadCrc { expected, got } => {
                write!(
                    f,
                    "frame crc mismatch: header {expected:#010x}, computed {got:#010x}"
                )
            }
            Self::OutOfOrder { expected, got } => {
                write!(f, "frame out of order: expected {expected}, got {got}")
            }
            Self::Backend { stage, code } => {
                let name = match stage {
                    BackendStage::Encode => "encode",
                    BackendStage::Decode => "decode",
                    BackendStage::Conceal => "conceal",
                };
                write!(f, "backend error during {name} (code {code:#06x})")
            }
        }
    }
}

impl std::error::Error for FrameError {}

/// 固定帧长编码器接口。
///
/// 实现必须满足：输入长度不合法或编码失败时，不修改 `out`，不推进内部序号。
pub trait FrameEncoder {
    /// 当前帧配置。
    fn config(&self) -> FrameConfig;

    /// 编码一帧并**追加**到 `out`，返回帧元信息与推进后的序号。
    ///
    /// # Errors
    ///
    /// 输入样本数不等于配置帧长，或后端编码失败。
    fn encode_into(&mut self, pcm: &[i16], out: &mut Vec<u8>) -> Result<FrameInfo, FrameError>;

    /// 将帧序号复位到 0（不改变配置）。
    fn reset(&mut self);
}

/// 固定帧长解码器接口。
///
/// 实现必须满足：解码或补偿失败时，不修改 `out`，不推进期待序号。
pub trait FrameDecoder {
    /// 当前帧配置。
    fn config(&self) -> FrameConfig;

    /// 解码一个完整数据包并**追加**到 `out`。
    ///
    /// # Errors
    ///
    /// 数据包畸形、校验失败、配置不匹配、序号不连续或后端解码失败。
    fn decode_into(&mut self, packet: &[u8], out: &mut Vec<i16>) -> Result<FrameInfo, FrameError>;

    /// 为丢失的一帧追加静音补偿（参考实现），并推进期待序号。
    ///
    /// # Errors
    ///
    /// 后端无法生成补偿帧。
    fn conceal_into(&mut self, out: &mut Vec<i16>) -> Result<FrameInfo, FrameError>;

    /// 将期待序号复位到 0（不改变配置）。
    fn reset(&mut self);
}

/// PCM16 参考帧编码器（未压缩，带序号与 CRC32）。
#[derive(Clone, Debug)]
pub struct PcmFrameEncoder {
    config: FrameConfig,
    next_index: u32,
}

impl PcmFrameEncoder {
    /// 从序号 0 开始构造编码器。
    ///
    /// # Errors
    ///
    /// 配置非法时返回 [`FrameError::UnsupportedConfig`]。
    pub fn new(config: FrameConfig) -> Result<Self, FrameError> {
        Self::with_start_index(config, 0)
    }

    /// 从指定序号开始构造编码器。
    ///
    /// # Errors
    ///
    /// 配置非法时返回 [`FrameError::UnsupportedConfig`]。
    pub fn with_start_index(config: FrameConfig, start_index: u32) -> Result<Self, FrameError> {
        config.validate()?;
        Ok(Self {
            config,
            next_index: start_index,
        })
    }

    /// 下一帧将使用的序号。
    #[must_use]
    pub fn next_index(&self) -> u32 {
        self.next_index
    }
}

impl FrameEncoder for PcmFrameEncoder {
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
        let payload_len = self.config.payload_bytes() as usize;
        let mut header = Vec::with_capacity(FRAME_HEADER_BYTES);
        header.extend_from_slice(&FRAME_MAGIC);
        header.push(FRAME_VERSION);
        header.push(FORMAT_PCM16);
        header.push(self.config.channels);
        header.push(0);
        header.extend_from_slice(&self.config.sample_rate.to_le_bytes());
        header.extend_from_slice(&self.config.samples_per_channel.to_le_bytes());
        header.extend_from_slice(&self.next_index.to_le_bytes());
        header.extend_from_slice(&(payload_len as u32).to_le_bytes());
        let mut payload = Vec::with_capacity(payload_len);
        for &sample in pcm {
            payload.extend_from_slice(&sample.to_le_bytes());
        }
        let crc = crc32_parts(&header, &payload);
        header.extend_from_slice(&crc.to_le_bytes());
        out.reserve(FRAME_HEADER_BYTES + payload_len);
        out.extend_from_slice(&header);
        out.extend_from_slice(&payload);
        let frame_index = self.next_index;
        self.next_index = self.next_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index,
            payload_bytes: payload_len as u32,
            concealed: false,
        })
    }

    fn reset(&mut self) {
        self.next_index = 0;
    }
}

/// PCM16 参考帧解码器。
#[derive(Clone, Debug)]
pub struct PcmFrameDecoder {
    config: FrameConfig,
    expected_index: u32,
}

impl PcmFrameDecoder {
    /// 从期待序号 0 开始构造解码器。
    ///
    /// # Errors
    ///
    /// 配置非法时返回 [`FrameError::UnsupportedConfig`]。
    pub fn new(config: FrameConfig) -> Result<Self, FrameError> {
        Self::with_start_index(config, 0)
    }

    /// 从指定期待序号开始构造解码器。
    ///
    /// # Errors
    ///
    /// 配置非法时返回 [`FrameError::UnsupportedConfig`]。
    pub fn with_start_index(config: FrameConfig, start_index: u32) -> Result<Self, FrameError> {
        config.validate()?;
        Ok(Self {
            config,
            expected_index: start_index,
        })
    }

    /// 解码器期待的下一个序号。
    #[must_use]
    pub fn expected_index(&self) -> u32 {
        self.expected_index
    }
}

impl FrameDecoder for PcmFrameDecoder {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn decode_into(&mut self, packet: &[u8], out: &mut Vec<i16>) -> Result<FrameInfo, FrameError> {
        let parsed = parse_packet(packet, &self.config)?;
        if parsed.frame_index != self.expected_index {
            return Err(FrameError::OutOfOrder {
                expected: self.expected_index,
                got: parsed.frame_index,
            });
        }
        let payload = &packet[FRAME_HEADER_BYTES..];
        out.reserve(self.config.sample_count());
        for chunk in payload.chunks_exact(2) {
            out.push(i16::from_le_bytes([chunk[0], chunk[1]]));
        }
        self.expected_index = self.expected_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index: parsed.frame_index,
            payload_bytes: parsed.payload_bytes,
            concealed: false,
        })
    }

    fn conceal_into(&mut self, out: &mut Vec<i16>) -> Result<FrameInfo, FrameError> {
        let frame_index = self.expected_index;
        let count = self.config.sample_count();
        out.resize(out.len() + count, 0);
        self.expected_index = self.expected_index.wrapping_add(1);
        Ok(FrameInfo {
            frame_index,
            payload_bytes: 0,
            concealed: true,
        })
    }

    fn reset(&mut self) {
        self.expected_index = 0;
    }
}

struct ParsedPacket {
    frame_index: u32,
    payload_bytes: u32,
}

fn parse_packet(packet: &[u8], config: &FrameConfig) -> Result<ParsedPacket, FrameError> {
    if packet.len() < FRAME_HEADER_BYTES {
        return Err(FrameError::Truncated {
            expected: FRAME_HEADER_BYTES,
            got: packet.len(),
        });
    }
    if packet[..4] != FRAME_MAGIC {
        return Err(FrameError::BadMagic);
    }
    if packet[OFFSET_VERSION] != FRAME_VERSION {
        return Err(FrameError::BadVersion(packet[OFFSET_VERSION]));
    }
    if packet[OFFSET_FORMAT] != FORMAT_PCM16 {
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
    let expected_payload = config.payload_bytes() as usize;
    if payload_len != expected_payload {
        return Err(FrameError::PayloadSize {
            expected: expected_payload,
            got: payload_len,
        });
    }
    let expected_total = FRAME_HEADER_BYTES + payload_len;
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
    let actual_crc = crc32_parts(&packet[..OFFSET_CRC], &packet[FRAME_HEADER_BYTES..]);
    if actual_crc != expected_crc {
        return Err(FrameError::BadCrc {
            expected: expected_crc,
            got: actual_crc,
        });
    }
    Ok(ParsedPacket {
        frame_index,
        payload_bytes: payload_len as u32,
    })
}

pub(crate) fn crc32_parts(header_prefix: &[u8], payload: &[u8]) -> u32 {
    let crc = crc32_update(0xFFFF_FFFF, header_prefix);
    crc32_update(crc, payload) ^ 0xFFFF_FFFF
}

fn crc32_update(mut crc: u32, bytes: &[u8]) -> u32 {
    for &byte in bytes {
        crc ^= u32::from(byte);
        for _ in 0..8 {
            let mask = (crc & 1).wrapping_neg();
            crc = (crc >> 1) ^ (0xEDB8_8320 & mask);
        }
    }
    crc
}

#[cfg(test)]
mod tests {
    use super::*;

    fn config_48k_stereo() -> FrameConfig {
        FrameConfig::new(48_000, 2, 4).unwrap()
    }

    fn encode_one(encoder: &mut PcmFrameEncoder, pcm: &[i16]) -> Vec<u8> {
        let mut out = Vec::new();
        encoder.encode_into(pcm, &mut out).unwrap();
        out
    }

    #[test]
    fn crc32_known_vectors() {
        let check = crc32_parts(b"", b"123456789");
        assert_eq!(check, 0xCBF4_3926);
        assert_eq!(
            crc32_parts(b"", b"The quick brown fox jumps over the lazy dog"),
            0x414F_A339
        );
    }

    #[test]
    fn config_validation_and_opus_class_presets() {
        assert!(FrameConfig::new(48_000, 0, 960).is_err());
        assert!(FrameConfig::new(48_000, 3, 960).is_err());
        assert!(FrameConfig::new(0, 1, 960).is_err());
        assert!(FrameConfig::new(MAX_SAMPLE_RATE + 1, 1, 960).is_err());
        assert!(FrameConfig::new(48_000, 1, 0).is_err());
        assert!(FrameConfig::new(48_000, 1, MAX_FRAME_SAMPLES + 1).is_err());

        let cfg = FrameConfig::opus_class(48_000, 2, 20_000).unwrap();
        assert_eq!(cfg.samples_per_channel, 960);
        assert_eq!(cfg.sample_count(), 1920);
        assert_eq!(cfg.payload_bytes(), 3840);
        assert_eq!(
            FrameConfig::opus_class(8_000, 1, 2_500)
                .unwrap()
                .samples_per_channel,
            20
        );
        assert_eq!(
            FrameConfig::opus_class(48_000, 1, 60_000)
                .unwrap()
                .samples_per_channel,
            2880
        );
        assert_eq!(
            FrameConfig::opus_class(44_100, 1, 20_000),
            Err(FrameError::UnsupportedConfig)
        );
        assert_eq!(
            FrameConfig::opus_class(48_000, 1, 15_000),
            Err(FrameError::UnsupportedConfig)
        );
    }

    #[test]
    fn pcm_frame_roundtrip_and_sequence() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let mut decoder = PcmFrameDecoder::new(config).unwrap();
        let mut packets = Vec::new();
        for i in 0..3i16 {
            let pcm: Vec<i16> = (0..config.sample_count() as i16)
                .map(|j| (i * 100 + j).wrapping_mul(37))
                .collect();
            let mut packet = Vec::new();
            let info = encoder.encode_into(&pcm, &mut packet).unwrap();
            assert_eq!(info.frame_index, u32::from(i as u16));
            assert_eq!(info.payload_bytes, 16);
            assert!(!info.concealed);
            assert_eq!(packet.len(), FRAME_HEADER_BYTES + 16);
            packets.push((pcm, packet));
        }
        assert_eq!(encoder.next_index(), 3);
        let mut decoded = Vec::new();
        for (i, (pcm, packet)) in packets.iter().enumerate() {
            let before = decoded.len();
            let info = decoder.decode_into(packet, &mut decoded).unwrap();
            assert_eq!(info.frame_index, i as u32);
            assert_eq!(info.payload_bytes, 16);
            assert!(!info.concealed);
            assert_eq!(&decoded[before..], pcm.as_slice());
        }
        assert_eq!(decoder.expected_index(), 3);
    }

    #[test]
    fn encoder_rejects_wrong_size_without_side_effects() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let mut out = b"prefix".to_vec();
        let err = encoder.encode_into(&[0, 1, 2], &mut out).unwrap_err();
        assert_eq!(
            err,
            FrameError::WrongFrameSize {
                expected: 8,
                got: 3
            }
        );
        assert_eq!(out, b"prefix");
        assert_eq!(encoder.next_index(), 0);

        let info = encoder.encode_into(&[0; 8], &mut out).unwrap();
        assert_eq!(info.frame_index, 0);
        assert_eq!(encoder.next_index(), 1);
        assert!(out.len() > b"prefix".len());
    }

    #[test]
    fn decoder_rejects_corruption_and_order_errors_without_side_effects() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let mut decoder = PcmFrameDecoder::new(config).unwrap();
        let pcm: Vec<i16> = (0..8).collect();
        let packet = encode_one(&mut encoder, &pcm);
        let next_packet = encode_one(&mut encoder, &[9; 8]);

        let mut corrupt = packet.clone();
        let last = corrupt.len() - 1;
        corrupt[last] ^= 0x01;
        let mut out = vec![7i16];
        let err = decoder.decode_into(&corrupt, &mut out).unwrap_err();
        assert!(matches!(err, FrameError::BadCrc { .. }), "{err:?}");
        assert_eq!(out, vec![7]);
        assert_eq!(decoder.expected_index(), 0);

        decoder.decode_into(&packet, &mut out).unwrap();
        let before = out.clone();
        let err = decoder.decode_into(&packet, &mut out).unwrap_err();
        assert_eq!(
            err,
            FrameError::OutOfOrder {
                expected: 1,
                got: 0
            }
        );
        assert_eq!(out, before);
        assert_eq!(decoder.expected_index(), 1);

        decoder.decode_into(&next_packet, &mut out).unwrap();
        assert_eq!(out.len(), 1 + 8 + 8);
        assert!(out[13..].iter().all(|&x| x == 9));
    }

    #[test]
    fn decoder_rejects_malformed_headers() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let decoder = PcmFrameDecoder::new(config).unwrap();
        let packet = encode_one(&mut encoder, &[1, 2, 3, 4, 5, 6, 7, 8]);
        let mut out = Vec::new();

        let mut p = packet.clone();
        p[0] = b'X';
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::BadMagic
        );

        let mut p = packet.clone();
        p[OFFSET_VERSION] = 2;
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::BadVersion(2)
        );

        let mut p = packet.clone();
        p[OFFSET_FORMAT] = 9;
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::BadFormat(9)
        );

        let mut p = packet.clone();
        p[OFFSET_RESERVED] = 1;
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::BadReserved(1)
        );

        let mut p = packet.clone();
        p[OFFSET_CHANNELS] = 1;
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::ConfigMismatch
        );

        let mut p = packet.clone();
        p[OFFSET_SAMPLE_RATE..OFFSET_SAMPLE_RATE + 4].copy_from_slice(&44_100u32.to_le_bytes());
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::ConfigMismatch
        );

        let mut p = packet.clone();
        p[OFFSET_SAMPLES..OFFSET_SAMPLES + 2].copy_from_slice(&5u16.to_le_bytes());
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::ConfigMismatch
        );

        let mut p = packet.clone();
        p[OFFSET_PAYLOAD_LEN..OFFSET_PAYLOAD_LEN + 4].copy_from_slice(&18u32.to_le_bytes());
        assert_eq!(
            decoder.clone().decode_into(&p, &mut out).unwrap_err(),
            FrameError::PayloadSize {
                expected: 16,
                got: 18
            }
        );

        let mut short = packet.clone();
        short.pop();
        assert_eq!(
            decoder.clone().decode_into(&short, &mut out).unwrap_err(),
            FrameError::Truncated {
                expected: FRAME_HEADER_BYTES + 16,
                got: FRAME_HEADER_BYTES + 15
            }
        );
        assert_eq!(
            decoder
                .clone()
                .decode_into(&packet[..10], &mut out)
                .unwrap_err(),
            FrameError::Truncated {
                expected: FRAME_HEADER_BYTES,
                got: 10
            }
        );

        let mut long = packet.clone();
        long.push(0);
        assert_eq!(
            decoder.clone().decode_into(&long, &mut out).unwrap_err(),
            FrameError::TrailingBytes {
                expected: FRAME_HEADER_BYTES + 16,
                got: FRAME_HEADER_BYTES + 17
            }
        );
        assert!(out.is_empty());
    }

    #[test]
    fn conceal_emits_silence_and_keeps_sequence_continuous() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let mut decoder = PcmFrameDecoder::new(config).unwrap();
        let p0 = encode_one(&mut encoder, &[1; 8]);
        let _lost = encode_one(&mut encoder, &[2; 8]);
        let p2 = encode_one(&mut encoder, &[3; 8]);

        let mut out = Vec::new();
        decoder.decode_into(&p0, &mut out).unwrap();
        let info = decoder.conceal_into(&mut out).unwrap();
        assert_eq!(
            info,
            FrameInfo {
                frame_index: 1,
                payload_bytes: 0,
                concealed: true
            }
        );
        assert_eq!(out.len(), 16);
        assert!(out[8..].iter().all(|&x| x == 0));
        decoder.decode_into(&p2, &mut out).unwrap();
        assert_eq!(out.len(), 24);
        assert!(out[16..].iter().all(|&x| x == 3));
        assert_eq!(decoder.expected_index(), 3);
    }

    #[test]
    fn reset_and_start_index_rewind_or_resume_sequence() {
        let config = config_48k_stereo();
        let mut encoder = PcmFrameEncoder::new(config).unwrap();
        let p0 = encode_one(&mut encoder, &[4; 8]);
        encoder.reset();
        assert_eq!(encoder.next_index(), 0);
        let p0_again = encode_one(&mut encoder, &[4; 8]);
        assert_eq!(p0, p0_again);

        let mut decoder = PcmFrameDecoder::new(config).unwrap();
        let mut out = Vec::new();
        decoder.decode_into(&p0, &mut out).unwrap();
        decoder.reset();
        decoder.decode_into(&p0_again, &mut out).unwrap();

        let mut enc10 = PcmFrameEncoder::with_start_index(config, 10).unwrap();
        let mut dec10 = PcmFrameDecoder::with_start_index(config, 10).unwrap();
        let p10 = encode_one(&mut enc10, &[5; 8]);
        let info = dec10.decode_into(&p10, &mut out).unwrap();
        assert_eq!(info.frame_index, 10);
        assert_eq!(dec10.expected_index(), 11);

        let mut enc_max = PcmFrameEncoder::with_start_index(config, u32::MAX).unwrap();
        let mut dec_max = PcmFrameDecoder::with_start_index(config, u32::MAX).unwrap();
        let p_max = encode_one(&mut enc_max, &[6; 8]);
        let p_wrap = encode_one(&mut enc_max, &[7; 8]);
        dec_max.decode_into(&p_max, &mut out).unwrap();
        let info = dec_max.decode_into(&p_wrap, &mut out).unwrap();
        assert_eq!(info.frame_index, 0);
        assert_eq!(dec_max.expected_index(), 1);
    }
}
