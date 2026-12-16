//! `YLA1` 有损适配容器头部的纯字节编解码与逐字段校验。
//!
//! 这里不持有状态、不做 IO：输入字节切片，输出解析后的 [`LossyHeader`] 或
//! [`FrameError`]。上层适配器只负责按固定顺序调用这些校验函数，便于后续做
//! 字节层精化证明。布局见 `docs/specs/ADAPTER.md`。

#![forbid(unsafe_code)]

use crate::frame::{crc32_parts, FrameConfig, FrameError};

/// 适配容器魔数。
pub const LOSSY_MAGIC: [u8; 4] = *b"YLA1";
/// 适配容器版本。
pub const LOSSY_VERSION: u8 = 1;
/// 头部中 CRC32 之前的字节数（magic 到 payload_len）。
pub const LOSSY_PREFIX_BYTES: usize = 22;
/// 适配容器固定头部字节数（前缀 22 字节 + CRC32 4 字节）。
pub const LOSSY_HEADER_BYTES: usize = 26;

/// `magic` 字段起始偏移。
pub const LOSSY_OFFSET_MAGIC: usize = 0;
/// `version` 字段偏移。
pub const LOSSY_OFFSET_VERSION: usize = 4;
/// `format` 字段偏移。
pub const LOSSY_OFFSET_FORMAT: usize = 5;
/// `channels` 字段偏移。
pub const LOSSY_OFFSET_CHANNELS: usize = 6;
/// `reserved` 字段偏移。
pub const LOSSY_OFFSET_RESERVED: usize = 7;
/// `sample_rate` 字段偏移（4 字节小端）。
pub const LOSSY_OFFSET_SAMPLE_RATE: usize = 8;
/// `samples_per_channel` 字段偏移（2 字节小端）。
pub const LOSSY_OFFSET_SAMPLES: usize = 12;
/// `frame_index` 字段偏移（4 字节小端）。
pub const LOSSY_OFFSET_FRAME_INDEX: usize = 14;
/// `payload_len` 字段偏移（4 字节小端）。
pub const LOSSY_OFFSET_PAYLOAD_LEN: usize = 18;
/// `crc32` 字段偏移（4 字节小端）。
pub const LOSSY_OFFSET_CRC: usize = 22;

/// 解析后的 `YLA1` 固定头部字段。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LossyHeader {
    /// 魔数（合法值为 [`LOSSY_MAGIC`]）。
    pub magic: [u8; 4],
    /// 容器版本（合法值为 [`LOSSY_VERSION`]）。
    pub version: u8,
    /// 后端格式号（由 [`crate::adapter::LossyBackend::format`] 定义）。
    pub format: u8,
    /// 声道数（1 或 2）。
    pub channels: u8,
    /// 保留字节（必须为 0）。
    pub reserved: u8,
    /// 采样率（Hz）。
    pub sample_rate: u32,
    /// 每声道每帧样本数。
    pub samples_per_channel: u16,
    /// 帧序号（32 位回绕）。
    pub frame_index: u32,
    /// 载荷字节数。
    pub payload_len: u32,
    /// 对前缀与载荷拼接结果计算的 CRC32。
    pub crc32: u32,
}

/// 编码 `YLA1` 固定头部的 22 字节前缀（不含 CRC32）。
#[must_use]
pub fn encode_prefix(
    config: FrameConfig,
    format: u8,
    frame_index: u32,
    payload_len: u32,
) -> [u8; LOSSY_PREFIX_BYTES] {
    let mut prefix = [0u8; LOSSY_PREFIX_BYTES];
    prefix[LOSSY_OFFSET_MAGIC..LOSSY_OFFSET_MAGIC + 4].copy_from_slice(&LOSSY_MAGIC);
    prefix[LOSSY_OFFSET_VERSION] = LOSSY_VERSION;
    prefix[LOSSY_OFFSET_FORMAT] = format;
    prefix[LOSSY_OFFSET_CHANNELS] = config.channels;
    prefix[LOSSY_OFFSET_RESERVED] = 0;
    prefix[LOSSY_OFFSET_SAMPLE_RATE..LOSSY_OFFSET_SAMPLE_RATE + 4]
        .copy_from_slice(&config.sample_rate.to_le_bytes());
    prefix[LOSSY_OFFSET_SAMPLES..LOSSY_OFFSET_SAMPLES + 2]
        .copy_from_slice(&config.samples_per_channel.to_le_bytes());
    prefix[LOSSY_OFFSET_FRAME_INDEX..LOSSY_OFFSET_FRAME_INDEX + 4]
        .copy_from_slice(&frame_index.to_le_bytes());
    prefix[LOSSY_OFFSET_PAYLOAD_LEN..LOSSY_OFFSET_PAYLOAD_LEN + 4]
        .copy_from_slice(&payload_len.to_le_bytes());
    prefix
}

/// 编码完整的 26 字节 `YLA1` 头部（前缀 + CRC32）。
#[must_use]
pub fn encode_header(
    config: FrameConfig,
    format: u8,
    frame_index: u32,
    payload_len: u32,
    crc32: u32,
) -> [u8; LOSSY_HEADER_BYTES] {
    let prefix = encode_prefix(config, format, frame_index, payload_len);
    let mut header = [0u8; LOSSY_HEADER_BYTES];
    header[..LOSSY_PREFIX_BYTES].copy_from_slice(&prefix);
    header[LOSSY_OFFSET_CRC..LOSSY_OFFSET_CRC + 4].copy_from_slice(&crc32.to_le_bytes());
    header
}

/// 读取固定头部字段；只检查长度，不校验字段取值。
///
/// # Errors
///
/// `bytes` 短于 [`LOSSY_HEADER_BYTES`] 时返回 [`FrameError::Truncated`]。
pub fn read_header(bytes: &[u8]) -> Result<LossyHeader, FrameError> {
    if bytes.len() < LOSSY_HEADER_BYTES {
        return Err(FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES,
            got: bytes.len(),
        });
    }
    Ok(LossyHeader {
        magic: [
            bytes[LOSSY_OFFSET_MAGIC],
            bytes[LOSSY_OFFSET_MAGIC + 1],
            bytes[LOSSY_OFFSET_MAGIC + 2],
            bytes[LOSSY_OFFSET_MAGIC + 3],
        ],
        version: bytes[LOSSY_OFFSET_VERSION],
        format: bytes[LOSSY_OFFSET_FORMAT],
        channels: bytes[LOSSY_OFFSET_CHANNELS],
        reserved: bytes[LOSSY_OFFSET_RESERVED],
        sample_rate: read_u32_le(bytes, LOSSY_OFFSET_SAMPLE_RATE),
        samples_per_channel: read_u16_le(bytes, LOSSY_OFFSET_SAMPLES),
        frame_index: read_u32_le(bytes, LOSSY_OFFSET_FRAME_INDEX),
        payload_len: read_u32_le(bytes, LOSSY_OFFSET_PAYLOAD_LEN),
        crc32: read_u32_le(bytes, LOSSY_OFFSET_CRC),
    })
}

/// 校验魔数。
///
/// # Errors
///
/// 魔数不等于 [`LOSSY_MAGIC`] 时返回 [`FrameError::BadMagic`]。
pub fn validate_magic(header: &LossyHeader) -> Result<(), FrameError> {
    if header.magic == LOSSY_MAGIC {
        Ok(())
    } else {
        Err(FrameError::BadMagic)
    }
}

/// 校验容器版本。
///
/// # Errors
///
/// 版本不等于 [`LOSSY_VERSION`] 时返回 [`FrameError::BadVersion`]。
pub fn validate_version(header: &LossyHeader) -> Result<(), FrameError> {
    if header.version == LOSSY_VERSION {
        Ok(())
    } else {
        Err(FrameError::BadVersion(header.version))
    }
}

/// 校验后端格式号与解码器期待值一致。
///
/// # Errors
///
/// 不一致时返回 [`FrameError::BadFormat`]。
pub fn validate_format(header: &LossyHeader, expected_format: u8) -> Result<(), FrameError> {
    if header.format == expected_format {
        Ok(())
    } else {
        Err(FrameError::BadFormat(header.format))
    }
}

/// 校验保留字节为零。
///
/// # Errors
///
/// 非零时返回 [`FrameError::BadReserved`]。
pub fn validate_reserved(header: &LossyHeader) -> Result<(), FrameError> {
    if header.reserved == 0 {
        Ok(())
    } else {
        Err(FrameError::BadReserved(header.reserved))
    }
}

/// 校验头内配置字段与解码器配置一致。
///
/// # Errors
///
/// 声道数、采样率或每声道样本数任一不一致时返回 [`FrameError::ConfigMismatch`]。
pub fn validate_config(header: &LossyHeader, config: &FrameConfig) -> Result<(), FrameError> {
    if header.channels == config.channels
        && header.sample_rate == config.sample_rate
        && header.samples_per_channel == config.samples_per_channel
    {
        Ok(())
    } else {
        Err(FrameError::ConfigMismatch)
    }
}

/// 校验数据包总长度恰好等于 `26 + payload_len`。
///
/// # Errors
///
/// 加法溢出或短于声明总长时返回 [`FrameError::Truncated`]；长于声明总长时返回
/// [`FrameError::TrailingBytes`]。
pub fn check_packet_len(packet_len: usize, payload_len: u32) -> Result<usize, FrameError> {
    let expected_total =
        LOSSY_HEADER_BYTES
            .checked_add(payload_len as usize)
            .ok_or(FrameError::Truncated {
                expected: usize::MAX,
                got: packet_len,
            })?;
    if packet_len < expected_total {
        return Err(FrameError::Truncated {
            expected: expected_total,
            got: packet_len,
        });
    }
    if packet_len > expected_total {
        return Err(FrameError::TrailingBytes {
            expected: expected_total,
            got: packet_len,
        });
    }
    Ok(expected_total)
}

/// 校验 CRC32 与头部声明值一致。
///
/// # Errors
///
/// 重算值与 `expected_crc` 不一致时返回 [`FrameError::BadCrc`]。
pub fn verify_crc(prefix: &[u8], payload: &[u8], expected_crc: u32) -> Result<(), FrameError> {
    let actual_crc = crc32_parts(prefix, payload);
    if actual_crc == expected_crc {
        Ok(())
    } else {
        Err(FrameError::BadCrc {
            expected: expected_crc,
            got: actual_crc,
        })
    }
}

fn read_u16_le(bytes: &[u8], offset: usize) -> u16 {
    u16::from_le_bytes([bytes[offset], bytes[offset + 1]])
}

fn read_u32_le(bytes: &[u8], offset: usize) -> u32 {
    u32::from_le_bytes([
        bytes[offset],
        bytes[offset + 1],
        bytes[offset + 2],
        bytes[offset + 3],
    ])
}

#[cfg(test)]
mod tests {
    use super::*;

    fn header(version: u8) -> LossyHeader {
        LossyHeader {
            magic: LOSSY_MAGIC,
            version,
            format: 1,
            channels: 2,
            reserved: 0,
            sample_rate: 48_000,
            samples_per_channel: 960,
            frame_index: 7,
            payload_len: 1920,
            crc32: 0x1234_5678,
        }
    }

    #[test]
    fn encoded_prefix_matches_fixed_offsets() {
        let config = FrameConfig::new(48_000, 2, 960).unwrap();
        let bytes = encode_header(config, 200, 0x1122_3344, 0x5566_7788, 0x99AA_BBCC);
        assert_eq!(&bytes[0..4], b"YLA1");
        assert_eq!(bytes[4], LOSSY_VERSION);
        assert_eq!(bytes[5], 200);
        assert_eq!(bytes[6], 2);
        assert_eq!(bytes[7], 0);
        assert_eq!(&bytes[8..12], &48_000u32.to_le_bytes());
        assert_eq!(&bytes[12..14], &960u16.to_le_bytes());
        assert_eq!(&bytes[14..18], &0x1122_3344u32.to_le_bytes());
        assert_eq!(&bytes[18..22], &0x5566_7788u32.to_le_bytes());
        assert_eq!(&bytes[22..26], &0x99AA_BBCCu32.to_le_bytes());
    }

    #[test]
    fn read_header_roundtrips_encoded_fields() {
        let config = FrameConfig::new(16_000, 1, 320).unwrap();
        let bytes = encode_header(config, 77, u32::MAX, 160, 0xDEAD_BEEF);
        let parsed = read_header(&bytes).unwrap();
        assert_eq!(
            parsed,
            LossyHeader {
                magic: LOSSY_MAGIC,
                version: LOSSY_VERSION,
                format: 77,
                channels: 1,
                reserved: 0,
                sample_rate: 16_000,
                samples_per_channel: 320,
                frame_index: u32::MAX,
                payload_len: 160,
                crc32: 0xDEAD_BEEF,
            }
        );
    }

    #[test]
    fn validators_report_expected_variants() {
        let config = FrameConfig::new(48_000, 2, 960).unwrap();
        let mut h = header(LOSSY_VERSION);
        assert!(validate_magic(&h).is_ok());
        let mut bad = h;
        bad.magic[0] = b'X';
        assert_eq!(validate_magic(&bad), Err(FrameError::BadMagic));
        assert_eq!(validate_version(&h), Ok(()));
        h.version = 9;
        assert_eq!(validate_version(&h), Err(FrameError::BadVersion(9)));
        h = header(LOSSY_VERSION);
        h.format = 2;
        assert_eq!(validate_format(&h, 1), Err(FrameError::BadFormat(2)));
        h = header(LOSSY_VERSION);
        h.reserved = 3;
        assert_eq!(validate_reserved(&h), Err(FrameError::BadReserved(3)));
        h = header(LOSSY_VERSION);
        h.samples_per_channel = 961;
        assert_eq!(
            validate_config(&h, &config),
            Err(FrameError::ConfigMismatch)
        );
    }

    #[test]
    fn packet_length_check_handles_boundaries_and_overflow() {
        assert_eq!(check_packet_len(26, 0), Ok(26));
        assert_eq!(check_packet_len(30, 4), Ok(30));
        assert_eq!(
            check_packet_len(25, 0),
            Err(FrameError::Truncated {
                expected: 26,
                got: 25
            })
        );
        assert_eq!(
            check_packet_len(31, 4),
            Err(FrameError::TrailingBytes {
                expected: 30,
                got: 31
            })
        );
        assert!(matches!(
            check_packet_len(26, u32::MAX),
            Err(FrameError::Truncated { .. })
        ));
    }
}
