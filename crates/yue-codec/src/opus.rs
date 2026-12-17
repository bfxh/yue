//! Opus 外部适配器骨架（feature = `external-backend`）。
//!
//! 本模块**不实现 Opus 位流**，只把 Opus 的合法采样率/帧时长约束固化成
//! [`OpusConfig`]，并提供 fail-closed 的 [`OpusSkeletonFactory`]：它可以通过
//! [`crate::external::open_encoder`] / `open_decoder` 打开，但任何实际编解码调用
//! 都返回稳定错误码 [`OPUS_ERR_NOT_LINKED`]。真实 Opus 后端实现
//! [`ExternalBackendFactory`] 后即可替换该骨架，容器、CRC、序号和错误映射不变。
//! 规范见 `docs/specs/ADAPTER.md`。

#![forbid(unsafe_code)]

use crate::adapter::{BackendError, LossyBackend};
use crate::external::{is_external_format, ExternalBackendFactory, ExternalFormat};
use crate::frame::{FrameConfig, FrameError, OPUS_CLASS_FRAME_US, OPUS_CLASS_SAMPLE_RATES};

/// 骨架占用的外部格式号（保留区间 `64..=255` 内，真实 Opus 接入约定可沿用）。
pub const OPUS_SKELETON_FORMAT: u8 = 240;
/// 尚未链接真实 Opus 后端时所有编解码/补偿调用返回的错误码。
pub const OPUS_ERR_NOT_LINKED: u16 = 0xFF01;

/// 经验证的 Opus 类帧配置（采样率、声道、帧时长）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpusConfig {
    config: FrameConfig,
    duration_us: u32,
}

impl OpusConfig {
    /// 构造 Opus 类配置，只接受标准采样率与帧时长组合。
    ///
    /// # Errors
    ///
    /// 组合不在 `OPUS_CLASS_SAMPLE_RATES` / `OPUS_CLASS_FRAME_US` 内或声道非法时
    /// 返回 [`FrameError::UnsupportedConfig`]。
    pub fn new(sample_rate: u32, channels: u8, duration_us: u32) -> Result<Self, FrameError> {
        if !OPUS_CLASS_SAMPLE_RATES.contains(&sample_rate)
            || !OPUS_CLASS_FRAME_US.contains(&duration_us)
        {
            return Err(FrameError::UnsupportedConfig);
        }
        let config = FrameConfig::opus_class(sample_rate, channels, duration_us)?;
        Ok(Self {
            config,
            duration_us,
        })
    }

    /// 从已有的合法 `FrameConfig` 反推 Opus 帧时长。
    ///
    /// # Errors
    ///
    /// 配置不匹配任何标准 Opus 时长时返回 [`FrameError::UnsupportedConfig`]。
    pub fn from_config(config: FrameConfig) -> Result<Self, FrameError> {
        for duration_us in OPUS_CLASS_FRAME_US {
            if FrameConfig::opus_class(config.sample_rate, config.channels, duration_us).ok()
                == Some(config)
            {
                return Ok(Self {
                    config,
                    duration_us,
                });
            }
        }
        Err(FrameError::UnsupportedConfig)
    }

    /// 对应的固定帧配置。
    #[must_use]
    pub const fn config(self) -> FrameConfig {
        self.config
    }

    /// 帧时长（微秒）。
    #[must_use]
    pub const fn duration_us(self) -> u32 {
        self.duration_us
    }
}

struct SkeletonBackend {
    config: FrameConfig,
    format: u8,
}

impl LossyBackend for SkeletonBackend {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn format(&self) -> u8 {
        self.format
    }

    fn encode_payload(&mut self, _pcm: &[i16], _payload: &mut Vec<u8>) -> Result<(), BackendError> {
        Err(BackendError::Failed(OPUS_ERR_NOT_LINKED))
    }

    fn decode_payload(&mut self, _payload: &[u8], _out: &mut Vec<i16>) -> Result<(), BackendError> {
        Err(BackendError::Failed(OPUS_ERR_NOT_LINKED))
    }

    fn conceal_payload(&mut self, _out: &mut Vec<i16>) -> Result<(), BackendError> {
        Err(BackendError::Failed(OPUS_ERR_NOT_LINKED))
    }

    fn reset_state(&mut self) {}
}

/// fail-closed 的 Opus 工厂骨架：只支持声明的帧配置，调用必报未链接错误。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OpusSkeletonFactory {
    config: OpusConfig,
    format: ExternalFormat,
}

impl OpusSkeletonFactory {
    /// 构造骨架工厂。
    ///
    /// # Errors
    ///
    /// 保留格式号不在外部区间时返回 [`FrameError::UnsupportedConfig`]（常量 `240`
    /// 恒合法，此错误仅用于保持通用构造约束）。
    pub fn new(config: OpusConfig) -> Result<Self, FrameError> {
        if !is_external_format(OPUS_SKELETON_FORMAT) {
            return Err(FrameError::UnsupportedConfig);
        }
        Ok(Self {
            config,
            format: ExternalFormat::new(OPUS_SKELETON_FORMAT)?,
        })
    }

    /// 工厂声明的 Opus 配置。
    #[must_use]
    pub const fn opus_config(self) -> OpusConfig {
        self.config
    }
}

impl ExternalBackendFactory for OpusSkeletonFactory {
    fn format(&self) -> ExternalFormat {
        self.format
    }

    fn supports(&self, config: FrameConfig) -> bool {
        config == self.config.config()
    }

    fn create_encoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
        if !self.supports(config) {
            return Err(FrameError::UnsupportedConfig);
        }
        Ok(Box::new(SkeletonBackend {
            config,
            format: self.format.get(),
        }))
    }

    fn create_decoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
        self.create_encoder(config)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::external::{open_decoder, open_encoder};
    use crate::frame::BackendStage;
    use crate::frame::{FrameDecoder, FrameEncoder};

    #[test]
    fn opus_config_enforces_legal_rates_and_durations() {
        let c = OpusConfig::new(48_000, 2, 20_000).unwrap();
        assert_eq!(c.config().sample_count(), 1920);
        assert_eq!(c.duration_us(), 20_000);
        assert_eq!(OpusConfig::from_config(c.config()).unwrap(), c);
        assert_eq!(
            OpusConfig::new(44_100, 1, 20_000),
            Err(FrameError::UnsupportedConfig)
        );
        assert_eq!(
            OpusConfig::new(48_000, 1, 30_000),
            Err(FrameError::UnsupportedConfig)
        );
        let non_opus = FrameConfig::new(48_000, 1, 100).unwrap();
        assert_eq!(
            OpusConfig::from_config(non_opus),
            Err(FrameError::UnsupportedConfig)
        );
    }

    #[test]
    fn opus_skeleton_fails_closed_without_touching_outputs() {
        let oc = OpusConfig::new(48_000, 1, 20_000).unwrap();
        let factory = OpusSkeletonFactory::new(oc).unwrap();
        assert_eq!(factory.format().get(), OPUS_SKELETON_FORMAT);
        let mut enc = open_encoder(&factory, oc.config()).unwrap();
        let mut packet = Vec::new();
        assert_eq!(
            enc.encode_into(&[0i16; 960], &mut packet),
            Err(FrameError::Backend {
                stage: BackendStage::Encode,
                code: OPUS_ERR_NOT_LINKED,
            })
        );
        assert!(packet.is_empty());
        let mut dec = open_decoder(&factory, oc.config()).unwrap();
        let payload = [1u8, 2, 3];
        let prefix = crate::lossy_wire::encode_prefix(oc.config(), OPUS_SKELETON_FORMAT, 0, 3);
        let crc = crate::frame::crc32_parts(&prefix, &payload);
        let header = crate::lossy_wire::encode_header(oc.config(), OPUS_SKELETON_FORMAT, 0, 3, crc);
        let mut packet = header.to_vec();
        packet.extend_from_slice(&payload);
        let mut out = Vec::new();
        assert_eq!(
            dec.decode_into(&packet, &mut out),
            Err(FrameError::Backend {
                stage: BackendStage::Decode,
                code: OPUS_ERR_NOT_LINKED,
            })
        );
        assert!(out.is_empty());
        let mut conceal = Vec::new();
        assert_eq!(
            dec.conceal_into(&mut conceal),
            Err(FrameError::Backend {
                stage: BackendStage::Conceal,
                code: OPUS_ERR_NOT_LINKED,
            })
        );
        assert!(conceal.is_empty());
        let other = OpusConfig::new(24_000, 1, 20_000).unwrap();
        assert!(open_encoder(&factory, other.config()).is_err());
    }
}
