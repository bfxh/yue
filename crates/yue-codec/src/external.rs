//! 外部有损后端接入骨架（Cargo feature = `external-backend`）。
//!
//! 本模块只提供格式号保留区间、工厂 trait 与打开适配器的纯安全 Rust 入口；
//! 不链接、不捆绑、不实现任何第三方编解码器。外部 crate 实现
//! [`ExternalBackendFactory`] 后，通过 [`open_encoder`] / [`open_decoder`] 接入既有
//! `YLA1` 容器、CRC32、序号与错误映射。规范见 `docs/specs/ADAPTER.md`。
//!
//! # Example
//!
//! 下面是一个只用于说明接口的最小“低 8 位直通”后端；真实外部后端应保持
//! 载荷长度与 `decode_payload` 输出样本数满足 [`LossyBackend`] 约定。
//!
//! ```
//! use yue_codec::external::{open_encoder, ExternalBackendFactory, ExternalFormat};
//! use yue_codec::{BackendError, FrameConfig, FrameEncoder, LossyBackend};
//!
//! struct ByteBackend {
//!     config: FrameConfig,
//! }
//!
//! impl LossyBackend for ByteBackend {
//!     fn config(&self) -> FrameConfig {
//!         self.config
//!     }
//!
//!     fn format(&self) -> u8 {
//!         200
//!     }
//!
//!     fn encode_payload(
//!         &mut self,
//!         pcm: &[i16],
//!         payload: &mut Vec<u8>,
//!     ) -> Result<(), BackendError> {
//!         for &sample in pcm {
//!             payload.push(sample as i8 as u8);
//!         }
//!         Ok(())
//!     }
//!
//!     fn decode_payload(
//!         &mut self,
//!         payload: &[u8],
//!         out: &mut Vec<i16>,
//!     ) -> Result<(), BackendError> {
//!         for &byte in payload {
//!             out.push(i16::from(byte as i8));
//!         }
//!         Ok(())
//!     }
//!
//!     fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
//!         out.extend(std::iter::repeat_n(0i16, self.config.sample_count()));
//!         Ok(())
//!     }
//!
//!     fn reset_state(&mut self) {}
//! }
//!
//! struct Factory {
//!     format: ExternalFormat,
//! }
//!
//! impl ExternalBackendFactory for Factory {
//!     fn format(&self) -> ExternalFormat {
//!         self.format
//!     }
//!
//!     fn supports(&self, config: FrameConfig) -> bool {
//!         config.sample_rate == 8_000 && config.channels == 1
//!     }
//!
//!     fn create_encoder(
//!         &self,
//!         config: FrameConfig,
//!     ) -> Result<Box<dyn LossyBackend>, yue_codec::FrameError> {
//!         Ok(Box::new(ByteBackend { config }))
//!     }
//!
//!     fn create_decoder(
//!         &self,
//!         config: FrameConfig,
//!     ) -> Result<Box<dyn LossyBackend>, yue_codec::FrameError> {
//!         Ok(Box::new(ByteBackend { config }))
//!     }
//! }
//!
//! let config = FrameConfig::new(8_000, 1, 4).unwrap();
//! let factory = Factory {
//!     format: ExternalFormat::new(200).unwrap(),
//! };
//! let mut encoder = open_encoder(&factory, config).unwrap();
//! let mut packet = Vec::new();
//! encoder.encode_into(&[1, -2, 3, -4], &mut packet).unwrap();
//! assert_eq!(packet[5], 200);
//! ```

#![forbid(unsafe_code)]

use crate::adapter::{LossyBackend, LossyDecoder, LossyEncoder};
use crate::frame::{FrameConfig, FrameError};

/// 外部后端保留的 `YLA1` `format` 下界（含）。
pub const EXTERNAL_FORMAT_MIN: u8 = 64;
/// 外部后端保留的 `YLA1` `format` 上界（含）。
pub const EXTERNAL_FORMAT_MAX: u8 = 255;

/// 判断 `format` 是否在外部后端保留区间内。
#[must_use]
pub fn is_external_format(format: u8) -> bool {
    (EXTERNAL_FORMAT_MIN..=EXTERNAL_FORMAT_MAX).contains(&format)
}

/// 经过校验的外部后端格式号（`64..=255`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ExternalFormat(u8);

impl ExternalFormat {
    /// 构造外部格式号。
    ///
    /// # Errors
    ///
    /// 值不在 `64..=255` 时返回 [`FrameError::UnsupportedConfig`]。
    pub const fn new(value: u8) -> Result<Self, FrameError> {
        match value {
            64..=255 => Ok(Self(value)),
            _ => Err(FrameError::UnsupportedConfig),
        }
    }

    /// 取原始 `u8` 值。
    #[must_use]
    pub const fn get(self) -> u8 {
        self.0
    }
}

/// 外部后端工厂：为同一帧配置分别创建编码端与解码端后端实例。
///
/// 实例必须是独立的（编码器和解码器各自持有状态）。工厂返回的实例若
/// `config` 或 `format` 与请求不一致，[`open_encoder`] / [`open_decoder`] 会拒绝。
pub trait ExternalBackendFactory {
    /// 工厂声明的外部格式号。
    fn format(&self) -> ExternalFormat;

    /// 该配置是否受支持。
    fn supports(&self, config: FrameConfig) -> bool;

    /// 创建编码端后端。
    ///
    /// # Errors
    ///
    /// 配置不支持或后端构造失败。
    fn create_encoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError>;

    /// 创建解码端后端。
    ///
    /// # Errors
    ///
    /// 配置不支持或后端构造失败。
    fn create_decoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError>;
}

fn validate_requested_config(config: FrameConfig) -> Result<(), FrameError> {
    FrameConfig::new(
        config.sample_rate,
        config.channels,
        config.samples_per_channel,
    )
    .map(|_| ())
}

fn validate_backend(
    backend: &dyn LossyBackend,
    config: FrameConfig,
    format: ExternalFormat,
) -> Result<(), FrameError> {
    if backend.config() != config || backend.format() != format.get() {
        return Err(FrameError::ConfigMismatch);
    }
    Ok(())
}

/// 从外部工厂打开一个 `YLA1` 适配编码器。
///
/// # Errors
///
/// 配置非法或工厂不支持时返回 [`FrameError::UnsupportedConfig`]；工厂返回的实例
/// 配置/格式与请求不符时返回 [`FrameError::ConfigMismatch`]；工厂自身错误原样返回。
pub fn open_encoder(
    factory: &dyn ExternalBackendFactory,
    config: FrameConfig,
) -> Result<LossyEncoder<Box<dyn LossyBackend>>, FrameError> {
    validate_requested_config(config)?;
    if !factory.supports(config) {
        return Err(FrameError::UnsupportedConfig);
    }
    let format = factory.format();
    let backend = factory.create_encoder(config)?;
    validate_backend(backend.as_ref(), config, format)?;
    LossyEncoder::new(config, backend)
}

/// 从外部工厂打开一个 `YLA1` 适配解码器。
///
/// # Errors
///
/// 配置非法或工厂不支持时返回 [`FrameError::UnsupportedConfig`]；工厂返回的实例
/// 配置/格式与请求不符时返回 [`FrameError::ConfigMismatch`]；工厂自身错误原样返回。
pub fn open_decoder(
    factory: &dyn ExternalBackendFactory,
    config: FrameConfig,
) -> Result<LossyDecoder<Box<dyn LossyBackend>>, FrameError> {
    validate_requested_config(config)?;
    if !factory.supports(config) {
        return Err(FrameError::UnsupportedConfig);
    }
    let format = factory.format();
    let backend = factory.create_decoder(config)?;
    validate_backend(backend.as_ref(), config, format)?;
    LossyDecoder::new(config, backend)
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::adapter::{BackendError, ImaAdpcmBackend};
    use crate::frame::{FrameDecoder, FrameEncoder};

    struct TaggedIma {
        format: u8,
        inner: ImaAdpcmBackend,
    }

    impl LossyBackend for TaggedIma {
        fn config(&self) -> FrameConfig {
            self.inner.config()
        }

        fn format(&self) -> u8 {
            self.format
        }

        fn encode_payload(
            &mut self,
            pcm: &[i16],
            payload: &mut Vec<u8>,
        ) -> Result<(), BackendError> {
            self.inner.encode_payload(pcm, payload)
        }

        fn decode_payload(
            &mut self,
            payload: &[u8],
            out: &mut Vec<i16>,
        ) -> Result<(), BackendError> {
            self.inner.decode_payload(payload, out)
        }

        fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
            self.inner.conceal_payload(out)
        }

        fn reset_state(&mut self) {
            self.inner.reset_state();
        }
    }

    fn tagged(format: u8) -> TaggedIma {
        TaggedIma {
            format,
            inner: ImaAdpcmBackend::new(FrameConfig::new(8_000, 1, 8).unwrap()).unwrap(),
        }
    }

    struct Factory {
        format: ExternalFormat,
        supported: bool,
        returned_format: Option<u8>,
    }

    impl Factory {
        fn new(format: u8) -> Self {
            Self {
                format: ExternalFormat::new(format).unwrap(),
                supported: true,
                returned_format: None,
            }
        }

        fn backend(&self, config: FrameConfig) -> Box<dyn LossyBackend> {
            let tag = self.returned_format.unwrap_or(self.format.get());
            let mut inner = ImaAdpcmBackend::new(config).unwrap();
            inner.reset_state();
            Box::new(TaggedIma { format: tag, inner })
        }
    }

    impl ExternalBackendFactory for Factory {
        fn format(&self) -> ExternalFormat {
            self.format
        }

        fn supports(&self, _config: FrameConfig) -> bool {
            self.supported
        }

        fn create_encoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
            Ok(self.backend(config))
        }

        fn create_decoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
            Ok(self.backend(config))
        }
    }

    fn config() -> FrameConfig {
        FrameConfig::new(8_000, 1, 8).unwrap()
    }

    #[test]
    fn external_format_reserves_upper_range() {
        for value in [0u8, 1, 2, 63] {
            assert_eq!(
                ExternalFormat::new(value),
                Err(FrameError::UnsupportedConfig)
            );
            assert!(!is_external_format(value));
        }
        for value in [64u8, 127, 200, 255] {
            assert_eq!(ExternalFormat::new(value).unwrap().get(), value);
            assert!(is_external_format(value));
        }
    }

    #[test]
    fn factory_opens_encoder_and_decoder_with_external_tag() {
        let factory = Factory::new(200);
        let cfg = config();
        let mut encoder = open_encoder(&factory, cfg).unwrap();
        let mut decoder = open_decoder(&factory, cfg).unwrap();
        let pcm = vec![100i16, -200, 300, -400, 500, -600, 700, -800];
        let mut packet = Vec::new();
        let info = encoder.encode_into(&pcm, &mut packet).unwrap();
        assert_eq!(info.frame_index, 0);
        assert_eq!(packet[5], 200);
        let mut decoded = Vec::new();
        let back = decoder.decode_into(&packet, &mut decoded).unwrap();
        assert_eq!(back.frame_index, 0);
        assert_eq!(decoded.len(), 8);
        assert!(decoded.iter().all(|&x| x.abs() <= 800));
    }

    #[test]
    fn unsupported_or_invalid_config_is_rejected_before_factory_call() {
        let cfg = config();
        let mut factory = Factory::new(90);
        factory.supported = false;
        assert_eq!(
            open_encoder(&factory, cfg).err().unwrap(),
            FrameError::UnsupportedConfig
        );
        assert_eq!(
            open_decoder(&factory, cfg).err().unwrap(),
            FrameError::UnsupportedConfig
        );

        let invalid = FrameConfig {
            sample_rate: 0,
            channels: 1,
            samples_per_channel: 8,
        };
        let good = Factory::new(90);
        assert_eq!(
            open_encoder(&good, invalid).err().unwrap(),
            FrameError::UnsupportedConfig
        );
        assert_eq!(
            open_decoder(&good, invalid).err().unwrap(),
            FrameError::UnsupportedConfig
        );
    }

    #[test]
    fn mismatched_backend_format_is_rejected() {
        let mut factory = Factory::new(90);
        factory.returned_format = Some(91);
        let cfg = config();
        assert_eq!(
            open_encoder(&factory, cfg).err().unwrap(),
            FrameError::ConfigMismatch
        );
        assert_eq!(
            open_decoder(&factory, cfg).err().unwrap(),
            FrameError::ConfigMismatch
        );
    }

    #[test]
    fn boxed_backend_delegates_all_methods() {
        let cfg = config();
        let mut backend: Box<dyn LossyBackend> = Box::new(tagged(123));
        assert_eq!(backend.config(), cfg);
        assert_eq!(backend.format(), 123);
        let pcm = vec![1i16, 2, 3, 4, 5, 6, 7, 8];
        let mut payload = Vec::new();
        backend.encode_payload(&pcm, &mut payload).unwrap();
        let mut out = Vec::new();
        backend.decode_payload(&payload, &mut out).unwrap();
        assert_eq!(out.len(), 8);
        let mut concealed = Vec::new();
        backend.conceal_payload(&mut concealed).unwrap();
        assert_eq!(concealed, vec![0i16; 8]);
        backend.reset_state();
    }
}
