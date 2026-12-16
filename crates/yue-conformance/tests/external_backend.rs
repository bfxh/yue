//! 外部后端接入骨架一致性：用一个仅用于测试的 RAW16LE 示例后端验证
//! `external-backend` 工厂、`YLA1` 容器、多帧序号、装配与错误拒绝。

#![forbid(unsafe_code)]

use yue_codec::external::{open_decoder, open_encoder, ExternalBackendFactory, ExternalFormat};
use yue_codec::{
    BackendError, FrameConfig, FrameDecoder, FrameEncoder, FrameError, LossyBackend,
    LOSSY_HEADER_BYTES,
};

const RAW16_FORMAT: u8 = 200;
const RAW16_BAD_FRAME: u16 = 0x0201;

#[derive(Clone)]
struct Raw16LeBackend {
    config: FrameConfig,
    format: u8,
}

impl LossyBackend for Raw16LeBackend {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn format(&self) -> u8 {
        self.format
    }

    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
        if pcm.len() != self.config.sample_count() {
            return Err(BackendError::Failed(RAW16_BAD_FRAME));
        }
        for &sample in pcm {
            payload.extend_from_slice(&sample.to_le_bytes());
        }
        Ok(())
    }

    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
        if payload.len() != self.config.sample_count() * 2 {
            return Err(BackendError::Failed(RAW16_BAD_FRAME));
        }
        for chunk in payload.chunks_exact(2) {
            out.push(i16::from_le_bytes([chunk[0], chunk[1]]));
        }
        Ok(())
    }

    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
        out.extend(std::iter::repeat_n(0i16, self.config.sample_count()));
        Ok(())
    }

    fn reset_state(&mut self) {}
}

struct Raw16Factory {
    format: ExternalFormat,
    config: FrameConfig,
    returned_format: Option<u8>,
    returned_config: Option<FrameConfig>,
}

impl Raw16Factory {
    fn new(format: u8, config: FrameConfig) -> Self {
        Self {
            format: ExternalFormat::new(format).unwrap(),
            config,
            returned_format: None,
            returned_config: None,
        }
    }

    fn backend(&self, requested: FrameConfig) -> Box<dyn LossyBackend> {
        Box::new(Raw16LeBackend {
            config: self.returned_config.unwrap_or(requested),
            format: self.returned_format.unwrap_or(self.format.get()),
        })
    }
}

impl ExternalBackendFactory for Raw16Factory {
    fn format(&self) -> ExternalFormat {
        self.format
    }

    fn supports(&self, config: FrameConfig) -> bool {
        config == self.config
    }

    fn create_encoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
        Ok(self.backend(config))
    }

    fn create_decoder(&self, config: FrameConfig) -> Result<Box<dyn LossyBackend>, FrameError> {
        Ok(self.backend(config))
    }
}

#[test]
fn external_raw16_factory_roundtrips_multiple_frames() {
    let config = FrameConfig::new(8_000, 1, 4).unwrap();
    let factory = Raw16Factory::new(RAW16_FORMAT, config);
    let mut encoder = open_encoder(&factory, config).unwrap();
    let mut decoder = open_decoder(&factory, config).unwrap();

    let frames = [
        [1i16, -2, 300, -400],
        [500, -600, 700, -800],
        [9, 8, 7, 6],
    ];
    for (index, pcm) in frames.iter().enumerate() {
        let mut packet = Vec::new();
        let info = encoder.encode_into(pcm, &mut packet).unwrap();
        assert_eq!(info.frame_index as usize, index);
        assert_eq!(info.payload_bytes, 8);
        assert_eq!(packet.len(), LOSSY_HEADER_BYTES + 8);
        assert_eq!(&packet[0..4], b"YLA1");
        assert_eq!(packet[4], 1);
        assert_eq!(packet[5], RAW16_FORMAT);
        assert_eq!(packet[6], 1);
        assert_eq!(packet[7], 0);
        assert_eq!(&packet[8..12], &8_000u32.to_le_bytes());
        assert_eq!(&packet[12..14], &4u16.to_le_bytes());
        assert_eq!(&packet[14..18], &(index as u32).to_le_bytes());
        assert_eq!(&packet[18..22], &8u32.to_le_bytes());
        let expected_payload: Vec<u8> =
            pcm.iter().flat_map(|sample| sample.to_le_bytes()).collect();
        assert_eq!(&packet[LOSSY_HEADER_BYTES..], expected_payload.as_slice());

        let mut decoded = Vec::new();
        let back = decoder.decode_into(&packet, &mut decoded).unwrap();
        assert_eq!(back.frame_index as usize, index);
        assert!(!back.concealed);
        assert_eq!(decoded, pcm);
    }

    let mut concealed = Vec::new();
    let info = decoder.conceal_into(&mut concealed).unwrap();
    assert_eq!(info.frame_index, 3);
    assert!(info.concealed);
    assert_eq!(concealed, vec![0i16; 4]);
}

#[test]
fn external_factory_rejects_unsupported_config_and_mismatched_instances() {
    let config = FrameConfig::new(8_000, 1, 4).unwrap();
    let other = FrameConfig::new(16_000, 1, 4).unwrap();
    let factory = Raw16Factory::new(RAW16_FORMAT, config);
    assert_eq!(
        open_encoder(&factory, other).err().unwrap(),
        FrameError::UnsupportedConfig
    );
    assert_eq!(
        open_decoder(&factory, other).err().unwrap(),
        FrameError::UnsupportedConfig
    );

    let mut wrong_format = Raw16Factory::new(RAW16_FORMAT, config);
    wrong_format.returned_format = Some(RAW16_FORMAT + 1);
    assert_eq!(
        open_encoder(&wrong_format, config).err().unwrap(),
        FrameError::ConfigMismatch
    );
    assert_eq!(
        open_decoder(&wrong_format, config).err().unwrap(),
        FrameError::ConfigMismatch
    );

    let mut wrong_config = Raw16Factory::new(RAW16_FORMAT, config);
    wrong_config.returned_config = Some(other);
    assert_eq!(
        open_encoder(&wrong_config, config).err().unwrap(),
        FrameError::ConfigMismatch
    );
    assert_eq!(
        open_decoder(&wrong_config, config).err().unwrap(),
        FrameError::ConfigMismatch
    );
}
