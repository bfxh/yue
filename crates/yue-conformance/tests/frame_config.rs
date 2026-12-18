//! `FrameConfig::validate` 边界与编码器状态/副作用一致性。
//!
//! 对应 Lean `Yue.FrameConfig` 的合法配置与载荷上界，以及 `Yue.FrameState`
//! 中 `encodeStep` 的“失败不污染输出/序号，成功追加并推进序号”模型。

#![forbid(unsafe_code)]

use yue_codec::{
    BackendError, BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError, FrameInfo,
    ImaAdpcmBackend, LossyBackend, LossyDecoder, LossyEncoder, PcmFrameDecoder, PcmFrameEncoder,
    FRAME_HEADER_BYTES, MAX_FRAME_SAMPLES, MAX_SAMPLE_RATE,
};

#[test]
fn config_validation_edges_and_payload_bounds_match_lean_model() {
    let invalid = [
        (0, 1, 8),
        (MAX_SAMPLE_RATE + 1, 1, 8),
        (48_000, 0, 8),
        (48_000, 3, 8),
        (48_000, 1, 0),
        (48_000, 1, MAX_FRAME_SAMPLES + 1),
    ];
    for (rate, channels, samples) in invalid {
        assert_eq!(
            FrameConfig::new(rate, channels, samples),
            Err(FrameError::UnsupportedConfig),
            "rate={rate} channels={channels} samples={samples}"
        );
    }

    // 公开字段允许构造非法 struct literal；所有编码器/解码器入口仍须拒绝。
    let raw_invalid = [
        FrameConfig {
            sample_rate: 0,
            channels: 1,
            samples_per_channel: 8,
        },
        FrameConfig {
            sample_rate: MAX_SAMPLE_RATE + 1,
            channels: 1,
            samples_per_channel: 8,
        },
        FrameConfig {
            sample_rate: 48_000,
            channels: 3,
            samples_per_channel: 8,
        },
        FrameConfig {
            sample_rate: 48_000,
            channels: 1,
            samples_per_channel: 0,
        },
        FrameConfig {
            sample_rate: 48_000,
            channels: 1,
            samples_per_channel: MAX_FRAME_SAMPLES + 1,
        },
    ];
    for cfg in raw_invalid {
        assert_eq!(
            PcmFrameEncoder::new(cfg).unwrap_err(),
            FrameError::UnsupportedConfig
        );
        assert_eq!(
            PcmFrameDecoder::new(cfg).unwrap_err(),
            FrameError::UnsupportedConfig
        );
        assert_eq!(
            ImaAdpcmBackend::new(cfg).unwrap_err(),
            FrameError::UnsupportedConfig
        );
        let legal_backend_cfg = FrameConfig::new(48_000, 1, 8).unwrap();
        let backend = ImaAdpcmBackend::new(legal_backend_cfg).unwrap();
        assert_eq!(
            LossyEncoder::new(cfg, backend).unwrap_err(),
            FrameError::UnsupportedConfig
        );
    }

    let max = FrameConfig::new(MAX_SAMPLE_RATE, 2, MAX_FRAME_SAMPLES).unwrap();
    assert_eq!(max.sample_count(), 11_520);
    assert_eq!(max.payload_bytes(), 23_040);
    assert!(max.payload_bytes() < u32::MAX);

    // PCM16 路径在最大合法配置下可完成一整帧编码/解码。
    let pcm = vec![0i16; max.sample_count()];
    let mut pcm_encoder = PcmFrameEncoder::with_start_index(max, u32::MAX).unwrap();
    let mut packet = vec![0xAA, 0xBB];
    let info = pcm_encoder.encode_into(&pcm, &mut packet).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: u32::MAX,
            payload_bytes: 23_040,
            concealed: false
        }
    );
    assert_eq!(packet.len(), 2 + FRAME_HEADER_BYTES + 23_040);
    assert_eq!(&packet[..2], &[0xAA, 0xBB]);
    assert_eq!(pcm_encoder.next_index(), 0);

    let mut pcm_decoder = PcmFrameDecoder::with_start_index(max, u32::MAX).unwrap();
    let mut decoded = Vec::new();
    let decoded_info = pcm_decoder.decode_into(&packet[2..], &mut decoded).unwrap();
    assert_eq!(decoded_info.frame_index, u32::MAX);
    assert_eq!(decoded_info.payload_bytes, 23_040);
    assert_eq!(decoded.len(), 11_520);
    assert_eq!(decoded, pcm);

    // IMA 有损路径同样接受边界配置，载荷字节数为总样本数的一半向上取整（5760）。
    let mut ima_encoder =
        LossyEncoder::with_start_index(max, ImaAdpcmBackend::new(max).unwrap(), u32::MAX).unwrap();
    let mut ima_packet = Vec::new();
    let ima_info = ima_encoder.encode_into(&pcm, &mut ima_packet).unwrap();
    assert_eq!(ima_info.frame_index, u32::MAX);
    assert_eq!(ima_info.payload_bytes, 5_760);
    assert_eq!(ima_encoder.next_index(), 0);
    let mut ima_decoder =
        LossyDecoder::with_start_index(max, ImaAdpcmBackend::new(max).unwrap(), u32::MAX).unwrap();
    let mut ima_out = Vec::new();
    let ima_decoded = ima_decoder.decode_into(&ima_packet, &mut ima_out).unwrap();
    assert_eq!(ima_decoded.frame_index, u32::MAX);
    assert_eq!(ima_out.len(), 11_520);
    assert_eq!(ima_decoder.expected_index(), 0);
}

fn pcm_encoder_next(encoder: &mut PcmFrameEncoder, pcm: &[i16], out: &mut Vec<u8>) -> FrameInfo {
    encoder.encode_into(pcm, out).unwrap()
}

#[test]
fn encoder_state_failure_isolation_and_wrap_match_lean_model() {
    let config = FrameConfig::new(48_000, 2, 8).unwrap();
    let total = config.sample_count();
    let pcm: Vec<i16> = (0..total).map(|i| (i as i16) * 100 - 700).collect();
    let short = vec![1i16; total - 1];

    // PCM 编码器：错误长度不改输出与序号；成功保留前缀并追加；u32::MAX 后回绕；reset 归零。
    let mut pcm_encoder = PcmFrameEncoder::with_start_index(config, u32::MAX).unwrap();
    let mut out = vec![0x55, 0x66];
    let before = out.clone();
    assert_eq!(
        pcm_encoder.encode_into(&short, &mut out).unwrap_err(),
        FrameError::WrongFrameSize {
            expected: total,
            got: total - 1
        }
    );
    assert_eq!(out, before);
    assert_eq!(pcm_encoder.next_index(), u32::MAX);

    let info = pcm_encoder_next(&mut pcm_encoder, &pcm, &mut out);
    assert_eq!(info.frame_index, u32::MAX);
    assert_eq!(info.payload_bytes, config.payload_bytes());
    assert_eq!(pcm_encoder.next_index(), 0);
    let first_len = out.len();
    assert_eq!(&out[..2], &[0x55, 0x66]);
    assert_eq!(
        first_len,
        2 + FRAME_HEADER_BYTES + config.payload_bytes() as usize
    );

    let after_first = out.clone();
    let info = pcm_encoder_next(&mut pcm_encoder, &pcm, &mut out);
    assert_eq!(info.frame_index, 0);
    assert_eq!(pcm_encoder.next_index(), 1);
    assert_eq!(
        out.len(),
        2 + 2 * (FRAME_HEADER_BYTES + config.payload_bytes() as usize)
    );
    assert_eq!(&out[..first_len], after_first.as_slice());
    pcm_encoder.reset();
    assert_eq!(pcm_encoder.next_index(), 0);

    // 有损编码器：后端失败不改输出/序号，也不消耗后端状态；恢复后输出与全新编码器相同。
    let base = ImaAdpcmBackend::new(config).unwrap();
    let mut lossy = LossyEncoder::with_start_index(
        config,
        ToggleEncodeBackend {
            inner: base,
            fail: false,
            attempts: 0,
        },
        7,
    )
    .unwrap();
    let mut lossy_out = vec![0xDE, 0xAD];
    let before_lossy = lossy_out.clone();
    assert_eq!(
        lossy.encode_into(&short, &mut lossy_out).unwrap_err(),
        FrameError::WrongFrameSize {
            expected: total,
            got: total - 1
        }
    );
    assert_eq!(lossy_out, before_lossy);
    assert_eq!(lossy.next_index(), 7);
    assert_eq!(lossy.backend().attempts, 0);

    lossy.backend_mut().fail = true;
    assert_eq!(
        lossy.encode_into(&pcm, &mut lossy_out).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Encode,
            code: 0x1234
        }
    );
    assert_eq!(lossy_out, before_lossy);
    assert_eq!(lossy.next_index(), 7);
    assert_eq!(lossy.backend().attempts, 1);

    lossy.backend_mut().fail = false;
    let info = lossy.encode_into(&pcm, &mut lossy_out).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: 7,
            payload_bytes: ImaAdpcmBackend::payload_bytes(&config) as u32,
            concealed: false
        }
    );
    assert_eq!(lossy.next_index(), 8);
    assert_eq!(lossy.backend().attempts, 2);

    let mut fresh =
        LossyEncoder::with_start_index(config, ImaAdpcmBackend::new(config).unwrap(), 7).unwrap();
    let mut fresh_out = vec![0xDE, 0xAD];
    fresh.encode_into(&pcm, &mut fresh_out).unwrap();
    assert_eq!(lossy_out, fresh_out, "失败尝试不得污染后端帧间状态");

    // reset 同时复位序号与后端状态，下一帧与全新首帧一致。
    lossy.reset();
    assert_eq!(lossy.next_index(), 0);
    let mut after_reset = Vec::new();
    lossy.encode_into(&pcm, &mut after_reset).unwrap();
    let mut fresh_zero = LossyEncoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap();
    let mut fresh_zero_out = Vec::new();
    fresh_zero.encode_into(&pcm, &mut fresh_zero_out).unwrap();
    assert_eq!(after_reset, fresh_zero_out);

    // 有损编码器序号从 u32::MAX 回绕到 0。
    let mut wrap_encoder =
        LossyEncoder::with_start_index(config, ImaAdpcmBackend::new(config).unwrap(), u32::MAX)
            .unwrap();
    let mut wrap_packet = Vec::new();
    let info = wrap_encoder.encode_into(&pcm, &mut wrap_packet).unwrap();
    assert_eq!(info.frame_index, u32::MAX);
    assert_eq!(wrap_encoder.next_index(), 0);
    let mut wrap_decoder =
        LossyDecoder::with_start_index(config, ImaAdpcmBackend::new(config).unwrap(), u32::MAX)
            .unwrap();
    let mut wrap_out = Vec::new();
    wrap_decoder
        .decode_into(&wrap_packet, &mut wrap_out)
        .unwrap();
    assert_eq!(wrap_decoder.expected_index(), 0);
}

struct ToggleEncodeBackend {
    inner: ImaAdpcmBackend,
    fail: bool,
    attempts: usize,
}

impl LossyBackend for ToggleEncodeBackend {
    fn config(&self) -> FrameConfig {
        self.inner.config()
    }

    fn format(&self) -> u8 {
        self.inner.format()
    }

    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
        self.attempts += 1;
        if self.fail {
            return Err(BackendError::Failed(0x1234));
        }
        self.inner.encode_payload(pcm, payload)
    }

    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
        self.inner.decode_payload(payload, out)
    }

    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
        self.inner.conceal_payload(out)
    }

    fn reset_state(&mut self) {
        self.inner.reset_state();
    }
}
