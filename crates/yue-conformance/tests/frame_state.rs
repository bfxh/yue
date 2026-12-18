//! 帧解码状态机与副作用一致性：失败不改输出/序号，成功序号严格 +1 并在
//! `u32::MAX` 后回绕到 0，`conceal` 追加静音并推进序号（对应 Lean `Yue.FrameState`）。

#![forbid(unsafe_code)]

use yue_codec::{
    BackendError, BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError, FrameInfo,
    ImaAdpcmBackend, LossyBackend, LossyDecoder, LossyEncoder, PcmFrameDecoder, PcmFrameEncoder,
};

fn pcm_frame(encoder: &mut PcmFrameEncoder, pcm: &[i16]) -> Vec<u8> {
    let mut packet = Vec::new();
    encoder.encode_into(pcm, &mut packet).unwrap();
    packet
}

fn ima_encoder(config: FrameConfig, start: u32) -> LossyEncoder<ImaAdpcmBackend> {
    LossyEncoder::with_start_index(config, ImaAdpcmBackend::new(config).unwrap(), start).unwrap()
}

fn ima_decoder(config: FrameConfig, start: u32) -> LossyDecoder<ImaAdpcmBackend> {
    LossyDecoder::with_start_index(config, ImaAdpcmBackend::new(config).unwrap(), start).unwrap()
}

#[test]
fn yfr1_step_state_matches_lean_model() {
    let config = FrameConfig::new(48_000, 2, 8).unwrap();
    let mut encoder = PcmFrameEncoder::new(config).unwrap();
    let total = config.sample_count();
    let pcm0: Vec<i16> = (0..total).map(|i| i as i16 + 1).collect();
    let pcm1: Vec<i16> = (0..total).map(|i| -(i as i16) - 1).collect();
    let pcm2: Vec<i16> = (0..total).map(|i| 100 + i as i16).collect();
    let p0 = pcm_frame(&mut encoder, &pcm0);
    let _p1 = pcm_frame(&mut encoder, &pcm1);
    let p2 = pcm_frame(&mut encoder, &pcm2);

    let mut decoder = PcmFrameDecoder::new(config).unwrap();
    let mut out = vec![7i16, 8, 9];
    let prefix = out.clone();
    let before = out.clone();

    // 各类失败都不改输出缓冲和期待序号。
    let mut bad = p0.clone();
    let last = bad.len() - 1;
    bad[last] ^= 0x40;
    assert!(matches!(
        decoder.decode_into(&bad, &mut out).unwrap_err(),
        FrameError::BadCrc { .. }
    ));
    assert_eq!(out, before);
    assert_eq!(decoder.expected_index(), 0);

    assert_eq!(
        decoder.decode_into(&p2, &mut out).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 0,
            got: 2
        }
    );
    assert_eq!(out, before);
    assert_eq!(decoder.expected_index(), 0);

    // 成功：保留旧前缀，追加 8 个样本，序号 +1。
    let info = decoder.decode_into(&p0, &mut out).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: 0,
            payload_bytes: (total * 2) as u32,
            concealed: false
        }
    );
    assert_eq!(&out[..prefix.len()], prefix.as_slice());
    assert_eq!(&out[prefix.len()..], pcm0.as_slice());
    assert_eq!(decoder.expected_index(), 1);

    // 重复旧包：OutOfOrder 不改输出、不推进序号。
    let after_success = out.clone();
    assert_eq!(
        decoder.decode_into(&p0, &mut out).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 1,
            got: 0
        }
    );
    assert_eq!(out, after_success);
    assert_eq!(decoder.expected_index(), 1);

    // conceal：追加静音并推进序号；前缀不变。
    let before_conceal = out.len();
    let cinfo = decoder.conceal_into(&mut out).unwrap();
    assert_eq!(
        cinfo,
        FrameInfo {
            frame_index: 1,
            payload_bytes: 0,
            concealed: true
        }
    );
    assert_eq!(out.len(), before_conceal + config.sample_count());
    assert!(out[before_conceal..].iter().all(|&x| x == 0));
    assert_eq!(&out[..after_success.len()], after_success.as_slice());
    assert_eq!(decoder.expected_index(), 2);

    // 跳过的一帧被 conceal 后，下一序号包（2）成功。
    let info = decoder.decode_into(&p2, &mut out).unwrap();
    assert_eq!(info.frame_index, 2);
    assert_eq!(decoder.expected_index(), 3);

    // 最大值成功解码后回绕到 0；后续 0 帧成功并推进到 1。
    let mut enc_max = PcmFrameEncoder::with_start_index(config, u32::MAX).unwrap();
    let pmax = pcm_frame(&mut enc_max, &vec![1; total]);
    let pwrap = pcm_frame(&mut enc_max, &vec![2; total]);
    let mut dec_max = PcmFrameDecoder::with_start_index(config, u32::MAX).unwrap();
    let mut wrap_out = Vec::new();
    let info = dec_max.decode_into(&pmax, &mut wrap_out).unwrap();
    assert_eq!(info.frame_index, u32::MAX);
    assert_eq!(dec_max.expected_index(), 0);
    let info = dec_max.decode_into(&pwrap, &mut wrap_out).unwrap();
    assert_eq!(info.frame_index, 0);
    assert_eq!(dec_max.expected_index(), 1);

    // conceal 在最大值时也回绕到 0。
    let mut dec_conceal_max = PcmFrameDecoder::with_start_index(config, u32::MAX).unwrap();
    let mut conceal_out = vec![42i16];
    let info = dec_conceal_max.conceal_into(&mut conceal_out).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: u32::MAX,
            payload_bytes: 0,
            concealed: true
        }
    );
    assert_eq!(conceal_out.len(), 1 + config.sample_count());
    assert_eq!(conceal_out[0], 42);
    assert!(conceal_out[1..].iter().all(|&x| x == 0));
    assert_eq!(dec_conceal_max.expected_index(), 0);
}

/// 包一层 IMA 后端，可按开关让 `conceal_payload` 失败。
struct FailingConcealBackend {
    inner: ImaAdpcmBackend,
    fail: bool,
}

impl LossyBackend for FailingConcealBackend {
    fn config(&self) -> FrameConfig {
        self.inner.config()
    }

    fn format(&self) -> u8 {
        self.inner.format()
    }

    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
        self.inner.encode_payload(pcm, payload)
    }

    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
        self.inner.decode_payload(payload, out)
    }

    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
        if self.fail {
            Err(BackendError::Failed(0x7777))
        } else {
            self.inner.conceal_payload(out)
        }
    }

    fn reset_state(&mut self) {
        self.inner.reset_state();
    }
}

#[test]
fn yla1_step_state_matches_lean_model() {
    let config = FrameConfig::new(48_000, 2, 8).unwrap();
    let mut encoder = ima_encoder(config, 0);
    let pcm0: Vec<i16> = (0..config.sample_count())
        .map(|i| ((i * 503) % 12_001) as i16 - 6_000)
        .collect();
    let pcm1: Vec<i16> = (0..config.sample_count())
        .map(|i| ((i * 257) % 9_001) as i16 - 4_500)
        .collect();
    let pcm2: Vec<i16> = (0..config.sample_count())
        .map(|i| ((i * 911) % 15_001) as i16 - 7_500)
        .collect();
    let mut p0 = Vec::new();
    let mut p1 = Vec::new();
    let mut p2 = Vec::new();
    encoder.encode_into(&pcm0, &mut p0).unwrap();
    encoder.encode_into(&pcm1, &mut p1).unwrap();
    encoder.encode_into(&pcm2, &mut p2).unwrap();
    let payload = ImaAdpcmBackend::payload_bytes(&config);

    let mut decoder = ima_decoder(config, 0);
    let mut out = vec![7i16, 8, 9];
    let before = out.clone();

    // CRC 坏、序号错、载荷长度错都不改输出和期待序号。
    let mut bad_crc = p0.clone();
    let last = bad_crc.len() - 1;
    bad_crc[last] ^= 0x40;
    assert!(matches!(
        decoder.decode_into(&bad_crc, &mut out).unwrap_err(),
        FrameError::BadCrc { .. }
    ));
    assert_eq!(out, before);
    assert_eq!(decoder.expected_index(), 0);

    assert_eq!(
        decoder.decode_into(&p2, &mut out).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 0,
            got: 2
        }
    );
    assert_eq!(out, before);
    assert_eq!(decoder.expected_index(), 0);

    let mut short_payload = p2.clone();
    short_payload.truncate(short_payload.len() - 1);
    // 长度变了，CRC 也坏，但先命中长度截断；仍不改状态。
    assert!(matches!(
        decoder.decode_into(&short_payload, &mut out).unwrap_err(),
        FrameError::Truncated { .. }
    ));
    assert_eq!(out, before);
    assert_eq!(decoder.expected_index(), 0);

    // 成功解码：追加一帧样本、序号 +1。
    let info = decoder.decode_into(&p0, &mut out).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: 0,
            payload_bytes: payload as u32,
            concealed: false
        }
    );
    assert_eq!(&out[..before.len()], before.as_slice());
    assert_eq!(out.len(), before.len() + config.sample_count());
    assert_eq!(decoder.expected_index(), 1);

    // 重复旧包：不改输出、不推进序号。
    let after_success = out.clone();
    assert_eq!(
        decoder.decode_into(&p0, &mut out).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 1,
            got: 0
        }
    );
    assert_eq!(out, after_success);
    assert_eq!(decoder.expected_index(), 1);

    // conceal 成功：追加静音、返回丢帧序号、推进到 2。
    let before_conceal = out.len();
    let cinfo = decoder.conceal_into(&mut out).unwrap();
    assert_eq!(
        cinfo,
        FrameInfo {
            frame_index: 1,
            payload_bytes: 0,
            concealed: true
        }
    );
    assert_eq!(out.len(), before_conceal + config.sample_count());
    assert!(out[before_conceal..].iter().all(|&x| x == 0));
    assert_eq!(&out[..after_success.len()], after_success.as_slice());
    assert_eq!(decoder.expected_index(), 2);
    let info = decoder.decode_into(&p2, &mut out).unwrap();
    assert_eq!(info.frame_index, 2);
    assert_eq!(decoder.expected_index(), 3);

    // 最大值成功解码和 conceal 都回绕到 0。
    let mut enc_max = ima_encoder(config, u32::MAX);
    let mut pmax = Vec::new();
    let mut pwrap = Vec::new();
    enc_max.encode_into(&pcm0, &mut pmax).unwrap();
    enc_max.encode_into(&pcm1, &mut pwrap).unwrap();
    let mut dec_max = ima_decoder(config, u32::MAX);
    let mut wrap_out = Vec::new();
    let info = dec_max.decode_into(&pmax, &mut wrap_out).unwrap();
    assert_eq!(info.frame_index, u32::MAX);
    assert_eq!(dec_max.expected_index(), 0);
    let info = dec_max.decode_into(&pwrap, &mut wrap_out).unwrap();
    assert_eq!(info.frame_index, 0);
    assert_eq!(dec_max.expected_index(), 1);

    let mut dec_conceal_max = ima_decoder(config, u32::MAX);
    let mut conceal_out = vec![42i16];
    let info = dec_conceal_max.conceal_into(&mut conceal_out).unwrap();
    assert_eq!(
        info,
        FrameInfo {
            frame_index: u32::MAX,
            payload_bytes: 0,
            concealed: true
        }
    );
    assert_eq!(conceal_out.len(), 1 + config.sample_count());
    assert_eq!(conceal_out[0], 42);
    assert!(conceal_out[1..].iter().all(|&x| x == 0));
    assert_eq!(dec_conceal_max.expected_index(), 0);

    // 后端 conceal 失败：返回 Backend 错误，不改输出、不推进序号；恢复后 conceal 成功。
    let backend = FailingConcealBackend {
        inner: ImaAdpcmBackend::new(config).unwrap(),
        fail: true,
    };
    let mut failing = LossyDecoder::with_start_index(config, backend, 0).unwrap();
    let mut fail_out = vec![5i16, 6];
    assert_eq!(
        failing.conceal_into(&mut fail_out).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Conceal,
            code: 0x7777
        }
    );
    assert_eq!(fail_out, vec![5, 6]);
    assert_eq!(failing.expected_index(), 0);
    failing.backend_mut().fail = false;
    let info = failing.conceal_into(&mut fail_out).unwrap();
    assert_eq!(info.frame_index, 0);
    assert_eq!(fail_out.len(), 2 + config.sample_count());
    assert!(fail_out[2..].iter().all(|&x| x == 0));
    assert_eq!(failing.expected_index(), 1);
    assert_eq!(p1.len(), yue_codec::LOSSY_HEADER_BYTES + payload);
}
