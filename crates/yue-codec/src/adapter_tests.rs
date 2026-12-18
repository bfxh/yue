#![forbid(unsafe_code)]

use super::*;
use crate::lossy_wire::{LOSSY_OFFSET_CRC, LOSSY_OFFSET_FORMAT, LOSSY_OFFSET_PAYLOAD_LEN};

fn config_48k_stereo() -> FrameConfig {
    FrameConfig::new(48_000, 2, 8).unwrap()
}

fn encode(encoder: &mut LossyEncoder<ImaAdpcmBackend>, pcm: &[i16]) -> Vec<u8> {
    let mut out = Vec::new();
    encoder.encode_into(pcm, &mut out).unwrap();
    out
}

#[test]
fn ima_payload_size_is_ceil_half_samples() {
    let cfg = FrameConfig::new(8_000, 1, 3).unwrap();
    assert_eq!(ImaAdpcmBackend::payload_bytes(&cfg), 2);
    let cfg = FrameConfig::new(8_000, 2, 2).unwrap();
    assert_eq!(ImaAdpcmBackend::payload_bytes(&cfg), 2);
}

#[test]
fn silence_roundtrips_exactly_and_compresses() {
    let cfg = FrameConfig::new(48_000, 1, 64).unwrap();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let pcm = vec![0i16; 64];
    let packet = encode(&mut encoder, &pcm);
    assert_eq!(
        packet.len(),
        LOSSY_HEADER_BYTES + ImaAdpcmBackend::payload_bytes(&cfg)
    );
    let mut decoded = Vec::new();
    let info = decoder.decode_into(&packet, &mut decoded).unwrap();
    assert_eq!(info.payload_bytes, 32);
    assert_eq!(decoded, pcm);
}

#[test]
fn odd_sample_count_pads_last_nibble() {
    let cfg = FrameConfig::new(8_000, 1, 3).unwrap();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let pcm = vec![100i16, -100, 50];
    let mut packet = Vec::new();
    let info = encoder.encode_into(&pcm, &mut packet).unwrap();
    assert_eq!(info.payload_bytes, 2);
    assert_eq!(packet.len(), LOSSY_HEADER_BYTES + 2);
    let mut decoded = Vec::new();
    decoder.decode_into(&packet, &mut decoded).unwrap();
    assert_eq!(decoded.len(), 3);
    assert!(decoded.iter().all(|&x| x.abs() <= 1000));
}

#[test]
fn ima_matches_independent_reference_nibbles() {
    // 逐 nibble 的独立参考实现：直接按 IMA 规格用查表与无分支写法。
    fn reference(pcm: &[i16]) -> Vec<u8> {
        let mut predictor: i32 = 0;
        let mut index: usize = 0;
        let mut nibbles = Vec::new();
        for &sample in pcm {
            let step = STEP_TABLE[index];
            let mut diff = i32::from(sample) - predictor;
            let sign = if diff < 0 { 8 } else { 0 };
            if diff < 0 {
                diff = -diff;
            }
            let mut code = 0;
            let mut delta = step >> 3;
            for (bit, threshold) in [(4, step), (2, step >> 1), (1, step >> 2)] {
                if diff >= threshold {
                    code |= bit;
                    diff -= threshold;
                    delta += threshold;
                }
            }
            nibbles.push(sign | code);
            predictor += if sign != 0 { -delta } else { delta };
            predictor = predictor.clamp(-32768, 32767);
            let next = index as i32 + INDEX_TABLE[(sign | code) as usize];
            index = next.clamp(0, 88) as usize;
        }
        nibbles
            .chunks(2)
            .map(|c| {
                let hi = c[0];
                let lo = if c.len() == 2 { c[1] } else { 0 };
                (hi << 4) | lo
            })
            .collect()
    }

    let cfg = FrameConfig::new(8_000, 1, 32).unwrap();
    let mut backend = ImaAdpcmBackend::new(cfg).unwrap();
    let pcm: Vec<i16> = (0..32)
        .map(|i| ((i * 977 + 123) % 4001 - 2000) as i16)
        .collect();
    let mut payload = Vec::new();
    backend.encode_payload(&pcm, &mut payload).unwrap();
    assert_eq!(payload, reference(&pcm));
}

#[test]
fn adapter_roundtrip_and_sequence() {
    let cfg = config_48k_stereo();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut seed = 7u32;
    let mut packets = Vec::new();
    for frame in 0..3u32 {
        let pcm: Vec<i16> = (0..cfg.sample_count())
            .map(|_| {
                seed = seed.wrapping_mul(1_103_515_245).wrapping_add(12_345);
                (seed >> 17) as i16
            })
            .collect();
        let mut packet = Vec::new();
        let info = encoder.encode_into(&pcm, &mut packet).unwrap();
        assert_eq!(info.frame_index, frame);
        assert_eq!(
            info.payload_bytes as usize,
            ImaAdpcmBackend::payload_bytes(&cfg)
        );
        assert!(!info.concealed);
        packets.push(packet);
    }
    assert_eq!(encoder.next_index(), 3);
    let mut decoded = Vec::new();
    for (i, packet) in packets.iter().enumerate() {
        let info = decoder.decode_into(packet, &mut decoded).unwrap();
        assert_eq!(info.frame_index, i as u32);
    }
    assert_eq!(decoded.len(), 3 * cfg.sample_count());
    assert_eq!(decoder.expected_index(), 3);
}

#[test]
fn encoder_failure_does_not_touch_output_or_index() {
    let cfg = FrameConfig::new(48_000, 1, 4).unwrap();

    struct Failing;
    impl LossyBackend for Failing {
        fn config(&self) -> FrameConfig {
            FrameConfig::new(48_000, 1, 4).unwrap()
        }
        fn format(&self) -> u8 {
            9
        }
        fn encode_payload(&mut self, _: &[i16], _: &mut Vec<u8>) -> Result<(), BackendError> {
            Err(BackendError::Failed(0x0042))
        }
        fn decode_payload(&mut self, _: &[u8], _: &mut Vec<i16>) -> Result<(), BackendError> {
            Err(BackendError::Failed(0x0043))
        }
        fn conceal_payload(&mut self, _: &mut Vec<i16>) -> Result<(), BackendError> {
            Err(BackendError::Failed(0x0044))
        }
        fn reset_state(&mut self) {}
    }

    let mut encoder = LossyEncoder::new(cfg, Failing).unwrap();
    let mut out = b"prefix".to_vec();
    let err = encoder.encode_into(&[1, 2, 3], &mut out).unwrap_err();
    assert_eq!(
        err,
        FrameError::WrongFrameSize {
            expected: 4,
            got: 3
        }
    );
    assert_eq!(out, b"prefix");
    assert_eq!(encoder.next_index(), 0);

    let err = encoder.encode_into(&[1, 2, 3, 4], &mut out).unwrap_err();
    assert_eq!(
        err,
        FrameError::Backend {
            stage: BackendStage::Encode,
            code: 0x0042
        }
    );
    assert_eq!(out, b"prefix");
    assert_eq!(encoder.next_index(), 0);
}

#[test]
fn decoder_error_mapping_and_side_effect_isolation() {
    let cfg = config_48k_stereo();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let pcm = vec![0i16; cfg.sample_count()];
    let mut packet = Vec::new();
    encoder.encode_into(&pcm, &mut packet).unwrap();

    let mut bad = packet.clone();
    let last = bad.len() - 1;
    bad[last] ^= 0x01;
    let mut out = vec![5i16];
    let err = decoder.decode_into(&bad, &mut out).unwrap_err();
    assert!(matches!(err, FrameError::BadCrc { .. }), "{err:?}");
    assert_eq!(out, vec![5]);
    assert_eq!(decoder.expected_index(), 0);

    let mut wrong_format = packet.clone();
    wrong_format[LOSSY_OFFSET_FORMAT] = 7;
    assert_eq!(
        decoder.decode_into(&wrong_format, &mut out).unwrap_err(),
        FrameError::BadFormat(7)
    );

    // 篡改 payload_len 并重算 CRC 后，载荷变短应由后端拒绝（错误码 0x0101），
    // 且不写输出、不推进序号。
    let mut short_payload = packet.clone();
    short_payload[LOSSY_OFFSET_PAYLOAD_LEN..LOSSY_OFFSET_PAYLOAD_LEN + 4]
        .copy_from_slice(&1u32.to_le_bytes());
    short_payload.truncate(LOSSY_HEADER_BYTES + 1);
    let crc = crc32_parts(
        &short_payload[..LOSSY_OFFSET_CRC],
        &short_payload[LOSSY_HEADER_BYTES..],
    );
    short_payload[LOSSY_OFFSET_CRC..LOSSY_OFFSET_CRC + 4].copy_from_slice(&crc.to_le_bytes());
    let err = decoder.decode_into(&short_payload, &mut out).unwrap_err();
    assert_eq!(
        err,
        FrameError::Backend {
            stage: BackendStage::Decode,
            code: IMA_ERR_PAYLOAD_SIZE
        }
    );
    assert_eq!(out, vec![5]);
    assert_eq!(decoder.expected_index(), 0);

    decoder.decode_into(&packet, &mut out).unwrap();
    assert_eq!(out.len(), 1 + cfg.sample_count());
    assert_eq!(decoder.expected_index(), 1);
}

#[test]
fn conceal_emits_zeros_and_advances_sequence() {
    let cfg = config_48k_stereo();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let p0 = encode(&mut encoder, &vec![100i16; cfg.sample_count()]);
    let _lost = encode(&mut encoder, &vec![200i16; cfg.sample_count()]);
    let p2 = encode(&mut encoder, &vec![300i16; cfg.sample_count()]);
    let mut out = Vec::new();
    decoder.decode_into(&p0, &mut out).unwrap();
    let info = decoder.conceal_into(&mut out).unwrap();
    assert_eq!(info.frame_index, 1);
    assert!(info.concealed);
    assert_eq!(info.payload_bytes, 0);
    assert!(out[cfg.sample_count()..].iter().all(|&x| x == 0));
    decoder.decode_into(&p2, &mut out).unwrap();
    assert_eq!(out.len(), 3 * cfg.sample_count());
    assert_eq!(decoder.expected_index(), 3);
}

#[test]
fn reset_rewinds_sequence_and_backend_state() {
    let cfg = config_48k_stereo();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let pcm = vec![1000i16; cfg.sample_count()];
    let first = encode(&mut encoder, &pcm);
    encoder.reset();
    assert_eq!(encoder.next_index(), 0);
    let again = encode(&mut encoder, &pcm);
    assert_eq!(first, again);

    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut out = Vec::new();
    decoder.decode_into(&first, &mut out).unwrap();
    decoder.reset();
    assert_eq!(decoder.expected_index(), 0);
    let mut out2 = Vec::new();
    decoder.decode_into(&again, &mut out2).unwrap();
    assert_eq!(out, out2);
}

#[test]
fn constructor_rejects_mismatched_or_invalid_config() {
    let cfg = FrameConfig::new(48_000, 1, 4).unwrap();
    let backend = ImaAdpcmBackend::new(cfg).unwrap();
    let other = FrameConfig::new(48_000, 2, 4).unwrap();
    assert_eq!(
        LossyEncoder::new(other, backend.clone()).unwrap_err(),
        FrameError::ConfigMismatch
    );
    assert_eq!(
        LossyDecoder::new(other, backend).unwrap_err(),
        FrameError::ConfigMismatch
    );
    let invalid = FrameConfig {
        sample_rate: 0,
        channels: 1,
        samples_per_channel: 4,
    };
    assert_eq!(
        LossyEncoder::new(invalid, ImaAdpcmBackend::new(cfg).unwrap()).unwrap_err(),
        FrameError::UnsupportedConfig
    );
}

#[test]
fn truncated_and_trailing_packets_are_rejected() {
    let cfg = config_48k_stereo();
    let mut encoder = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut packet = Vec::new();
    encoder
        .encode_into(&vec![0i16; cfg.sample_count()], &mut packet)
        .unwrap();
    let mut decoder = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut out = Vec::new();
    assert_eq!(
        decoder
            .decode_into(&packet[..LOSSY_HEADER_BYTES - 1], &mut out)
            .unwrap_err(),
        FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES,
            got: LOSSY_HEADER_BYTES - 1
        }
    );
    let mut long = packet.clone();
    long.push(0);
    assert_eq!(
        decoder.decode_into(&long, &mut out).unwrap_err(),
        FrameError::TrailingBytes {
            expected: packet.len(),
            got: packet.len() + 1
        }
    );
    assert!(out.is_empty());
}

/// 独立参考实现：不调用生产代码的 `encode_sample`/`decode_sample`。
fn ref_ima_transition(predictor: i32, index: usize, nibble: u8) -> (i32, usize) {
    let step = STEP_TABLE[index];
    let sign = (nibble & 8) != 0;
    let mut delta = step >> 3;
    if nibble & 4 != 0 {
        delta += step;
    }
    if nibble & 2 != 0 {
        delta += step >> 1;
    }
    if nibble & 1 != 0 {
        delta += step >> 2;
    }
    let p = if sign {
        predictor - delta
    } else {
        predictor + delta
    };
    let p = p.clamp(i32::from(i16::MIN), i32::from(i16::MAX));
    let idx = (index as i32 + INDEX_TABLE[usize::from(nibble)]).clamp(0, 88) as usize;
    (p, idx)
}

#[test]
fn ima_tables_and_all_step_index_nibble_extremes_match_reference() {
    assert_eq!(STEP_TABLE.len(), 89);
    assert_eq!(INDEX_TABLE.len(), 16);
    assert!(STEP_TABLE.windows(2).all(|w| w[0] < w[1]));
    assert_eq!(STEP_TABLE[0], 7);
    assert_eq!(STEP_TABLE[88], 32767);

    let predictors = [
        i32::from(i16::MIN),
        i32::from(i16::MIN) + 1,
        -1,
        0,
        1,
        i32::from(i16::MAX) - 1,
        i32::from(i16::MAX),
    ];
    // 全 89 个步长索引 × 全 16 个 nibble × 极端预测器，逐一对比独立参考。
    for index in 0..STEP_TABLE.len() {
        for nibble in 0u8..16 {
            for &predictor in &predictors {
                let mut got = ImaState {
                    predictor,
                    step_index: index as i32,
                };
                let decoded = ImaAdpcmBackend::decode_sample(&mut got, nibble);
                let (want_p, want_idx) = ref_ima_transition(predictor, index, nibble);
                assert_eq!(
                    got.predictor, want_p,
                    "index={index} nibble={nibble} p={predictor}"
                );
                assert_eq!(got.step_index as usize, want_idx);
                assert_eq!(i32::from(decoded), want_p);
                assert!((-32768..=32767).contains(&got.predictor));
                assert!((0..=88).contains(&got.step_index));
            }
        }
    }

    // 两端步长索引上穷举全部 65536 个 i16 预测器与 nibble：验证无溢出且状态保持。
    for index in [0usize, 44, 88] {
        for predictor in i16::MIN..=i16::MAX {
            let p = i32::from(predictor);
            for nibble in 0u8..16 {
                let mut got = ImaState {
                    predictor: p,
                    step_index: index as i32,
                };
                let decoded = ImaAdpcmBackend::decode_sample(&mut got, nibble);
                let (want_p, want_idx) = ref_ima_transition(p, index, nibble);
                assert_eq!(got.predictor, want_p);
                assert_eq!(got.step_index as usize, want_idx);
                assert_eq!(i32::from(decoded), want_p);
            }
        }
    }

    // 编码：全步长索引 × 极端样本/预测器，验证输出 nibble 0..15 且状态保持。
    for index in 0..STEP_TABLE.len() {
        for &predictor in &predictors {
            for &sample in &[i16::MIN, i16::MIN + 1, -1, 0, 1, i16::MAX - 1, i16::MAX] {
                let mut got = ImaState {
                    predictor,
                    step_index: index as i32,
                };
                let nibble = ImaAdpcmBackend::encode_sample(&mut got, sample);
                assert!(nibble < 16);
                assert!((-32768..=32767).contains(&got.predictor));
                assert!((0..=88).contains(&got.step_index));
            }
        }
    }
}

#[test]
fn ima_random_state_sequences_never_escape_i16_or_index_range() {
    let mut seed = 0xA5A5_1234u32;
    let mut next = || {
        seed = seed.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
        seed
    };
    for _ in 0..256 {
        let mut state = ImaState {
            predictor: i32::from((next() as u16) as i16),
            step_index: (next() % 89) as i32,
        };
        for _ in 0..512 {
            let nibble = (next() & 0x0F) as u8;
            let decoded = ImaAdpcmBackend::decode_sample(&mut state, nibble);
            assert!((-32768..=32767).contains(&state.predictor));
            assert!((0..=88).contains(&state.step_index));
            assert_eq!(i32::from(decoded), state.predictor);
            let sample = (next() as u16) as i16;
            let encoded_nibble = ImaAdpcmBackend::encode_sample(&mut state, sample);
            assert!(encoded_nibble < 16);
            assert!((-32768..=32767).contains(&state.predictor));
            assert!((0..=88).contains(&state.step_index));
        }
    }
}
