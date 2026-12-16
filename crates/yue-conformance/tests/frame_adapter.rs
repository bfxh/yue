//! 有损编码适配层一致性：IMA ADPCM 码流 golden 对拍、全 Opus 类配置往返、
//! 跨帧状态连续、坏包隔离与后端错误映射。

use yue_codec::{
    BackendError, BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError,
    ImaAdpcmBackend, LossyBackend, LossyDecoder, LossyEncoder, ADAPTER_ERR_OUTPUT_SIZE,
    LOSSY_HEADER_BYTES, LOSSY_MAGIC, OPUS_CLASS_FRAME_US, OPUS_CLASS_SAMPLE_RATES,
};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

fn make_encoder(config: FrameConfig) -> LossyEncoder<ImaAdpcmBackend> {
    LossyEncoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap()
}

fn make_decoder(config: FrameConfig) -> LossyDecoder<ImaAdpcmBackend> {
    LossyDecoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap()
}

fn hex_to_bytes(hex: &str) -> Vec<u8> {
    assert!(hex.len() % 2 == 0);
    (0..hex.len())
        .step_by(2)
        .map(|i| u8::from_str_radix(&hex[i..i + 2], 16).unwrap())
        .collect()
}

#[test]
fn ima_golden_vectors_match_independent_reference() {
    // 这组向量由独立的 Python IMA ADPCM 参考实现按规格表生成：
    // 只验证“编码 nibble 流”和“解码 PCM”，不经过 Rust 编解码函数。
    struct Vector {
        name: &'static str,
        config: FrameConfig,
        pcm: Vec<i16>,
        payload_hex: &'static str,
        decoded: Vec<i16>,
    }
    let vectors = [
        Vector {
            name: "mono-ramp-8",
            config: FrameConfig::new(8_000, 1, 8).unwrap(),
            pcm: vec![0, 1000, 2000, 1500, -500, -2000, -1000, 0],
            payload_hex: "0777fff5",
            decoded: vec![0, 11, 41, 104, -32, -325, -956, 39],
        },
        Vector {
            name: "stereo-step-4",
            config: FrameConfig::new(48_000, 2, 4).unwrap(),
            pcm: vec![1000, -1000, 2000, -2000, 3000, -3000, 4000, -4000],
            payload_hex: "7f7f7f7f",
            decoded: vec![11, -11, 41, -41, 104, -104, 240, -240],
        },
        Vector {
            name: "mono-saturation-6",
            config: FrameConfig::new(8_000, 1, 6).unwrap(),
            pcm: vec![32767, -32768, 32767, -32768, 0, 0],
            payload_hex: "7f7f28",
            decoded: vec![11, -19, 44, -92, 5, -12],
        },
        Vector {
            name: "stereo-small-6",
            config: FrameConfig::new(16_000, 2, 6).unwrap(),
            pcm: vec![
                100, -200, 300, -400, 500, -600, 700, -800, 900, -1000, 1100, -1200,
            ],
            payload_hex: "7f7f7f7f7f6f",
            decoded: vec![
                11, -11, 41, -41, 104, -104, 240, -240, 533, -533, 1080, -1164,
            ],
        },
    ];

    for v in &vectors {
        let mut encoder = make_encoder(v.config);
        let mut packet = Vec::new();
        let info = encoder.encode_into(&v.pcm, &mut packet).unwrap();
        assert_eq!(
            info.payload_bytes as usize,
            v.payload_hex.len() / 2,
            "{}",
            v.name
        );
        assert_eq!(&packet[..4], &LOSSY_MAGIC, "{}", v.name);
        let expected_payload = hex_to_bytes(v.payload_hex);
        assert_eq!(
            &packet[LOSSY_HEADER_BYTES..],
            expected_payload.as_slice(),
            "payload mismatch: {}",
            v.name
        );

        let mut decoder = make_decoder(v.config);
        let mut decoded = Vec::new();
        let decoded_info = decoder.decode_into(&packet, &mut decoded).unwrap();
        assert_eq!(decoded_info.frame_index, 0, "{}", v.name);
        assert_eq!(decoded, v.decoded, "decoded mismatch: {}", v.name);
    }
}

#[test]
fn ima_roundtrip_covers_all_opus_class_configs() {
    for &rate in &OPUS_CLASS_SAMPLE_RATES {
        for channels in 1u8..=2 {
            for &duration_us in &OPUS_CLASS_FRAME_US {
                let config = FrameConfig::opus_class(rate, channels, duration_us).unwrap();
                let mut encoder = make_encoder(config);
                let mut decoder = make_decoder(config);
                let mut packet = Vec::new();
                for frame in 0..3u32 {
                    packet.clear();
                    // 每个声道生成 440 Hz 正弦（定点近似），幅度 12000。
                    let spc = usize::from(config.samples_per_channel);
                    let mut pcm = vec![0i16; config.sample_count()];
                    for n in 0..spc {
                        let phase = n as f64 * 2.0 * std::f64::consts::PI * 440.0 / f64::from(rate);
                        let value = (phase.sin() * 12_000.0).round() as i16;
                        for ch in 0..usize::from(channels) {
                            pcm[n * usize::from(channels) + ch] = value;
                        }
                    }
                    let info = encoder.encode_into(&pcm, &mut packet).unwrap();
                    assert_eq!(info.frame_index, frame);
                    let expected_payload = config.sample_count().div_ceil(2);
                    assert_eq!(info.payload_bytes as usize, expected_payload);
                    assert!(expected_payload < config.sample_count() * 2);

                    let mut decoded = Vec::new();
                    let back = decoder.decode_into(&packet, &mut decoded).unwrap();
                    assert_eq!(back.frame_index, frame);
                    assert_eq!(decoded.len(), config.sample_count());
                    assert!(!back.concealed);
                    if config.sample_count() >= 64 {
                        let signal: f64 = pcm.iter().map(|&x| f64::from(x) * f64::from(x)).sum();
                        let error: f64 = pcm
                            .iter()
                            .zip(decoded.iter())
                            .map(|(&a, &b)| f64::from(a - b) * f64::from(a - b))
                            .sum();
                        let snr = 10.0 * (signal / error.max(1.0)).log10();
                        assert!(
                            snr > 5.0,
                            "rate={rate} ch={channels} us={duration_us} snr={snr:.2}"
                        );
                    }
                }
                assert_eq!(decoder.expected_index(), 3);
            }
        }
    }
}

#[test]
fn backend_state_is_continuous_across_frames() {
    let config = FrameConfig::new(8_000, 1, 4).unwrap();
    let mut encoder = make_encoder(config);
    let first: Vec<i16> = vec![1000, 2000, 3000, 4000];
    let second: Vec<i16> = vec![5000, 4000, 3000, 2000];
    let mut p0 = Vec::new();
    let mut p1 = Vec::new();
    encoder.encode_into(&first, &mut p0).unwrap();
    encoder.encode_into(&second, &mut p1).unwrap();

    // 直接后端：连续编码两帧的载荷应与适配编码器两帧载荷拼接一致。
    let mut backend = ImaAdpcmBackend::new(config).unwrap();
    let mut payload_a = Vec::new();
    backend.encode_payload(&first, &mut payload_a).unwrap();
    let first_len = payload_a.len();
    backend.encode_payload(&second, &mut payload_a).unwrap();
    assert_eq!(&p0[LOSSY_HEADER_BYTES..], &payload_a[..first_len]);
    assert_eq!(&p1[LOSSY_HEADER_BYTES..], &payload_a[first_len..]);

    // 重置后的编码器从零状态出发，第二帧结果会不同（证明状态确实跨帧保持）。
    encoder.reset();
    let mut p0_again = Vec::new();
    let mut p1_again = Vec::new();
    encoder.encode_into(&first, &mut p0_again).unwrap();
    encoder.encode_into(&second, &mut p1_again).unwrap();
    assert_eq!(p0, p0_again);
    assert_eq!(p1, p1_again);

    let mut reset_after_first = make_encoder(config);
    reset_after_first
        .encode_into(&first, &mut Vec::new())
        .unwrap();
    reset_after_first.backend_mut().reset_state();
    let mut fresh_second = Vec::new();
    reset_after_first
        .encode_into(&second, &mut fresh_second)
        .unwrap();
    let mut fresh_backend = ImaAdpcmBackend::new(config).unwrap();
    let mut fresh_payload = Vec::new();
    fresh_backend
        .encode_payload(&second, &mut fresh_payload)
        .unwrap();
    assert_eq!(
        &fresh_second[LOSSY_HEADER_BYTES..],
        fresh_payload.as_slice()
    );
    // 连续状态编码的第二帧与从零状态编码同一帧不同，证明状态确实跨帧延续。
    assert_ne!(&p1[LOSSY_HEADER_BYTES..], fresh_payload.as_slice());
}

#[test]
fn lost_and_corrupt_packets_are_isolated_without_sample_leaks() {
    let config = FrameConfig::opus_class(48_000, 2, 20_000).unwrap();
    let mut encoder = make_encoder(config);
    let mut decoder = make_decoder(config);
    let mut seed = 0x0BAD_5EED;
    let mut packets = Vec::new();
    let mut inputs = Vec::new();
    for _ in 0..10 {
        let pcm: Vec<i16> = (0..config.sample_count())
            .map(|_| (lcg(&mut seed) % 24_000) as i16 - 12_000)
            .collect();
        let mut packet = Vec::new();
        encoder.encode_into(&pcm, &mut packet).unwrap();
        packets.push(packet);
        inputs.push(pcm);
    }

    let lost = [1usize, 4, 7];
    let mut out = Vec::new();
    for (index, packet) in packets.iter().enumerate() {
        if lost.contains(&index) {
            let info = decoder.conceal_into(&mut out).unwrap();
            assert_eq!(info.frame_index, index as u32);
            assert!(info.concealed);
            assert_eq!(info.payload_bytes, 0);
            let start = out.len() - config.sample_count();
            assert!(out[start..].iter().all(|&x| x == 0));
            continue;
        }
        let mut bad = packet.clone();
        let flip = (lcg(&mut seed) as usize) % bad.len();
        bad[flip] ^= 0x40;
        let before_len = out.len();
        let err = decoder.decode_into(&bad, &mut out).unwrap_err();
        assert!(matches!(err, FrameError::BadCrc { .. }), "{err:?}");
        assert_eq!(out.len(), before_len);

        let info = decoder.decode_into(packet, &mut out).unwrap();
        assert_eq!(info.frame_index, index as u32);
        assert_eq!(out.len(), before_len + config.sample_count());
        assert!(out[before_len..]
            .iter()
            .zip(inputs[index].iter())
            .all(|(&decoded, &original)| {
                i32::from(decoded - original).abs() <= i32::from(original).abs() + 8_000
            }));
    }
    assert_eq!(decoder.expected_index(), 10);
    assert_eq!(out.len(), 10 * config.sample_count());
    assert_eq!(inputs.len(), 10);
}

#[test]
fn backend_errors_map_to_stages_and_never_mutate_caller_buffers() {
    let config = FrameConfig::new(8_000, 1, 4).unwrap();

    struct Scripted {
        config: FrameConfig,
        encode: Result<usize, BackendError>,
        decode: Result<usize, BackendError>,
        conceal: Result<usize, BackendError>,
    }
    impl LossyBackend for Scripted {
        fn config(&self) -> FrameConfig {
            self.config
        }
        fn format(&self) -> u8 {
            1
        }
        fn encode_payload(&mut self, _: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
            match self.encode {
                Ok(n) => {
                    payload.extend(std::iter::repeat_n(0u8, n));
                    Ok(())
                }
                Err(e) => Err(e),
            }
        }
        fn decode_payload(&mut self, _: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
            match self.decode {
                Ok(n) => {
                    out.extend(std::iter::repeat_n(0i16, n));
                    Ok(())
                }
                Err(e) => Err(e),
            }
        }
        fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
            match self.conceal {
                Ok(n) => {
                    out.extend(std::iter::repeat_n(0i16, n));
                    Ok(())
                }
                Err(e) => Err(e),
            }
        }
        fn reset_state(&mut self) {}
    }

    let failing = Scripted {
        config,
        encode: Err(BackendError::Failed(0x0011)),
        decode: Err(BackendError::Failed(0x0022)),
        conceal: Err(BackendError::Failed(0x0033)),
    };
    let mut encoder = LossyEncoder::new(config, failing).unwrap();
    let mut bytes_out = b"keep".to_vec();
    assert_eq!(
        encoder
            .encode_into(&[1, 2, 3, 4], &mut bytes_out)
            .unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Encode,
            code: 0x0011
        }
    );
    assert_eq!(bytes_out, b"keep");
    assert_eq!(encoder.next_index(), 0);

    let packet_config = config;
    let packet = {
        let mut good = make_encoder(packet_config);
        let mut packet = Vec::new();
        good.encode_into(&[0; 4], &mut packet).unwrap();
        packet
    };
    let mut decoder = LossyDecoder::new(config, {
        let mut s = Scripted {
            config,
            encode: Ok(2),
            decode: Err(BackendError::Failed(0x0022)),
            conceal: Err(BackendError::Failed(0x0033)),
        };
        s.reset_state();
        s
    })
    .unwrap();
    let mut samples_out = vec![9i16];
    assert_eq!(
        decoder.decode_into(&packet, &mut samples_out).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Decode,
            code: 0x0022
        }
    );
    assert_eq!(samples_out, vec![9]);
    assert_eq!(decoder.expected_index(), 0);
    assert_eq!(
        decoder.conceal_into(&mut samples_out).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Conceal,
            code: 0x0033
        }
    );
    assert_eq!(samples_out, vec![9]);
    assert_eq!(decoder.expected_index(), 0);

    // 后端返回样本数不对：适配层用稳定错误码拒绝，同样无副作用。
    let mut wrong_size = LossyDecoder::new(config, {
        let mut s = Scripted {
            config,
            encode: Ok(2),
            decode: Ok(3),
            conceal: Ok(5),
        };
        s.reset_state();
        s
    })
    .unwrap();
    let mut out2 = vec![7i16];
    assert_eq!(
        wrong_size.decode_into(&packet, &mut out2).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Decode,
            code: ADAPTER_ERR_OUTPUT_SIZE
        }
    );
    assert_eq!(out2, vec![7]);
    assert_eq!(wrong_size.expected_index(), 0);
    assert_eq!(
        wrong_size.conceal_into(&mut out2).unwrap_err(),
        FrameError::Backend {
            stage: BackendStage::Conceal,
            code: ADAPTER_ERR_OUTPUT_SIZE
        }
    );
    assert_eq!(out2, vec![7]);
    assert_eq!(wrong_size.expected_index(), 0);

    // UnsupportedConfig 直接映射，不带上阶段错误码。
    let mut unsupported = LossyEncoder::new(
        config,
        Scripted {
            config,
            encode: Err(BackendError::UnsupportedConfig),
            decode: Ok(4),
            conceal: Ok(4),
        },
    )
    .unwrap();
    assert_eq!(
        unsupported
            .encode_into(&[0; 4], &mut bytes_out)
            .unwrap_err(),
        FrameError::UnsupportedConfig
    );
    assert_eq!(bytes_out, b"keep");
}
