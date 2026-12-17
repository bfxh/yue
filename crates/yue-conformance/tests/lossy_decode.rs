//! `YLA1` 有损解码一致性：错误短路优先级（容器 → 序号 → IMA 载荷长度 → 成功）
//! 与 Lean `Yue.LossyDecode` 模型逐项对应。

use yue_codec::lossy_wire::{LOSSY_OFFSET_CRC, LOSSY_OFFSET_PAYLOAD_LEN};
use yue_codec::{
    BackendError, BackendStage, FrameConfig, FrameDecoder, FrameEncoder, FrameError,
    ImaAdpcmBackend, LossyBackend, LossyDecoder, LossyEncoder, IMA_ERR_PAYLOAD_SIZE,
    LOSSY_FORMAT_IMA_ADPCM, LOSSY_HEADER_BYTES, LOSSY_MAGIC, LOSSY_VERSION,
};

/// 产生比 IMA 预期少 1 字节载荷的合法容器后端，用来单独验证载荷长度检查。
struct ShortPayloadBackend {
    config: FrameConfig,
}

impl LossyBackend for ShortPayloadBackend {
    fn config(&self) -> FrameConfig {
        self.config
    }

    fn format(&self) -> u8 {
        LOSSY_FORMAT_IMA_ADPCM
    }

    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError> {
        let short = pcm.len().div_ceil(2) - 1;
        payload.resize(payload.len() + short, 0);
        Ok(())
    }

    fn decode_payload(&mut self, _payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError> {
        out.resize(out.len() + self.config.sample_count(), 0);
        Ok(())
    }

    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError> {
        out.resize(out.len() + self.config.sample_count(), 0);
        Ok(())
    }

    fn reset_state(&mut self) {}
}

fn ima_decoder(config: FrameConfig, expected_index: u32) -> LossyDecoder<ImaAdpcmBackend> {
    LossyDecoder::with_start_index(
        config,
        ImaAdpcmBackend::new(config).unwrap(),
        expected_index,
    )
    .unwrap()
}

fn decode_error(config: FrameConfig, packet: &[u8], expected_index: u32) -> FrameError {
    let mut decoder = ima_decoder(config, expected_index);
    let mut out = Vec::new();
    decoder.decode_into(packet, &mut out).unwrap_err()
}

fn set_u32_le(bytes: &mut [u8], offset: usize, value: u32) {
    bytes[offset..offset + 4].copy_from_slice(&value.to_le_bytes());
}

#[test]
fn yla1_decode_error_priority_matches_lean_order() {
    let config = FrameConfig::new(48_000, 1, 8).unwrap();
    let pcm: Vec<i16> = vec![1000, -1000, 2000, -2000, 3000, -3000, 4000, -4000];
    let mut encoder = LossyEncoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap();
    let mut packet = Vec::new();
    let info = encoder.encode_into(&pcm, &mut packet).unwrap();
    let payload_len = ImaAdpcmBackend::payload_bytes(&config);
    assert_eq!(payload_len, 4);
    assert_eq!(info.payload_bytes as usize, payload_len);
    assert_eq!(&packet[..4], &LOSSY_MAGIC);
    assert_eq!(packet[4], LOSSY_VERSION);
    assert_eq!(packet[5], LOSSY_FORMAT_IMA_ADPCM);
    assert_eq!(packet.len(), LOSSY_HEADER_BYTES + payload_len);

    // 1) 头长不足 26。
    assert_eq!(
        decode_error(config, &packet[..LOSSY_HEADER_BYTES - 1], 0),
        FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES,
            got: LOSSY_HEADER_BYTES - 1,
        }
    );

    // 2) 魔数、版本、格式、配置、长度全坏，但魔数最优先。
    let mut bad = packet.clone();
    bad[0] = b'X';
    bad[4] = 9;
    bad[5] = 9;
    bad[6] = 9;
    bad[7] = 9;
    set_u32_le(&mut bad, LOSSY_OFFSET_PAYLOAD_LEN, 999);
    assert_eq!(decode_error(config, &bad, 0), FrameError::BadMagic);

    // 3) 魔数恢复，版本优先于格式/保留/配置/长度。
    bad[0..4].copy_from_slice(&LOSSY_MAGIC);
    assert_eq!(decode_error(config, &bad, 0), FrameError::BadVersion(9));

    // 4) 版本恢复，格式优先。
    bad[4] = LOSSY_VERSION;
    assert_eq!(decode_error(config, &bad, 0), FrameError::BadFormat(9));

    // 5) 格式恢复，保留字节优先。
    bad[5] = LOSSY_FORMAT_IMA_ADPCM;
    assert_eq!(decode_error(config, &bad, 0), FrameError::BadReserved(9));

    // 6) 保留字节恢复，配置不匹配优先于长度/CRC。
    bad[7] = 0;
    assert_eq!(decode_error(config, &bad, 0), FrameError::ConfigMismatch);

    // 7) 配置恢复，长度截断优先于 CRC。
    bad[6] = 1;
    set_u32_le(&mut bad, LOSSY_OFFSET_PAYLOAD_LEN, 8);
    assert_eq!(
        decode_error(config, &bad, 0),
        FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES + 8,
            got: packet.len(),
        }
    );

    // 8) 声明长度小于实际包长：尾随字节优先于 CRC。
    set_u32_le(&mut bad, LOSSY_OFFSET_PAYLOAD_LEN, 3);
    assert_eq!(
        decode_error(config, &bad, 0),
        FrameError::TrailingBytes {
            expected: LOSSY_HEADER_BYTES + 3,
            got: packet.len(),
        }
    );

    // 9) 头合法、载荷长度合法但 CRC 错。
    let mut bad_crc = packet.clone();
    let last = bad_crc.len() - 1;
    bad_crc[last] ^= 0x40;
    assert!(matches!(
        decode_error(config, &bad_crc, 0),
        FrameError::BadCrc { .. }
    ));

    // 10) 用合法容器携带 3 字节载荷（IMA 期望 4 字节）且序号为 7：
    //     期待 0 时先报 OutOfOrder，而不是 IMA 载荷长度错误。
    let mut short_encoder =
        LossyEncoder::with_start_index(config, ShortPayloadBackend { config }, 7).unwrap();
    let mut short_packet = Vec::new();
    short_encoder.encode_into(&pcm, &mut short_packet).unwrap();
    assert_eq!(short_packet.len(), LOSSY_HEADER_BYTES + 3);
    assert_eq!(
        decode_error(config, &short_packet, 0),
        FrameError::OutOfOrder {
            expected: 0,
            got: 7,
        }
    );

    // 11) 序号匹配后才进入 IMA 后端载荷长度检查。
    assert_eq!(
        decode_error(config, &short_packet, 7),
        FrameError::Backend {
            stage: BackendStage::Decode,
            code: IMA_ERR_PAYLOAD_SIZE,
        }
    );

    // 12) 全合法：成功解码且序号前进到 1。
    let mut decoder = ima_decoder(config, 0);
    let mut decoded = Vec::new();
    let ok = decoder.decode_into(&packet, &mut decoded).unwrap();
    assert_eq!(ok.frame_index, 0);
    assert_eq!(ok.payload_bytes as usize, payload_len);
    assert!(!ok.concealed);
    assert_eq!(decoded.len(), config.sample_count());
    assert_eq!(decoder.expected_index(), 1);

    // 13) 同一合法包再次解码：序号错在改动输出与后端状态之前被拒绝。
    let before_len = decoded.len();
    assert_eq!(
        decoder.decode_into(&packet, &mut decoded).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 1,
            got: 0,
        }
    );
    assert_eq!(decoded.len(), before_len);
    assert_eq!(decoder.expected_index(), 1);
}

#[test]
fn yla1_decode_success_preconditions_and_payload_ceiling_match_lean() {
    // IMA 载荷字节数 = ceil(sampleCount / 2)，与 Lean `imaPayloadBytes` 一致。
    for channels in 1u8..=2 {
        for samples_per_channel in 1u16..=32 {
            let config = FrameConfig::new(48_000, channels, samples_per_channel).unwrap();
            let samples = usize::from(channels) * usize::from(samples_per_channel);
            let bytes = ImaAdpcmBackend::payload_bytes(&config);
            assert_eq!(
                bytes,
                samples.div_ceil(2),
                "{channels}ch x {samples_per_channel}"
            );
            assert!(samples <= 2 * bytes);
            assert!(2 * bytes <= samples + 1);
            if samples % 2 == 0 {
                assert_eq!(bytes, samples / 2);
            } else {
                assert_eq!(bytes, samples / 2 + 1);
            }
        }
    }

    // 立体声奇数每声道样本：载荷向上取整，解码只输出 2 * 5 个样本。
    let odd = FrameConfig::new(48_000, 2, 5).unwrap();
    let pcm: Vec<i16> = (0..odd.sample_count())
        .map(|i| (i as i16 * 137) - 1200)
        .collect();
    let mut encoder = LossyEncoder::new(odd, ImaAdpcmBackend::new(odd).unwrap()).unwrap();
    let mut odd_packet = Vec::new();
    encoder.encode_into(&pcm, &mut odd_packet).unwrap();
    assert_eq!(ImaAdpcmBackend::payload_bytes(&odd), 5);
    assert_eq!(odd_packet.len(), LOSSY_HEADER_BYTES + 5);
    assert_eq!(
        u32::from_le_bytes(
            odd_packet[LOSSY_OFFSET_PAYLOAD_LEN..LOSSY_OFFSET_PAYLOAD_LEN + 4]
                .try_into()
                .unwrap()
        ),
        5
    );
    let mut odd_decoder = ima_decoder(odd, 0);
    let mut odd_out = Vec::new();
    let odd_info = odd_decoder.decode_into(&odd_packet, &mut odd_out).unwrap();
    assert_eq!(odd_info.payload_bytes, 5);
    assert_eq!(odd_out.len(), 10);

    // 合法包成功路径满足 Lean 成功前置条件：头字段正确、总长 = 26 + payload_len、
    // 序号匹配、CRC 在偏移 22 且非零值参与校验。
    let config = FrameConfig::new(48_000, 2, 8).unwrap();
    let pcm: Vec<i16> = (0..config.sample_count())
        .map(|i| ((i * 733) % 20_001) as i16 - 10_000)
        .collect();
    let mut encoder = LossyEncoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap();
    let mut packet = Vec::new();
    encoder.encode_into(&pcm, &mut packet).unwrap();
    let payload = ImaAdpcmBackend::payload_bytes(&config);
    assert_eq!(payload, 8);
    assert_eq!(packet.len(), LOSSY_HEADER_BYTES + payload);
    assert_eq!(&packet[..4], &LOSSY_MAGIC);
    assert_eq!(packet[4], LOSSY_VERSION);
    assert_eq!(packet[5], LOSSY_FORMAT_IMA_ADPCM);
    assert_eq!(packet[6], 2);
    assert_eq!(packet[7], 0);
    assert_eq!(
        u32::from_le_bytes(packet[8..12].try_into().unwrap()),
        48_000
    );
    assert_eq!(u16::from_le_bytes(packet[12..14].try_into().unwrap()), 8);
    assert_eq!(u32::from_le_bytes(packet[14..18].try_into().unwrap()), 0);
    assert_eq!(
        u32::from_le_bytes(
            packet[LOSSY_OFFSET_PAYLOAD_LEN..LOSSY_OFFSET_PAYLOAD_LEN + 4]
                .try_into()
                .unwrap()
        ),
        payload as u32
    );
    let crc = u32::from_le_bytes(
        packet[LOSSY_OFFSET_CRC..LOSSY_OFFSET_CRC + 4]
            .try_into()
            .unwrap(),
    );
    // 用公开 API 校验编码器写入的 CRC 与 Lean 模型的抽象 `actualCrc` 对应。
    yue_codec::lossy_wire::verify_crc(&packet[..22], &packet[LOSSY_HEADER_BYTES..], crc).unwrap();

    // 重新生成一个期待序号为 0 的包（上面编码器已前进到 1）。
    let mut encoder = LossyEncoder::new(config, ImaAdpcmBackend::new(config).unwrap()).unwrap();
    let mut packet = Vec::new();
    encoder.encode_into(&pcm, &mut packet).unwrap();
    let mut decoder = ima_decoder(config, 0);
    let mut decoded = Vec::new();
    let info = decoder.decode_into(&packet, &mut decoded).unwrap();
    assert_eq!(info.frame_index, 0);
    assert_eq!(info.payload_bytes as usize, payload);
    assert_eq!(decoded.len(), config.sample_count());
    assert_eq!(decoder.expected_index(), 1);
}
