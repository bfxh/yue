//! `YFR1` PCM16 帧容器字节布局与错误优先级性质测试（对应 Lean
//! `Yue.FrameWire` 的头部偏移、校验顺序与成功前置条件）。

#![forbid(unsafe_code)]

use yue_codec::{
    FrameConfig, FrameDecoder, FrameEncoder, FrameError, PcmFrameDecoder, PcmFrameEncoder,
    FRAME_HEADER_BYTES, FRAME_MAGIC, FRAME_VERSION,
};

const OFFSET_VERSION: usize = 4;
const OFFSET_FORMAT: usize = 5;
const OFFSET_CHANNELS: usize = 6;
const OFFSET_RESERVED: usize = 7;
const OFFSET_SAMPLE_RATE: usize = 8;
const OFFSET_SAMPLES: usize = 12;
const OFFSET_INDEX: usize = 14;
const OFFSET_PAYLOAD_LEN: usize = 18;
const OFFSET_CRC: usize = 22;

fn cfg() -> FrameConfig {
    FrameConfig::new(48_000, 2, 4).unwrap()
}

fn encode_packet(start_index: u32) -> Vec<u8> {
    let cfg = cfg();
    let mut encoder = PcmFrameEncoder::with_start_index(cfg, start_index).unwrap();
    let pcm: Vec<i16> = (0..8).map(|i| (i as i16 - 4) * 300).collect();
    let mut packet = Vec::new();
    encoder.encode_into(&pcm, &mut packet).unwrap();
    packet
}

#[test]
fn yfr1_header_layout_matches_lean_model() {
    assert_eq!(FRAME_HEADER_BYTES, 26);
    assert_eq!(FRAME_MAGIC, *b"YFR1");
    assert_eq!(FRAME_VERSION, 1);
    let packet = encode_packet(0x0102_0304);
    assert_eq!(&packet[..4], b"YFR1");
    assert_eq!(packet[OFFSET_VERSION], 1);
    assert_eq!(packet[OFFSET_FORMAT], 1);
    assert_eq!(packet[OFFSET_CHANNELS], 2);
    assert_eq!(packet[OFFSET_RESERVED], 0);
    assert_eq!(
        &packet[OFFSET_SAMPLE_RATE..OFFSET_SAMPLE_RATE + 4],
        &48_000u32.to_le_bytes()
    );
    assert_eq!(
        &packet[OFFSET_SAMPLES..OFFSET_SAMPLES + 2],
        &4u16.to_le_bytes()
    );
    assert_eq!(
        &packet[OFFSET_INDEX..OFFSET_INDEX + 4],
        &0x0102_0304u32.to_le_bytes()
    );
    assert_eq!(
        &packet[OFFSET_PAYLOAD_LEN..OFFSET_PAYLOAD_LEN + 4],
        &16u32.to_le_bytes()
    );
    assert_eq!(OFFSET_CRC + 4, FRAME_HEADER_BYTES);
    assert_eq!(packet.len(), OFFSET_CRC + 4 + 16);
}

#[test]
fn yfr1_error_priority_matches_lean_order() {
    let cfg = cfg();
    let valid = encode_packet(0);
    // 期待序号故意不匹配：合法包会触发 OutOfOrder，畸形包必须先报解析错误。
    let decoder = PcmFrameDecoder::with_start_index(cfg, 99).unwrap();
    let mut out = Vec::new();

    // 1. 头部长度不足优先于任何字段错误。
    let mut p = valid.clone();
    p.truncate(10);
    p[0] = b'X';
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::Truncated {
            expected: FRAME_HEADER_BYTES,
            got: 10
        }
    );

    // 2. 魔数优先于版本/格式/保留/配置/载荷/CRC。
    let mut p = valid.clone();
    p[0] = b'X';
    p[OFFSET_VERSION] = 2;
    p[OFFSET_FORMAT] = 9;
    p[OFFSET_RESERVED] = 1;
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::BadMagic
    );

    // 3. 版本优先于格式/保留/配置/载荷/CRC。
    let mut p = valid.clone();
    p[OFFSET_VERSION] = 2;
    p[OFFSET_FORMAT] = 9;
    p[OFFSET_RESERVED] = 1;
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::BadVersion(2)
    );

    // 4. 格式优先于保留/配置/载荷/CRC。
    let mut p = valid.clone();
    p[OFFSET_FORMAT] = 9;
    p[OFFSET_RESERVED] = 1;
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::BadFormat(9)
    );

    // 5. 保留字节优先于配置/载荷/CRC。
    let mut p = valid.clone();
    p[OFFSET_RESERVED] = 1;
    p[OFFSET_CHANNELS] = 1;
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::BadReserved(1)
    );

    // 6. 配置优先于载荷长度/尾随/CRC。
    let mut p = valid.clone();
    p[OFFSET_CHANNELS] = 1;
    p[OFFSET_PAYLOAD_LEN..OFFSET_PAYLOAD_LEN + 4].copy_from_slice(&18u32.to_le_bytes());
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::ConfigMismatch
    );

    // 7. 载荷长度优先于尾随/CRC。
    let mut p = valid.clone();
    p[OFFSET_PAYLOAD_LEN..OFFSET_PAYLOAD_LEN + 4].copy_from_slice(&18u32.to_le_bytes());
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::PayloadSize {
            expected: 16,
            got: 18
        }
    );

    // 8. 总长度截断优先于 CRC（同时破坏载荷使 CRC 不匹配）。
    let mut p = valid.clone();
    let last = p.len() - 1;
    p[last] ^= 0x01;
    p.pop();
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::Truncated {
            expected: FRAME_HEADER_BYTES + 16,
            got: FRAME_HEADER_BYTES + 15
        }
    );

    // 9. 尾随字节优先于 CRC。
    let mut p = valid.clone();
    let last = p.len() - 1;
    p[last] ^= 0x01;
    p.push(0);
    assert_eq!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::TrailingBytes {
            expected: FRAME_HEADER_BYTES + 16,
            got: FRAME_HEADER_BYTES + 17
        }
    );

    // 10. 长度合法时 CRC 先于序号检查。
    let mut p = valid.clone();
    let last = p.len() - 1;
    p[last] ^= 0x01;
    assert!(matches!(
        decoder.clone().decode_into(&p, &mut out).unwrap_err(),
        FrameError::BadCrc { .. }
    ));

    // 11. 解析全通过后，序号不匹配才返回 OutOfOrder。
    assert_eq!(
        decoder.clone().decode_into(&valid, &mut out).unwrap_err(),
        FrameError::OutOfOrder {
            expected: 99,
            got: 0
        }
    );

    // 12. 等价配置、期待序号匹配时成功且输出样本正确。
    let mut ok_decoder = PcmFrameDecoder::new(cfg).unwrap();
    let info = ok_decoder.decode_into(&valid, &mut out).unwrap();
    assert_eq!(info.frame_index, 0);
    assert_eq!(info.payload_bytes, 16);
    assert_eq!(out.len(), 8);
    assert_eq!(out[0], -1200);
}
