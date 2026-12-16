//! `Yue.Wire` 扩展模型对应的一致性测试：大端/小端字节往返、多字节字段串
//! 编解码精化，以及 `YLA1` 26 字节头部由字段串拼接的逐字节对拍。

#![forbid(unsafe_code)]

use yue_codec::lossy_wire::{encode_header, read_header, LOSSY_HEADER_BYTES, LOSSY_VERSION};
use yue_codec::FrameConfig;

fn le_bytes(width: usize, mut value: u64) -> Vec<u64> {
    let mut out = Vec::with_capacity(width);
    for _ in 0..width {
        out.push(value % 256);
        value /= 256;
    }
    out
}

fn be_bytes(width: usize, value: u64) -> Vec<u64> {
    let mut out = le_bytes(width, value);
    out.reverse();
    out
}

fn from_le(bytes: &[u64]) -> u64 {
    let mut value = 0u64;
    for &b in bytes.iter().rev() {
        value = value * 256 + (b % 256);
    }
    value
}

fn from_be(bytes: &[u64]) -> u64 {
    let mut value = 0u64;
    for &b in bytes {
        value = value * 256 + (b % 256);
    }
    value
}

fn take_field_le(width: usize, bytes: &[u64]) -> Option<(u64, &[u64])> {
    if bytes.len() < width {
        None
    } else {
        Some((from_le(&bytes[..width]), &bytes[width..]))
    }
}

fn take_field_be(width: usize, bytes: &[u64]) -> Option<(u64, &[u64])> {
    if bytes.len() < width {
        None
    } else {
        Some((from_be(&bytes[..width]), &bytes[width..]))
    }
}

fn encode_fields_le(fields: &[(usize, u64)]) -> Vec<u64> {
    let mut out = Vec::new();
    for &(width, value) in fields {
        out.extend(le_bytes(width, value));
    }
    out
}

fn encode_fields_be(fields: &[(usize, u64)]) -> Vec<u64> {
    let mut out = Vec::new();
    for &(width, value) in fields {
        out.extend(be_bytes(width, value));
    }
    out
}

fn decode_fields_le(widths: &[usize], bytes: &[u64]) -> Option<Vec<u64>> {
    let mut rest = bytes;
    let mut values = Vec::with_capacity(widths.len());
    for &width in widths {
        let (value, tail) = take_field_le(width, rest)?;
        values.push(value);
        rest = tail;
    }
    if rest.is_empty() {
        Some(values)
    } else {
        None
    }
}

fn decode_fields_be(widths: &[usize], bytes: &[u64]) -> Option<Vec<u64>> {
    let mut rest = bytes;
    let mut values = Vec::with_capacity(widths.len());
    for &width in widths {
        let (value, tail) = take_field_be(width, rest)?;
        values.push(value);
        rest = tail;
    }
    if rest.is_empty() {
        Some(values)
    } else {
        None
    }
}

fn lcg(seed: &mut u64) -> u64 {
    *seed = seed
        .wrapping_mul(6_364_136_223_846_793_005)
        .wrapping_add(1_442_695_040_888_963_407);
    *seed >> 16
}

#[test]
fn big_endian_and_little_endian_roundtrip_for_widths_one_to_four() {
    let values = [
        0u64,
        1,
        127,
        128,
        255,
        256,
        257,
        65_535,
        65_536,
        16_777_215,
        16_777_216,
        4_294_967_295,
    ];
    for width in 1usize..=4 {
        let limit = 1u64 << (8 * width);
        for &value in &values {
            if value >= limit {
                continue;
            }
            let le = le_bytes(width, value);
            let be = be_bytes(width, value);
            assert_eq!(le.len(), width);
            assert_eq!(be.len(), width);
            assert_eq!(from_le(&le), value);
            assert_eq!(from_be(&be), value);
            assert_eq!(
                from_be(&le.iter().copied().rev().collect::<Vec<_>>()),
                value
            );
            assert_eq!(be, le.iter().copied().rev().collect::<Vec<_>>());
        }
        let max = limit - 1;
        assert_eq!(from_le(&le_bytes(width, max)), max);
        assert_eq!(from_be(&be_bytes(width, max)), max);
    }
}

#[test]
fn field_streams_roundtrip_little_and_big_endian() {
    let mut seed = 0x5EED_CAFE;
    for case in 0..200 {
        let count = 1 + (lcg(&mut seed) % 5) as usize;
        let mut fields = Vec::with_capacity(count);
        for _ in 0..count {
            let width = 1 + (lcg(&mut seed) % 4) as usize;
            let limit = 1u64 << (8 * width);
            let value = lcg(&mut seed) % limit;
            fields.push((width, value));
        }
        let widths: Vec<usize> = fields.iter().map(|&(w, _)| w).collect();
        let values: Vec<u64> = fields.iter().map(|&(_, v)| v).collect();

        let encoded_le = encode_fields_le(&fields);
        let encoded_be = encode_fields_be(&fields);
        assert_eq!(
            decode_fields_le(&widths, &encoded_le),
            Some(values.clone()),
            "case {case}"
        );
        assert_eq!(
            decode_fields_be(&widths, &encoded_be),
            Some(values.clone()),
            "case {case}"
        );

        if !encoded_le.is_empty() {
            let mut truncated = encoded_le.clone();
            truncated.pop();
            assert_eq!(decode_fields_le(&widths, &truncated), None, "case {case}");
            let mut extended = encoded_le;
            extended.push(0);
            assert_eq!(decode_fields_le(&widths, &extended), None, "case {case}");
        }
    }
}

#[test]
fn yla1_header_is_exact_concatenation_of_named_le_fields() {
    let config = FrameConfig::new(48_000, 2, 960).unwrap();
    let format = 200u8;
    let frame_index = 0x1122_3344u32;
    let payload_len = 0x5566_7788u32;
    let crc = 0x99AA_BBCCu32;
    let header = encode_header(config, format, frame_index, payload_len, crc);

    let mut expected = Vec::new();
    expected.extend_from_slice(b"YLA1");
    expected.push(LOSSY_VERSION);
    expected.push(format);
    expected.push(config.channels);
    expected.push(0);
    expected.extend_from_slice(&config.sample_rate.to_le_bytes());
    expected.extend_from_slice(&config.samples_per_channel.to_le_bytes());
    expected.extend_from_slice(&frame_index.to_le_bytes());
    expected.extend_from_slice(&payload_len.to_le_bytes());
    expected.extend_from_slice(&crc.to_le_bytes());

    assert_eq!(expected.len(), LOSSY_HEADER_BYTES);
    assert_eq!(header.to_vec(), expected);
    let parsed = read_header(&expected).unwrap();
    assert_eq!(parsed.magic, *b"YLA1");
    assert_eq!(parsed.version, LOSSY_VERSION);
    assert_eq!(parsed.format, format);
    assert_eq!(parsed.channels, config.channels);
    assert_eq!(parsed.reserved, 0);
    assert_eq!(parsed.sample_rate, config.sample_rate);
    assert_eq!(parsed.samples_per_channel, config.samples_per_channel);
    assert_eq!(parsed.frame_index, frame_index);
    assert_eq!(parsed.payload_len, payload_len);
    assert_eq!(parsed.crc32, crc);
}
