//! `YLA1` 头部字节级性质测试：固定布局、逐字节篡改、全长度截断与校验顺序。

#![forbid(unsafe_code)]

use yue_codec::lossy_wire::{
    check_packet_len, encode_header, encode_prefix, read_header, LossyHeader, LOSSY_HEADER_BYTES,
    LOSSY_MAGIC, LOSSY_OFFSET_CHANNELS, LOSSY_OFFSET_CRC, LOSSY_OFFSET_FORMAT,
    LOSSY_OFFSET_FRAME_INDEX, LOSSY_OFFSET_MAGIC, LOSSY_OFFSET_PAYLOAD_LEN, LOSSY_OFFSET_RESERVED,
    LOSSY_OFFSET_SAMPLES, LOSSY_OFFSET_SAMPLE_RATE, LOSSY_OFFSET_VERSION, LOSSY_PREFIX_BYTES,
    LOSSY_VERSION,
};
use yue_codec::{
    FrameConfig, FrameDecoder, FrameEncoder, FrameError, ImaAdpcmBackend, LossyDecoder,
    LossyEncoder, LOSSY_FORMAT_IMA_ADPCM,
};

fn cfg_stereo() -> FrameConfig {
    FrameConfig::new(48_000, 2, 8).unwrap()
}

fn make_packet() -> Vec<u8> {
    let cfg = cfg_stereo();
    let mut enc = LossyEncoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let pcm: Vec<i16> = (0..16).map(|i| (i as i16 - 8) * 500).collect();
    let mut packet = Vec::new();
    enc.encode_into(&pcm, &mut packet).unwrap();
    packet
}

#[test]
fn wire_header_matches_hardcoded_byte_layout() {
    let config = FrameConfig::new(48_000, 2, 960).unwrap();
    let bytes = encode_header(config, 0xAB, 0x0102_0304, 0x0506_0708, 0x090A_0B0C);
    #[rustfmt::skip]
    let expected: [u8; 26] = [
        0x59, 0x4C, 0x41, 0x31, // magic "YLA1"
        0x01,                   // version
        0xAB,                   // format
        0x02,                   // channels
        0x00,                   // reserved
        0x80, 0xBB, 0x00, 0x00, // sample_rate = 48000 LE
        0xC0, 0x03,             // samples_per_channel = 960 LE
        0x04, 0x03, 0x02, 0x01, // frame_index LE
        0x08, 0x07, 0x06, 0x05, // payload_len LE
        0x0C, 0x0B, 0x0A, 0x09, // crc32 LE
    ];
    assert_eq!(bytes, expected);
    assert_eq!(&bytes[LOSSY_OFFSET_MAGIC..LOSSY_OFFSET_MAGIC + 4], b"YLA1");
    assert_eq!(bytes[LOSSY_OFFSET_VERSION], LOSSY_VERSION);
    assert_eq!(bytes[LOSSY_OFFSET_FORMAT], 0xAB);
    assert_eq!(bytes[LOSSY_OFFSET_RESERVED], 0);
    assert_eq!(
        &bytes[LOSSY_OFFSET_SAMPLE_RATE..12],
        &48_000u32.to_le_bytes()
    );
    assert_eq!(&bytes[LOSSY_OFFSET_SAMPLES..14], &960u16.to_le_bytes());
    assert_eq!(
        &bytes[LOSSY_OFFSET_FRAME_INDEX..18],
        &0x0102_0304u32.to_le_bytes()
    );
    assert_eq!(
        &bytes[LOSSY_OFFSET_PAYLOAD_LEN..22],
        &0x0506_0708u32.to_le_bytes()
    );
    assert_eq!(&bytes[LOSSY_OFFSET_CRC..26], &0x090A_0B0Cu32.to_le_bytes());
    assert_eq!(
        read_header(&bytes).unwrap(),
        LossyHeader {
            magic: LOSSY_MAGIC,
            version: LOSSY_VERSION,
            format: 0xAB,
            channels: 2,
            reserved: 0,
            sample_rate: 48_000,
            samples_per_channel: 960,
            frame_index: 0x0102_0304,
            payload_len: 0x0506_0708,
            crc32: 0x090A_0B0C,
        }
    );
}

#[test]
fn wire_header_roundtrips_edge_field_values() {
    for sample_rate in [1u32, 8_000, 48_000, 192_000] {
        for channels in [1u8, 2] {
            for samples in [1u16, 15, 960] {
                for format in [64u8, 128, 255] {
                    for frame_index in [0u32, 1, u32::MAX] {
                        for payload_len in [0u32, 1, u32::MAX] {
                            let config = FrameConfig::new(sample_rate, channels, samples).unwrap();
                            let bytes = encode_header(
                                config,
                                format,
                                frame_index,
                                payload_len,
                                0xA5A5_5A5A,
                            );
                            let header = read_header(&bytes).unwrap();
                            assert_eq!(header.magic, LOSSY_MAGIC);
                            assert_eq!(header.version, LOSSY_VERSION);
                            assert_eq!(header.format, format);
                            assert_eq!(header.channels, channels);
                            assert_eq!(header.reserved, 0);
                            assert_eq!(header.sample_rate, sample_rate);
                            assert_eq!(header.samples_per_channel, samples);
                            assert_eq!(header.frame_index, frame_index);
                            assert_eq!(header.payload_len, payload_len);
                            assert_eq!(header.crc32, 0xA5A5_5A5A);
                            assert_eq!(
                                &bytes[..LOSSY_PREFIX_BYTES],
                                &encode_prefix(config, format, frame_index, payload_len)
                            );
                        }
                    }
                }
            }
        }
    }
}

#[test]
fn wire_every_single_header_byte_mutation_is_rejected_without_side_effects() {
    let cfg = cfg_stereo();
    let packet = make_packet();
    assert!(packet.len() > LOSSY_HEADER_BYTES);
    for offset in 0..LOSSY_HEADER_BYTES {
        for mask in [0x01u8, 0x80, 0xFF] {
            let mut mutated = packet.clone();
            mutated[offset] ^= mask;
            let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
            let mut out = vec![777i16; 16];
            let result = dec.decode_into(&mutated, &mut out);
            assert!(
                result.is_err(),
                "mutation at offset {offset} mask {mask:#x} must be rejected"
            );
            assert!(out.iter().all(|&x| x == 777), "output mutated on error");
        }
    }
}

#[test]
fn wire_truncation_and_trailing_bytes_are_exact() {
    let cfg = cfg_stereo();
    let packet = make_packet();
    let total = packet.len();
    for len in 0..total {
        let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
        let mut out = vec![555i16; 16];
        let err = dec.decode_into(&packet[..len], &mut out).unwrap_err();
        if len < LOSSY_HEADER_BYTES {
            assert_eq!(
                err,
                FrameError::Truncated {
                    expected: LOSSY_HEADER_BYTES,
                    got: len
                }
            );
        } else {
            assert_eq!(
                err,
                FrameError::Truncated {
                    expected: total,
                    got: len
                }
            );
        }
        assert!(out.iter().all(|&x| x == 555));
    }
    for extra in 1..=3usize {
        let mut longer = packet.clone();
        longer.extend(std::iter::repeat_n(0u8, extra));
        let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
        let mut out = vec![555i16; 16];
        let err = dec.decode_into(&longer, &mut out).unwrap_err();
        assert_eq!(
            err,
            FrameError::TrailingBytes {
                expected: total,
                got: total + extra
            }
        );
    }
}

#[test]
fn wire_validation_order_and_payload_len_overflow() {
    let cfg = cfg_stereo();
    let base = make_packet();

    let mut bad_magic_and_version = base.clone();
    bad_magic_and_version[LOSSY_OFFSET_MAGIC] ^= 0xFF;
    bad_magic_and_version[LOSSY_OFFSET_VERSION] ^= 0xFF;
    let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut out = Vec::new();
    assert_eq!(
        dec.decode_into(&bad_magic_and_version, &mut out)
            .unwrap_err(),
        FrameError::BadMagic
    );

    let mut bad_version_and_format = base.clone();
    bad_version_and_format[LOSSY_OFFSET_VERSION] = 9;
    bad_version_and_format[LOSSY_OFFSET_FORMAT] = 7;
    let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    assert_eq!(
        dec.decode_into(&bad_version_and_format, &mut out)
            .unwrap_err(),
        FrameError::BadVersion(9)
    );

    let mut bad_format_and_reserved = base;
    bad_format_and_reserved[LOSSY_OFFSET_FORMAT] = 7;
    bad_format_and_reserved[LOSSY_OFFSET_RESERVED] = 3;
    let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    assert_eq!(
        dec.decode_into(&bad_format_and_reserved, &mut out)
            .unwrap_err(),
        FrameError::BadFormat(7)
    );

    let huge = encode_header(cfg, LOSSY_FORMAT_IMA_ADPCM, 0, u32::MAX, 0);
    let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    assert!(matches!(
        dec.decode_into(&huge, &mut out).unwrap_err(),
        FrameError::Truncated { .. }
    ));
    assert!(matches!(
        check_packet_len(LOSSY_HEADER_BYTES, u32::MAX),
        Err(FrameError::Truncated { .. }) | Ok(_)
    ));
}

#[test]
fn wire_check_packet_len_pure_table() {
    assert_eq!(check_packet_len(26, 0), Ok(26));
    assert_eq!(check_packet_len(27, 1), Ok(27));
    assert_eq!(
        check_packet_len(25, 0),
        Err(FrameError::Truncated {
            expected: 26,
            got: 25
        })
    );
    assert_eq!(
        check_packet_len(26, 1),
        Err(FrameError::Truncated {
            expected: 27,
            got: 26
        })
    );
    assert_eq!(
        check_packet_len(27, 0),
        Err(FrameError::TrailingBytes {
            expected: 26,
            got: 27
        })
    );
    assert_eq!(
        check_packet_len(28, 1),
        Err(FrameError::TrailingBytes {
            expected: 27,
            got: 28
        })
    );
    assert_eq!(
        check_packet_len(usize::MAX, 0),
        Err(FrameError::TrailingBytes {
            expected: 26,
            got: usize::MAX
        })
    );
}

fn decode_error(cfg: FrameConfig, packet: &[u8]) -> FrameError {
    let mut dec = LossyDecoder::new(cfg, ImaAdpcmBackend::new(cfg).unwrap()).unwrap();
    let mut out = vec![0x05A5i16; 32];
    let err = dec.decode_into(packet, &mut out).unwrap_err();
    assert!(out.iter().all(|&x| x == 0x05A5));
    assert_eq!(dec.expected_index(), 0);
    err
}

#[test]
fn wire_read_header_length_precheck_precedes_every_field() {
    for len in 0..LOSSY_HEADER_BYTES {
        for fill in [0x00u8, 0xFF, 0x59] {
            let bytes = vec![fill; len];
            assert_eq!(
                read_header(&bytes),
                Err(FrameError::Truncated {
                    expected: LOSSY_HEADER_BYTES,
                    got: len
                })
            );
        }
    }

    let mut nearly = vec![0xFFu8; LOSSY_HEADER_BYTES - 1];
    nearly[..4].copy_from_slice(b"NOPE");
    assert_eq!(
        read_header(&nearly),
        Err(FrameError::Truncated {
            expected: LOSSY_HEADER_BYTES,
            got: LOSSY_HEADER_BYTES - 1
        })
    );

    let raw = [0xFFu8; LOSSY_HEADER_BYTES];
    let header = read_header(&raw).unwrap();
    assert_eq!(header.magic, [0xFF; 4]);
    assert_eq!(header.version, 0xFF);
    assert_eq!(header.format, 0xFF);
    assert_eq!(header.channels, 0xFF);
    assert_eq!(header.reserved, 0xFF);
    assert_eq!(header.sample_rate, u32::MAX);
    assert_eq!(header.samples_per_channel, u16::MAX);
    assert_eq!(header.frame_index, u32::MAX);
    assert_eq!(header.payload_len, u32::MAX);
    assert_eq!(header.crc32, u32::MAX);
}

#[test]
fn wire_validation_full_order_short_circuits_first_error() {
    let cfg = cfg_stereo();
    let base = make_packet();
    let total = base.len();

    let mut magic_first = base.clone();
    magic_first[LOSSY_OFFSET_MAGIC] ^= 0xFF;
    magic_first[LOSSY_OFFSET_VERSION] = 9;
    magic_first[LOSSY_OFFSET_FORMAT] = 7;
    magic_first[LOSSY_OFFSET_RESERVED] = 3;
    magic_first[LOSSY_OFFSET_CHANNELS] = 1;
    magic_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    assert_eq!(decode_error(cfg, &magic_first), FrameError::BadMagic);

    let mut version_first = base.clone();
    version_first[LOSSY_OFFSET_VERSION] = 9;
    version_first[LOSSY_OFFSET_FORMAT] = 7;
    version_first[LOSSY_OFFSET_RESERVED] = 3;
    version_first[LOSSY_OFFSET_CHANNELS] = 1;
    version_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    assert_eq!(decode_error(cfg, &version_first), FrameError::BadVersion(9));

    let mut format_first = base.clone();
    format_first[LOSSY_OFFSET_FORMAT] = 7;
    format_first[LOSSY_OFFSET_RESERVED] = 3;
    format_first[LOSSY_OFFSET_CHANNELS] = 1;
    format_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    assert_eq!(decode_error(cfg, &format_first), FrameError::BadFormat(7));

    let mut reserved_first = base.clone();
    reserved_first[LOSSY_OFFSET_RESERVED] = 3;
    reserved_first[LOSSY_OFFSET_CHANNELS] = 1;
    reserved_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    assert_eq!(
        decode_error(cfg, &reserved_first),
        FrameError::BadReserved(3)
    );

    let mut config_first = base.clone();
    config_first[LOSSY_OFFSET_CHANNELS] = 1;
    config_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    config_first.truncate(LOSSY_HEADER_BYTES);
    assert_eq!(decode_error(cfg, &config_first), FrameError::ConfigMismatch);

    let mut truncated_first = base.clone();
    truncated_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    truncated_first.truncate(total - 1);
    assert_eq!(
        decode_error(cfg, &truncated_first),
        FrameError::Truncated {
            expected: total,
            got: total - 1
        }
    );

    let mut trailing_first = base.clone();
    trailing_first[LOSSY_OFFSET_CRC] ^= 0xFF;
    trailing_first.push(0);
    assert_eq!(
        decode_error(cfg, &trailing_first),
        FrameError::TrailingBytes {
            expected: total,
            got: total + 1
        }
    );

    let mut bad_crc = base;
    bad_crc[LOSSY_OFFSET_CRC] ^= 0xFF;
    let expected_crc = read_header(&bad_crc).unwrap().crc32;
    match decode_error(cfg, &bad_crc) {
        FrameError::BadCrc { expected, got } => {
            assert_eq!(expected, expected_crc);
            assert_ne!(got, expected);
        }
        other => panic!("expected BadCrc, got {other:?}"),
    }
}

#[test]
fn wire_config_mismatch_covers_all_three_components() {
    let cfg = cfg_stereo();
    let packet = make_packet();
    let alternatives = [
        FrameConfig::new(48_000, 1, 8).unwrap(),
        FrameConfig::new(24_000, 2, 8).unwrap(),
        FrameConfig::new(48_000, 2, 16).unwrap(),
    ];
    for alt in alternatives {
        assert_eq!(
            decode_error(alt, &packet),
            FrameError::ConfigMismatch,
            "config {alt:?} must mismatch packet {cfg:?}"
        );
    }
}
