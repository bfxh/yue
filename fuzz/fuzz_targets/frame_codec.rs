#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_codec::{
    FrameConfig, FrameDecoder, FrameEncoder, FrameError, ImaAdpcmBackend, LossyDecoder,
    LossyEncoder, LOSSY_HEADER_BYTES,
};

fn decode_checked(
    dec: &mut LossyDecoder<ImaAdpcmBackend>,
    packet: &[u8],
    out: &mut Vec<i16>,
    sample_count: usize,
    payload_bytes: u32,
) -> bool {
    let before_index = dec.expected_index();
    let before_len = out.len();
    match dec.decode_into(packet, out) {
        Ok(info) => {
            assert_eq!(info.frame_index, before_index);
            assert_eq!(dec.expected_index(), before_index.wrapping_add(1));
            assert_eq!(out.len(), before_len + sample_count);
            assert_eq!(info.payload_bytes, payload_bytes);
            assert!(!info.concealed);
            true
        }
        Err(_) => {
            assert_eq!(dec.expected_index(), before_index);
            assert_eq!(out.len(), before_len);
            false
        }
    }
}

fuzz_target!(|data: &[u8]| {
    if data.len() < 6 {
        return;
    }
    let raw_rate = u32::from(data[0]) | (u32::from(data[1]) << 8) | (u32::from(data[2]) << 16);
    let sample_rate = 1 + raw_rate % 192_000;
    let channels = 1 + data[3] % 2;
    let samples_per_channel = 1 + u16::from(data[4] % 32);
    let cfg = FrameConfig::new(sample_rate, channels, samples_per_channel).expect("valid config");
    let sample_count = cfg.sample_count();
    let payload_bytes =
        u32::try_from(ImaAdpcmBackend::payload_bytes(&cfg)).expect("payload length fits u32");
    let start_index = match data[5] % 4 {
        0 => 0,
        1 => u32::MAX - 1,
        2 => u32::MAX,
        _ => u32::from_le_bytes([data[0], data[1], data[2], data[3]]),
    };
    let backend = ImaAdpcmBackend::new(cfg).expect("adpcm backend");
    let mut encoder =
        LossyEncoder::with_start_index(cfg, backend.clone(), start_index).expect("encoder");
    let mut decoder = LossyDecoder::with_start_index(cfg, backend, start_index).expect("decoder");
    let mut packets: Vec<Vec<u8>> = Vec::new();
    let mut decoded: Vec<i16> = Vec::new();

    for chunk in data[6..].chunks(4).take(48) {
        let op = chunk[0] % 8;
        let arg1 = chunk.get(1).copied().unwrap_or(0);
        let arg2 = chunk.get(2).copied().unwrap_or(0);
        match op {
            0 => {
                let pcm: Vec<i16> = (0..sample_count)
                    .map(|k| {
                        let b = chunk[k % chunk.len()];
                        (i16::from(b) - 128) * 200
                    })
                    .collect();
                let before_index = encoder.next_index();
                let mut packet = vec![0x5Au8; 3];
                let info = encoder
                    .encode_into(&pcm, &mut packet)
                    .expect("valid IMA frame encodes");
                assert_eq!(info.frame_index, before_index);
                assert_eq!(info.payload_bytes, payload_bytes);
                assert!(!info.concealed);
                assert_eq!(encoder.next_index(), before_index.wrapping_add(1));
                assert_eq!(&packet[..3], &[0x5A; 3]);
                assert_eq!(
                    packet.len(),
                    3 + LOSSY_HEADER_BYTES + usize::try_from(payload_bytes).unwrap()
                );
                packets.push(packet[3..].to_vec());
                if packets.len() > 8 {
                    packets.remove(0);
                }
            }
            1 => {
                if let Some(packet) = packets.last() {
                    let _ = decode_checked(
                        &mut decoder,
                        packet,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                }
            }
            2 => {
                if let Some(last) = packets.last().cloned() {
                    let mut bad = last;
                    match arg1 % 3 {
                        0 => {
                            let keep = usize::from(arg2) % bad.len();
                            bad.truncate(keep);
                        }
                        1 => {
                            let idx = usize::from(arg2) % bad.len();
                            bad[idx] ^= 1;
                        }
                        _ => bad.push(0xAA),
                    }
                    let accepted = decode_checked(
                        &mut decoder,
                        &bad,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                    assert!(!accepted, "corrupted packet must not decode");
                }
            }
            3 => {
                let before_index = decoder.expected_index();
                let before_len = decoded.len();
                let info = decoder.conceal_into(&mut decoded).expect("conceal");
                assert!(info.concealed);
                assert_eq!(info.frame_index, before_index);
                assert_eq!(info.payload_bytes, 0);
                assert_eq!(decoder.expected_index(), before_index.wrapping_add(1));
                assert_eq!(decoded.len(), before_len + sample_count);
                assert!(decoded[before_len..].iter().all(|&x| x == 0));
            }
            4 => {
                encoder.reset();
                decoder.reset();
                assert_eq!(encoder.next_index(), 0);
                assert_eq!(decoder.expected_index(), 0);
            }
            5 => {
                let wrong_len = if arg1 & 1 == 0 {
                    sample_count - 1
                } else {
                    sample_count + 1
                };
                let wrong = vec![0i16; wrong_len];
                let before_index = encoder.next_index();
                let mut out = vec![0xA5u8; 3];
                let res = encoder.encode_into(&wrong, &mut out);
                assert!(matches!(res, Err(FrameError::WrongFrameSize { .. })));
                assert_eq!(encoder.next_index(), before_index);
                assert_eq!(out, vec![0xA5u8; 3]);
            }
            6 => {
                if !packets.is_empty() {
                    let packet = &packets[usize::from(arg1) % packets.len()];
                    let _ = decode_checked(
                        &mut decoder,
                        packet,
                        &mut decoded,
                        sample_count,
                        payload_bytes,
                    );
                }
            }
            _ => {
                let packet = &chunk[1..];
                let _ = decode_checked(
                    &mut decoder,
                    packet,
                    &mut decoded,
                    sample_count,
                    payload_bytes,
                );
            }
        }
    }
});
