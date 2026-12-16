//! 帧编码一致性：Opus 类配置下 PCM16 参考帧的随机往返、丢包补偿与坏包隔离。

use yue_codec::{
    FrameConfig, FrameDecoder, FrameEncoder, FrameError, PcmFrameDecoder, PcmFrameEncoder,
    OPUS_CLASS_FRAME_US, OPUS_CLASS_SAMPLE_RATES,
};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

#[test]
fn pcm_frames_roundtrip_for_all_opus_class_configs() {
    let mut seed = 0x51ED_270B;
    for &rate in &OPUS_CLASS_SAMPLE_RATES {
        for channels in 1u8..=2 {
            for &duration_us in &OPUS_CLASS_FRAME_US {
                let config = FrameConfig::opus_class(rate, channels, duration_us).unwrap();
                let mut encoder = PcmFrameEncoder::new(config).unwrap();
                let mut decoder = PcmFrameDecoder::new(config).unwrap();
                let mut packet = Vec::new();
                for frame in 0..3u32 {
                    packet.clear();
                    let pcm: Vec<i16> = (0..config.sample_count())
                        .map(|_| lcg(&mut seed) as i16)
                        .collect();
                    let info = encoder.encode_into(&pcm, &mut packet).unwrap();
                    assert_eq!(info.frame_index, frame);
                    assert_eq!(info.payload_bytes, config.payload_bytes());
                    let mut decoded = Vec::new();
                    let back = decoder.decode_into(&packet, &mut decoded).unwrap();
                    assert_eq!(back.frame_index, frame);
                    assert!(!back.concealed);
                    assert_eq!(decoded, pcm, "rate={rate} ch={channels} us={duration_us}");
                }
                assert_eq!(decoder.expected_index(), 3);
            }
        }
    }
}

#[test]
fn lost_and_corrupt_packets_are_concealed_or_rejected_without_leaking() {
    let config = FrameConfig::opus_class(48_000, 2, 20_000).unwrap();
    let mut encoder = PcmFrameEncoder::new(config).unwrap();
    let mut decoder = PcmFrameDecoder::new(config).unwrap();
    let mut seed = 0x0BAD_5EED;
    let mut frames = Vec::new();
    let mut packets = Vec::new();
    for i in 0..10i16 {
        let pcm: Vec<i16> = (0..config.sample_count())
            .map(|_| lcg(&mut seed) as i16)
            .collect();
        let mut packet = Vec::new();
        encoder.encode_into(&pcm, &mut packet).unwrap();
        packets.push(packet);
        frames.push((i, pcm));
    }

    let lost = [2usize, 5, 6];
    let mut out = Vec::new();
    for (index, packet) in packets.iter().enumerate() {
        let frame_no = frames[index].0;
        if lost.contains(&index) {
            let info = decoder.conceal_into(&mut out).unwrap();
            assert_eq!(info.frame_index, u32::from(frame_no as u16));
            assert!(info.concealed);
            assert_eq!(info.payload_bytes, 0);
            let start = out.len() - config.sample_count();
            assert!(out[start..].iter().all(|&x| x == 0));
            continue;
        }

        let mut bad = packet.clone();
        let flip = (lcg(&mut seed) as usize) % bad.len();
        bad[flip] ^= 0x80;
        let before_len = out.len();
        let before_last = out.last().copied();
        let err = decoder.decode_into(&bad, &mut out).unwrap_err();
        assert!(matches!(err, FrameError::BadCrc { .. }), "{err:?}");
        assert_eq!(out.len(), before_len);
        assert_eq!(out.last().copied(), before_last);

        let info = decoder.decode_into(packet, &mut out).unwrap();
        assert_eq!(info.frame_index, u32::from(frame_no as u16));
        assert_eq!(&out[before_len..], frames[index].1.as_slice());
    }
    assert_eq!(decoder.expected_index(), 10);
}
