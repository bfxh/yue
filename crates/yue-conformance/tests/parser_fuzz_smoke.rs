//! 无第三方依赖的确定性解析器模糊冒烟：固定种子生成畸形/随机输入，断言绝不 panic。

use yue_bank::{parse_hex, Manifest};
use yue_codec::lossy_wire;
use yue_codec::{FrameConfig, FrameDecoder, ImaAdpcmBackend, LossyDecoder, PcmFrameDecoder};
use yue_phys::{decode_abi_impulse_v1, parse_events, parse_manifest};

fn exercise_frame_decoders(data: &[u8]) {
    let cfg = FrameConfig::new(48_000, 1, 8).expect("valid test config");
    let mut pcm = PcmFrameDecoder::new(cfg).expect("pcm decoder");
    let mut pcm_out = Vec::new();
    let _ = pcm.decode_into(data, &mut pcm_out);

    let backend = ImaAdpcmBackend::new(cfg).expect("adpcm backend");
    let mut lossy = LossyDecoder::new(cfg, backend).expect("lossy decoder");
    let mut lossy_out = Vec::new();
    let _ = lossy.decode_into(data, &mut lossy_out);
    let mut concealed = Vec::new();
    let _ = lossy.conceal_into(&mut concealed);
}

struct Rng(u64);
impl Rng {
    fn next(&mut self) -> u64 {
        let mut x = self.0;
        x ^= x << 13;
        x ^= x >> 7;
        x ^= x << 17;
        self.0 = x;
        x
    }
    fn bytes(&mut self, max: usize) -> Vec<u8> {
        let n = (self.next() as usize) % (max + 1);
        (0..n).map(|_| (self.next() & 0xff) as u8).collect()
    }
}

#[test]
fn parsers_survive_deterministic_adversarial_smoke() {
    let mut rng = Rng(0x9e37_79b9_7f4a_7c15);
    let ascii = b"{}[]\":,.0123456789abcdefABCDEF\\u\n\r\t -+eE manifest events v frame position normal energy material checksum source sample_rate channels frame_count delay_samples";
    for i in 0..3_000 {
        let mut data = rng.bytes(192);
        if i % 3 == 0 {
            let n = (rng.next() as usize) % 160;
            data.clear();
            for _ in 0..n {
                data.push(ascii[(rng.next() as usize) % ascii.len()]);
            }
        }
        let _ = yue_codec::decode_rle(&data);
        let _ = yue_codec::decode_wav(&data);
        exercise_frame_decoders(&data);
        let _ = decode_abi_impulse_v1(&data, 4096);
        if let Ok(text) = std::str::from_utf8(&data) {
            let _ = Manifest::parse(text);
            let _ = parse_manifest(text);
            let _ = parse_events(text, 4096);
            let _ = parse_hex(text);
        }
        if let Ok(header) = lossy_wire::read_header(&data) {
            let _ = lossy_wire::validate_magic(&header);
            let _ = lossy_wire::validate_version(&header);
            let _ = lossy_wire::validate_format(&header, 240);
            let _ = lossy_wire::validate_reserved(&header);
            let _ = lossy_wire::check_packet_len(data.len(), header.payload_len);
            if data.len() > lossy_wire::LOSSY_PREFIX_BYTES {
                let start = lossy_wire::LOSSY_HEADER_BYTES.min(data.len());
                let _ = lossy_wire::verify_crc(
                    &data[..lossy_wire::LOSSY_PREFIX_BYTES],
                    &data[start..],
                    header.crc32,
                );
            }
        }
    }
}

#[test]
fn committed_fuzz_seed_corpus_is_exercised() {
    use std::fs;
    use std::path::PathBuf;

    let root = PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fuzz/corpus");
    let mut total = 0usize;
    let mut rle_seen = 0usize;
    let mut dir = fs::read_dir(&root).expect("fuzz corpus directory");
    let mut target_dirs: Vec<PathBuf> = dir
        .by_ref()
        .filter_map(|e| e.ok().map(|e| e.path()))
        .collect();
    target_dirs.sort();
    for target_dir in target_dirs {
        let name = target_dir
            .file_name()
            .unwrap()
            .to_string_lossy()
            .into_owned();
        let mut files = fs::read_dir(&target_dir).expect("corpus target directory");
        let mut entries: Vec<PathBuf> = files
            .by_ref()
            .filter_map(|e| e.ok().map(|e| e.path()))
            .collect();
        entries.sort();
        assert!(!entries.is_empty(), "corpus dir {name} must not be empty");
        for path in entries {
            let data = fs::read(&path).expect("seed readable");
            total += 1;
            match name.as_str() {
                "rle" => {
                    rle_seen += 1;
                    let _ = yue_codec::decode_rle(&data);
                    let _ = lossy_wire::read_header(&data);
                }
                "manifest" => {
                    if let Ok(text) = std::str::from_utf8(&data) {
                        let _ = Manifest::parse(text);
                        let _ = parse_hex(text);
                    }
                }
                "phys" => {
                    if let Ok(text) = std::str::from_utf8(&data) {
                        let _ = parse_manifest(text);
                        let _ = parse_events(text, 1024);
                    }
                    let _ = decode_abi_impulse_v1(&data, 1024);
                }
                "lossy_wire" => {
                    if let Ok(header) = lossy_wire::read_header(&data) {
                        let _ = lossy_wire::validate_magic(&header);
                        let _ = lossy_wire::validate_version(&header);
                        let _ = lossy_wire::validate_format(&header, 240);
                        let _ = lossy_wire::validate_reserved(&header);
                        let _ = lossy_wire::check_packet_len(data.len(), header.payload_len);
                        if data.len() > lossy_wire::LOSSY_PREFIX_BYTES {
                            let start = lossy_wire::LOSSY_HEADER_BYTES.min(data.len());
                            let _ = lossy_wire::verify_crc(
                                &data[..lossy_wire::LOSSY_PREFIX_BYTES],
                                &data[start..],
                                header.crc32,
                            );
                        }
                    }
                }
                "wav" => {
                    let _ = yue_codec::decode_wav(&data);
                }
                "frame" => {
                    exercise_frame_decoders(&data);
                }
                other => panic!("unknown corpus target dir: {other}"),
            }
        }
    }
    assert!(total >= 30, "expected committed seed files, got {total}");
    assert!(rle_seen >= 5, "expected RLE seeds, got {rle_seen}");
}

#[test]
fn committed_valid_frame_seeds_reach_backend_decode() {
    let root = std::path::PathBuf::from(env!("CARGO_MANIFEST_DIR")).join("../../fuzz/corpus/frame");
    let cfg = FrameConfig::new(48_000, 1, 8).expect("valid test config");
    let yfr1 = std::fs::read(root.join("yfr1_valid")).expect("yfr1 seed");
    let mut pcm = PcmFrameDecoder::new(cfg).expect("pcm decoder");
    let mut out = Vec::new();
    let info = pcm.decode_into(&yfr1, &mut out).expect("valid YFR1 seed");
    assert_eq!(info.payload_bytes, 16);
    assert_eq!(out.len(), 8);

    let yla1 = std::fs::read(root.join("yla1_valid")).expect("yla1 seed");
    let backend = ImaAdpcmBackend::new(cfg).expect("adpcm backend");
    let mut lossy = LossyDecoder::new(cfg, backend).expect("lossy decoder");
    let mut out = Vec::new();
    let info = lossy.decode_into(&yla1, &mut out).expect("valid YLA1 seed");
    assert_eq!(info.payload_bytes, 4);
    assert_eq!(out.len(), 8);
}
