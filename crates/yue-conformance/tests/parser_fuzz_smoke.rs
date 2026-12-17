//! 无第三方依赖的确定性解析器模糊冒烟：固定种子生成畸形/随机输入，断言绝不 panic。

use yue_bank::{parse_hex, Manifest};
use yue_codec::lossy_wire;
use yue_phys::{decode_abi_impulse_v1, parse_events, parse_manifest};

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
