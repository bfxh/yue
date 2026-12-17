#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    let _ = yue_codec::decode_rle(data);
    let _ = yue_codec::lossy_wire::read_header(data);
    let _ = yue_codec::lossy_wire::check_packet_len(data.len(), data.len() as u32);
});
