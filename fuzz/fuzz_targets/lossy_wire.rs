#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_codec::lossy_wire;

fuzz_target!(|data: &[u8]| {
    if let Ok(header) = lossy_wire::read_header(data) {
        let _ = lossy_wire::validate_magic(&header);
        let _ = lossy_wire::validate_version(&header);
        let _ = lossy_wire::validate_format(&header, 240);
        let _ = lossy_wire::validate_reserved(&header);
        let _ = lossy_wire::check_packet_len(data.len(), header.payload_len);
        if data.len() > lossy_wire::LOSSY_PREFIX_BYTES {
            let payload = &data[lossy_wire::LOSSY_HEADER_BYTES.min(data.len())..];
            let _ = lossy_wire::verify_crc(
                &data[..lossy_wire::LOSSY_PREFIX_BYTES],
                payload,
                header.crc32,
            );
        }
    }
});
