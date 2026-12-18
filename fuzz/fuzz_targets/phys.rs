#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(text) = std::str::from_utf8(data) {
        let _ = yue_phys::parse_manifest(text);
        let _ = yue_phys::parse_events(text, 0);
        let _ = yue_phys::parse_events(text, 1024);
        let _ = yue_phys::parse_bundle(text, text);
    }
    let _ = yue_phys::decode_abi_impulse_v1(data, 0);
    let _ = yue_phys::decode_abi_impulse_v1(data, 1024);
});
