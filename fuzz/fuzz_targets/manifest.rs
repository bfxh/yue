#![no_main]
use libfuzzer_sys::fuzz_target;

fuzz_target!(|data: &[u8]| {
    if let Ok(text) = std::str::from_utf8(data) {
        let _ = yue_bank::Manifest::parse(text);
        let _ = yue_bank::parse_hex(text);
        let _ = yue_bank::ManifestSignature::parse(text);
    }
});
