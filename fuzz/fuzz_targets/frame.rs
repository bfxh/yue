#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_codec::{
    FrameConfig, FrameDecoder, ImaAdpcmBackend, LossyDecoder, PcmFrameDecoder,
};

fuzz_target!(|data: &[u8]| {
    let cfg = match FrameConfig::new(48_000, 1, 8) {
        Ok(c) => c,
        Err(_) => return,
    };
    let mut pcm = match PcmFrameDecoder::new(cfg) {
        Ok(d) => d,
        Err(_) => return,
    };
    let mut pcm_out = Vec::new();
    let _ = pcm.decode_into(data, &mut pcm_out);

    let backend = match ImaAdpcmBackend::new(cfg) {
        Ok(b) => b,
        Err(_) => return,
    };
    let mut lossy = match LossyDecoder::new(cfg, backend) {
        Ok(d) => d,
        Err(_) => return,
    };
    let mut lossy_out = Vec::new();
    let _ = lossy.decode_into(data, &mut lossy_out);
    let mut concealed = Vec::new();
    let _ = lossy.conceal_into(&mut concealed);
});