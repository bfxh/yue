#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_resample::{
    design_certificate, DesignSpec, ResampleQuality, Resampler, StopbandSpec, MAX_HALF_LEN,
    MAX_PHASES,
};

fuzz_target!(|data: &[u8]| {
    if data.len() < 8 {
        return;
    }
    let up_any = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
    let down_any = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    let _ = Resampler::plan_default(up_any, down_any);
    let _ = Resampler::default_work_samples(up_any, down_any);
    let qualities = [
        ResampleQuality::Draft,
        ResampleQuality::Standard,
        ResampleQuality::High,
        ResampleQuality::Ultra,
    ];
    for quality in qualities {
        let _ = Resampler::plan_quality(up_any, down_any, quality);
        let _ = Resampler::quality_work_samples(up_any, down_any, quality);
    }
    let _ = design_certificate(up_any, down_any, usize::from(data[2]));

    let flag = data.get(3).copied().unwrap_or(0);
    let (up, down) = match flag {
        0xFF => (MAX_PHASES, 1),
        0xFE => (160, 147),
        0xFD => (1, 1_000_000),
        0xFC => (2047, 1_000_000),
        _ => (1 + u32::from(data[0]) % 64, 1 + u32::from(data[1]) % 64),
    };
    let half = match flag {
        0xFB => MAX_HALF_LEN,
        0xFA => 1,
        _ => 1 + usize::from(data.get(2).copied().unwrap_or(0) % 8),
    };
    let mut resampler = match Resampler::with_half_len(up, down, half) {
        Ok(r) => r,
        Err(_) => return,
    };
    assert_eq!(resampler.up(), up / gcd(up, down));
    assert_eq!(resampler.down(), down / gcd(up, down));
    if let Some(cert) = resampler.certificate() {
        assert_eq!(
            (cert.up, cert.down, cert.half_len),
            (resampler.up(), resampler.down(), resampler.half_len())
        );
    }
    if up < 512 {
        let quality = qualities[usize::from(data.get(9).copied().unwrap_or(0)) % qualities.len()];
        let _ = Resampler::with_quality(up, down, quality);
    }
    if up <= 8 && down <= 8 {
        let _ = resampler.audit(0.1, None, 4);
        let stopband = if up < down {
            Some(StopbandSpec {
                cycles_per_sample: 0.4,
                max_gain: 0.5,
            })
        } else {
            None
        };
        let spec = DesignSpec {
            up,
            down,
            passband_cycles_per_sample: 0.1,
            max_passband_ripple: 0.5,
            max_passband_complex_error: Some(0.5),
            stopband,
            grid_points: 4,
        };
        let _ = spec.design();
    }
    let input_len = if up >= 512 { 4 } else { data.len().min(32) };
    let input: Vec<i32> = data
        .iter()
        .take(input_len)
        .map(|&b| i32::from(b as i8) * 4096)
        .collect();
    let capacity = resampler
        .output_capacity(input.len())
        .unwrap_or(0)
        .min(32768);
    let mut out = vec![0i32; capacity.max(32768)];
    let _ = resampler.process_into(&input, &mut out);
    let _ = resampler.flush_into(&mut out);
    let _ = resampler.output_capacity(usize::MAX);
    resampler.reset();
    let _ = Resampler::with_half_len(up_any, down_any, usize::from(data[2]));
});

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}
