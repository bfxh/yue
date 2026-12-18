#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_resample::Resampler;

fuzz_target!(|data: &[u8]| {
    if data.len() < 8 {
        return;
    }
    let up_any = u32::from_le_bytes([data[0], data[1], data[2], data[3]]);
    let down_any = u32::from_le_bytes([data[4], data[5], data[6], data[7]]);
    let _ = Resampler::plan_default(up_any, down_any);
    let _ = Resampler::default_work_samples(up_any, down_any);

    let up = u32::from(data[0] % 16) + 1;
    let down = u32::from(data[1] % 16) + 1;
    let half = 1 + usize::from(data.get(2).copied().unwrap_or(0) % 4);
    let mut resampler = match Resampler::with_half_len(up, down, half) {
        Ok(r) => r,
        Err(_) => return,
    };
    assert_eq!(resampler.up(), up / gcd(up, down));
    assert_eq!(resampler.down(), down / gcd(up, down));
    let input: Vec<i32> = data
        .iter()
        .take(32)
        .map(|&b| i32::from(b as i8) * 4096)
        .collect();
    let capacity = resampler
        .output_capacity(input.len())
        .unwrap_or(0)
        .min(4096);
    let mut out = vec![0i32; capacity];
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
