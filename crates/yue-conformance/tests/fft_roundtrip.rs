//! FFT / 卷积一致性。

use yue_fft::{convolve, convolve_direct, fft, ifft, Complex};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

#[test]
fn fft_ifft_roundtrip_over_all_small_powers_of_two() {
    let mut seed = 9u64;
    for exp in 1..=10 {
        let n = 1usize << exp;
        let x: Vec<Complex> = (0..n)
            .map(|_| Complex::new(lcg(&mut seed) as f64 / 1e9 - 2.0, 0.0))
            .collect();
        let y = ifft(&fft(&x).unwrap()).unwrap();
        for (a, b) in x.iter().zip(&y) {
            assert!((a.re - b.re).abs() < 1e-9, "n={n}");
            assert!((a.im - b.im).abs() < 1e-9, "n={n}");
        }
    }
}

#[test]
fn convolution_matches_direct_for_random_lengths() {
    let mut seed = 77u64;
    for _ in 0..200 {
        let la = 1 + (lcg(&mut seed) % 16) as usize;
        let lb = 1 + (lcg(&mut seed) % 16) as usize;
        let a: Vec<f32> = (0..la)
            .map(|_| lcg(&mut seed) as f32 / 1e8 - 20.0)
            .collect();
        let b: Vec<f32> = (0..lb)
            .map(|_| lcg(&mut seed) as f32 / 1e8 - 20.0)
            .collect();
        let fast = convolve(&a, &b);
        let direct = convolve_direct(&a, &b);
        assert_eq!(fast.len(), direct.len());
        for (x, y) in fast.iter().zip(&direct) {
            assert!((x - y).abs() < 1e-3, "{x} vs {y}");
        }
    }
}
