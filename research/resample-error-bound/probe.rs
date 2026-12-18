// Appended by verify.py to a temporary copy of lib.rs; no crate API changes.
// Check the physical ring as well as the emitted sample count. Only used
// for small offline traces whose counters fit in usize.
fn checkpoint(f: &Resampler, xs: &[i32], pushed: usize) {
    assert_eq!(f.in_count, pushed as u64);
    assert_eq!(f.ring_pos, pushed % f.taps);
    let due = (pushed.saturating_sub(f.half) * f.up as usize).div_ceil(f.down as usize);
    assert_eq!(f.next_out, due as u64);
    assert_eq!(f.next_center().unwrap(), None);
    for i in pushed.saturating_sub(f.taps)..pushed {
        let value = xs.get(i).copied().unwrap_or(0);
        assert_eq!(f.ring[i % f.taps], value);
        assert_eq!(f.sample_at(i as u64), value);
    }
    assert_eq!(f.sample_at(pushed as u64), 0);
    if pushed > f.taps {
        assert_eq!(f.sample_at((pushed - f.taps - 1) as u64), 0);
    }
}

fn main() {
    let args: Vec<u32> = std::env::args()
        .skip(1)
        .map(|x| x.parse().unwrap())
        .collect();
    let mut f = if args[2] == 0 {
        Resampler::new(args[0], args[1])
    } else {
        Resampler::with_half_len(args[0], args[1], args[2] as usize)
    }
    .unwrap();
    let (u, d, k) = (f.up, f.down, f.half);
    println!("{u} {d} {k}");
    let cut = if u >= d {
        0.5
    } else {
        0.5 * f64::from(u) / f64::from(d)
    };
    let beta = 2.0 * cut;
    for phase in 0..u {
        let a = f64::from(phase) / f64::from(u);
        for j in 0..f.taps {
            let x = j as f64 - k as f64 - a;
            let p = beta * sinc(beta * x);
            let w = blackman(x / (k as f64 + 1.0));
            let q = f.coeffs[phase as usize * f.taps + j];
            let raw = p * w;
            println!("{p:.17e} {w:.17e} {raw:.17e} {q}");
        }
    }
    // Input comes from the independent reference, including adversarial cases.
    let text = std::io::read_to_string(std::io::stdin()).unwrap();
    let xs: Vec<i32> = text
        .split_whitespace()
        .map(|s| s.parse().unwrap())
        .collect();
    let mut out = vec![0; (xs.len() * u as usize).div_ceil(d as usize)];
    let mut n = 0;
    let trace = args.get(3).copied();
    let mut pushed = 0;
    for chunk in xs.chunks(trace.unwrap_or(17) as usize) {
        if trace.is_some() {
            checkpoint(&f, &xs, pushed);
            assert_eq!(f.process_into(&[], &mut []).unwrap(), 0);
        }
        let cap = f.output_capacity(chunk.len()).unwrap();
        let written = f.process_into(chunk, &mut out[n..n + cap]).unwrap();
        assert_eq!(written, cap);
        pushed += chunk.len();
        n += written;
    }
    if trace.is_some() {
        checkpoint(&f, &xs, xs.len());
    }
    let body = n;
    n += f.flush_into(&mut out[n..]).unwrap();
    assert_eq!(n, out.len());
    if trace.is_some() {
        checkpoint(&f, &xs, xs.len() + k);
        assert_eq!(f.flush_into(&mut []).unwrap(), 0);
        assert!(f.flushed);
    }
    println!("{body}");
    for y in out {
        println!("{y}");
    }
}
