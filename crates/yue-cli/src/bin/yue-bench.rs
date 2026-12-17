//! 零第三方依赖的稳定基准：输出 JSON 计时与语义校验和。
//!
//! 用法：`cargo run --release -p yue-cli --bin yue-bench`。
//! 指标覆盖图执行器热路径、FIR 重采样、FFT 卷积、混音、SHA-256、RLE 与语音池。

#![forbid(unsafe_code)]

use std::time::Instant;

use yue_bank::Sha256;
use yue_codec::{decode_rle, encode_rle};
use yue_core::ONE;
use yue_fft::convolve;
use yue_graph::{ExecNode, Executor, Rate, ResampleMode};
use yue_mix::{mix_into, Contribution};
use yue_resample::Resampler;
use yue_voice::{Pool, VoiceState};

fn median_ms(mut samples: Vec<f64>) -> f64 {
    samples.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    samples[samples.len() / 2]
}

fn measure<F: FnMut() -> u64>(runs: usize, mut f: F) -> (f64, u64) {
    let mut times = Vec::with_capacity(runs);
    let mut sink = 0u64;
    for _ in 0..runs {
        let start = Instant::now();
        sink ^= f();
        times.push(start.elapsed().as_secs_f64() * 1000.0);
    }
    (median_ms(times), sink)
}

fn graph_bench() -> u64 {
    let nodes = vec![
        ExecNode::source("s0", Rate::BASE),
        ExecNode::source("s1", Rate::BASE),
        ExecNode::gain("g0", Rate::BASE, 0, ONE / 2),
        ExecNode::mix("m", Rate::BASE, vec![1, 2]),
    ];
    let blocks = 64usize;
    let block = 256usize;
    let total = blocks * block;
    let s0: Vec<i32> = (0..total)
        .map(|i| ((i as i32 * 17) % 2001) - 1000)
        .collect();
    let s1: Vec<i32> = (0..total)
        .map(|i| ((i as i32 * 29) % 2001) - 1000)
        .collect();
    let refs: Vec<&[i32]> = vec![s0.as_slice(), s1.as_slice()];
    let mut sink = 0u64;
    let mut ex = Executor::prepare_with_resampling(&nodes, 3, block, ResampleMode::PolyphaseFir)
        .expect("graph prepare");
    let mut out = vec![0i32; ex.max_output_block()];
    for _ in 0..blocks {
        let n = ex
            .process_block(block, &refs, &mut out)
            .expect("graph block");
        sink = sink.wrapping_add(out[..n].iter().map(|&x| x as i64).sum::<i64>() as u64);
    }
    sink
}

fn fir_bench() -> u64 {
    let input: Vec<i32> = (0..48_000).map(|i| ((i * 31) % 1000) - 500).collect();
    let mut sink = 0u64;
    let mut r = Resampler::new(147, 160).expect("resampler");
    let cap = r.output_capacity(input.len()).expect("cap");
    let mut out = vec![0i32; cap];
    let n = r.process_into(&input, &mut out).expect("resample");
    sink ^= n as u64 ^ out[..n].iter().map(|&x| x as u64).sum::<u64>();
    sink
}

fn fft_bench() -> u64 {
    let a: Vec<f32> = (0..4096).map(|i| ((i % 97) as f32) * 0.001).collect();
    let b: Vec<f32> = (0..512).map(|i| ((i % 31) as f32) * 0.002).collect();
    let mut sink = 0u64;
    let out = convolve(&a, &b);
    sink ^= out.len() as u64 ^ out.iter().map(|x| x.to_bits() as u64).sum::<u64>();
    sink
}

fn mix_bench() -> u64 {
    let channels: Vec<Vec<i32>> = (0..8)
        .map(|c| (0..4096).map(|i| ((i + c * 7) % 2001) - 1000).collect())
        .collect();
    let contribs: Vec<Contribution<'_>> = channels
        .iter()
        .enumerate()
        .map(|(i, s)| Contribution {
            id: i as u32,
            gain: ONE / 2,
            samples: s,
        })
        .collect();
    let mut out = vec![0i32; 4096];
    let mut sink = 0u64;
    mix_into(&contribs, &mut out).expect("mix");
    sink ^= out.iter().map(|&x| x as u64).sum::<u64>();
    sink
}

fn sha_bench() -> u64 {
    let data = vec![0x5au8; 4 * 1024 * 1024];
    let mut sink = 0u64;
    let mut h = Sha256::new();
    h.update(&data);
    let d = h.finalize();
    for &b in &d {
        sink = sink.wrapping_mul(131).wrapping_add(u64::from(b));
    }
    sink
}

fn rle_bench() -> u64 {
    let input: Vec<i16> = (0..200_000)
        .map(|i| if (i / 5000) % 2 == 0 { 1234 } else { -1234 })
        .collect();
    let mut sink = 0u64;
    let bytes = encode_rle(&input);
    let decoded = decode_rle(&bytes).expect("rle");
    sink ^= decoded.len() as u64 ^ decoded.iter().map(|&x| x as u16 as u64).sum::<u64>();
    sink
}

fn voice_bench() -> u64 {
    let mut pool = Pool::new(64);
    for i in 0..4096u64 {
        pool.start((i % 128) as u8, i * 16);
    }
    let mut out = [0u32; 64];
    let mut sink = 0u64;
    let n = pool.active_ids_into(&mut out).expect("active ids");
    sink ^= n as u64 ^ out[..n].iter().map(|&x| u64::from(x)).sum::<u64>();
    let retained = pool.virtualized();
    sink ^= retained as u64;
    let _ = VoiceState::Virtual;
    sink
}

fn main() {
    let metrics: Vec<(&str, (f64, u64))> = vec![
        ("graph_block_256x64", measure(5, graph_bench)),
        ("fir_resample_48k", measure(5, fir_bench)),
        ("fft_convolve_4096x512", measure(10, fft_bench)),
        ("mix8_4096", measure(10, mix_bench)),
        ("sha256_4mib", measure(5, sha_bench)),
        ("rle_200k", measure(5, rle_bench)),
        ("voice_active_ids_4096", measure(10, voice_bench)),
    ];
    println!("{{");
    for (idx, (name, (ms, sink))) in metrics.iter().enumerate() {
        let comma = if idx + 1 == metrics.len() { "" } else { "," };
        println!("  \"{name}\": {{ \"ms\": {ms:.3}, \"sink\": \"{sink:016x}\" }}{comma}");
    }
    println!("}}");
}
