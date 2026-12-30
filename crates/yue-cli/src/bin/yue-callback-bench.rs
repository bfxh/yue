//! 回调节拍基准：把多速率图执行器当作 48 kHz 音频回调逐块调用，统计每块处理耗时分布
//! 与截止期错失数。
//!
//! 用法：`cargo run --release -p yue-cli --bin yue-callback-bench`。
//!
//! 这是**软件节拍**基准：连续调用 `Executor::process_block` 并记录每次调用耗时，与
//! `block / master_rate` 的块截止期比较；不接真实音频设备、不设实时调度优先级，也不包含
//! 声卡/驱动/操作系统唤醒延迟。输出 JSON，字段含义见 `docs/results/BENCH.md`。

#![forbid(unsafe_code)]

use std::time::Instant;

use yue_core::ONE;
use yue_graph::{BiquadCoeffs, ExecNode, Executor, Rate, ResampleMode};

/// 图基准采样率（48 kHz）。
const MASTER_RATE: u32 = 48_000;
/// 每次回调的基准样本数（64 帧 ≈ 1.333 ms @ 48 kHz）。
const BLOCK: usize = 64;
/// 独立执行器轮数（每轮重新 `prepare`，只计回调内耗时）。
const PASSES: usize = 5;
/// 每轮回调次数（7500 × 64 = 480,000 样本 = 10 秒）。
const CALLBACKS_PER_PASS: usize = 7_500;

/// 最近邻秩百分位（`sorted` 非空，`pct ∈ [0, 100]`）。
fn percentile(sorted: &[f64], pct: f64) -> f64 {
    assert!(!sorted.is_empty(), "percentile of empty sample");
    let rank = ((pct / 100.0) * sorted.len() as f64).ceil() as usize;
    let idx = rank.saturating_sub(1).min(sorted.len() - 1);
    sorted[idx]
}

/// 代表性多速率图：两路源（48 kHz 与 44.1 kHz 边）经过 OnePole、Gain、Biquad、FIR 后汇入 Mix。
fn build_nodes() -> Vec<ExecNode> {
    let rate_44k1 = Rate::new(147, 160).expect("44100/48000");
    vec![
        ExecNode::source("s0", Rate::BASE),
        ExecNode::source("s1", rate_44k1),
        ExecNode::onepole("p", Rate::BASE, 0, ONE / 4),
        ExecNode::gain("g", Rate::BASE, 0, ONE / 2),
        ExecNode::biquad(
            "b",
            Rate::BASE,
            2,
            BiquadCoeffs::new(
                i64::from(ONE / 4),
                i64::from(ONE / 2),
                i64::from(ONE / 4),
                0,
                0,
            ),
        ),
        ExecNode::fir("f", Rate::BASE, 3, vec![ONE / 2, ONE / 4, ONE / 4]),
        ExecNode::mix("m", Rate::BASE, vec![1, 4, 5]),
    ]
}

/// 确定性源信号（值域 `[-1000, 1000] ⊂ [-ONE, ONE]`）。
fn source_signal(len: usize, step: usize) -> Vec<i32> {
    (0..len)
        .map(|i| ((i * step) % 2001) as i32 - 1000)
        .collect()
}

fn main() {
    let zoh = std::env::args().any(|arg| arg == "--zoh");
    let mode = if zoh {
        ResampleMode::ZeroOrderHold
    } else {
        ResampleMode::PolyphaseFir
    };
    let mode_name = if zoh {
        "zero_order_hold"
    } else {
        "polyphase_fir"
    };
    let nodes = build_nodes();
    let master = 6usize;
    let total_base = PASSES * CALLBACKS_PER_PASS * BLOCK;
    let s0 = source_signal(total_base, 17);
    let s1 = source_signal(total_base, 29);
    let refs: Vec<&[i32]> = vec![s0.as_slice(), s1.as_slice()];

    let mut durations_us: Vec<f64> = Vec::with_capacity(PASSES * CALLBACKS_PER_PASS);
    let mut sink = 0u64;
    for _ in 0..PASSES {
        let mut ex =
            Executor::prepare_with_resampling(&nodes, master, BLOCK, mode).expect("graph prepare");
        let mut out = vec![0i32; ex.max_output_block()];
        for _ in 0..CALLBACKS_PER_PASS {
            let start = Instant::now();
            let n = ex
                .process_block(BLOCK, &refs, &mut out)
                .expect("graph block");
            durations_us.push(start.elapsed().as_secs_f64() * 1e6);
            sink = sink.wrapping_add(out[..n].iter().map(|&x| x as i64).sum::<i64>() as u64);
        }
    }

    durations_us.sort_by(|a, b| a.partial_cmp(b).unwrap_or(std::cmp::Ordering::Equal));
    let deadline_us = (BLOCK as f64) / f64::from(MASTER_RATE) * 1e6;
    let compute_ms: f64 = durations_us.iter().sum::<f64>() / 1000.0;
    let misses = durations_us.iter().filter(|&&us| us > deadline_us).count();

    println!("{{");
    println!("  \"mode\": \"{mode_name}\",");
    println!("  \"master_rate\": {MASTER_RATE},");
    println!("  \"block\": {BLOCK},");
    println!("  \"callbacks\": {},", durations_us.len());
    println!("  \"deadline_us\": {deadline_us:.3},");
    println!("  \"compute_ms\": {compute_ms:.3},");
    println!("  \"p50_us\": {:.3},", percentile(&durations_us, 50.0));
    println!("  \"p90_us\": {:.3},", percentile(&durations_us, 90.0));
    println!("  \"p99_us\": {:.3},", percentile(&durations_us, 99.0));
    println!("  \"max_us\": {:.3},", durations_us[durations_us.len() - 1]);
    println!("  \"deadline_misses\": {misses},");
    println!("  \"sink\": \"{sink:016x}\"");
    println!("}}");
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn percentile_uses_nearest_rank() {
        let v = [1.0, 2.0, 3.0, 4.0, 5.0];
        assert_eq!(percentile(&v, 0.0), 1.0);
        assert_eq!(percentile(&v, 50.0), 3.0);
        assert_eq!(percentile(&v, 90.0), 5.0);
        assert_eq!(percentile(&v, 100.0), 5.0);
        let one = [7.0];
        assert_eq!(percentile(&one, 50.0), 7.0);
    }

    #[test]
    fn callback_benchmark_graph_is_valid_and_deterministic() {
        let nodes = build_nodes();
        let s0 = source_signal(BLOCK * 4, 17);
        let s1 = source_signal(BLOCK * 4, 29);
        let refs: Vec<&[i32]> = vec![s0.as_slice(), s1.as_slice()];
        let mut runs: Vec<Vec<i32>> = Vec::new();
        for _ in 0..2 {
            let mut ex =
                Executor::prepare_with_resampling(&nodes, 6, BLOCK, ResampleMode::PolyphaseFir)
                    .expect("prepare");
            let mut out = vec![0i32; ex.max_output_block()];
            let mut got = Vec::new();
            for _ in 0..4 {
                let n = ex.process_block(BLOCK, &refs, &mut out).expect("block");
                got.extend_from_slice(&out[..n]);
            }
            runs.push(got);
        }
        assert!(!runs[0].is_empty());
        assert_eq!(runs[0], runs[1]);
        // 48 kHz / 64 帧的块截止期约 1333.333 µs。
        let deadline = (BLOCK as f64) / f64::from(MASTER_RATE) * 1e6;
        assert!((deadline - 1333.333).abs() < 0.01);
    }
}
