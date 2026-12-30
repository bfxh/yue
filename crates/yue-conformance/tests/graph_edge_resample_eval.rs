//! FIR 默认边模式评估实验：量化 ZOH 与 PolyphaseFir 在异速率边上的镜像/混叠抑制与 PDC 延迟。
//!
//! 这些测试用确定性单频信号与整数频点 DFT（Goertzel 形式）锁定评估结论；数据与建议见
//! `docs/results/RESAMPLE-EDGE-EVAL.md` 与 ADR-0003。

use std::f64::consts::PI;

use yue_core::ONE;
use yue_graph::{ExecNode, Executor, Rate, ResampleMode};

/// 单频点 DFT 幅度（`cycles` 为 `xs` 长度内的整数周期数）。
fn tone_mag(xs: &[i32], cycles: usize) -> f64 {
    let n = xs.len() as f64;
    let (mut re, mut im) = (0.0f64, 0.0f64);
    for (i, &x) in xs.iter().enumerate() {
        let ph = 2.0 * PI * (cycles as f64) * (i as f64) / n;
        re += f64::from(x) * ph.cos();
        im += f64::from(x) * ph.sin();
    }
    (re * re + im * im).sqrt() / n
}

/// 生成长度 `len`、整周期数 `cycles`、幅度 `amp`（相对 `ONE`）的 Q31 正弦。
fn sine(len: usize, cycles: usize, amp: f64) -> Vec<i32> {
    (0..len)
        .map(|i| {
            let ph = 2.0 * PI * (cycles as f64) * (i as f64) / (len as f64);
            let v = amp * ph.sin() * f64::from(ONE);
            v.round().clamp(-f64::from(ONE), f64::from(ONE)) as i32
        })
        .collect()
}

fn run_edge(
    nodes: &[ExecNode],
    master: usize,
    src: &[i32],
    base_len: usize,
    mode: ResampleMode,
) -> Vec<i32> {
    let mut ex = Executor::prepare_with_resampling(nodes, master, base_len, mode).expect("prepare");
    let mut out = vec![0i32; ex.max_output_block()];
    let n = ex.process_block(base_len, &[src], &mut out).expect("block");
    out.truncate(n);
    out
}

#[test]
fn upsample_edge_zoh_images_while_fir_suppresses_them() {
    // 1/1 -> 2/1 上采样：基带 205/2048 周期/基准样本，ZOH 镜像落在 1843/4096。
    let nodes = vec![
        ExecNode::source("s", Rate::BASE),
        ExecNode::gain("d", Rate::new(2, 1).unwrap(), 0, ONE),
    ];
    let src = sine(4096, 410, 0.5);
    let zoh = run_edge(&nodes, 1, &src, 4096, ResampleMode::ZeroOrderHold);
    let fir = run_edge(&nodes, 1, &src, 4096, ResampleMode::PolyphaseFir);
    assert_eq!(zoh.len(), 8192);
    assert_eq!(fir.len(), 8192);
    let wz = &zoh[4096..];
    let wf = &fir[4096..];
    let (zf, zi) = (tone_mag(wz, 205), tone_mag(wz, 1843));
    let (ff, fi) = (tone_mag(wf, 205), tone_mag(wf, 1843));
    let z_db = 20.0 * (zi / zf).log10();
    let f_db = 20.0 * (fi / ff).log10();
    println!("upsample ZOH image {z_db:.1} dB; FIR image {f_db:.1} dB");
    println!("upsample ZOH fund {zf:.0} image {zi:.0} ({z_db:.1} dB); FIR fund {ff:.0} image {fi:.0} ({f_db:.1} dB)");
    assert!(zf > 1.0e8 && ff > 1.0e8, "fundamental present: {zf} {ff}");
    assert!(zi > 0.1 * zf, "ZOH image should be strong: {zi} vs {zf}");
    assert!(
        fi < ff * 0.001,
        "FIR image should be suppressed: {fi} vs {ff}"
    );
    assert!(f_db < -40.0, "FIR image {f_db:.1} dB");
}

#[test]
fn downsample_edge_zoh_aliases_while_fir_attenuates() {
    // 2/1 -> 1/1 下采样：源正弦 2866/4096 周期/基准样本（高于目的 Nyquist 0.5 的
    // 折返带），ZOH 折返到 4096-2866=1230；FIR 应在抽取前衰减。
    let nodes = vec![
        ExecNode::source("s", Rate::new(2, 1).unwrap()),
        ExecNode::gain("d", Rate::BASE, 0, ONE),
    ];
    let src = sine(8192, 2866, 0.5);
    let zoh = run_edge(&nodes, 1, &src, 4096, ResampleMode::ZeroOrderHold);
    let fir = run_edge(&nodes, 1, &src, 4096, ResampleMode::PolyphaseFir);
    assert_eq!(zoh.len(), 4096);
    assert_eq!(fir.len(), 4096);
    let wz = &zoh[2048..];
    let wf = &fir[2048..];
    let (zf, za) = (tone_mag(wz, 1433), tone_mag(wz, 615));
    let (ff, fa) = (tone_mag(wf, 1433), tone_mag(wf, 615));
    let z_db = 20.0 * (za / zf).log10();
    let f_db = 20.0 * (fa / ff).log10();
    println!("downsample ZOH fund {zf:.0} alias {za:.0} ({z_db:.1} dB); FIR fund {ff:.0} alias {fa:.0} ({f_db:.1} dB)");
    assert!(zf > 1.0e8, "ZOH fundamental present: {zf}");
    assert!(za > 0.5 * zf, "ZOH alias should be strong: {za} vs {zf}");
    assert!(
        fa < za * 0.001,
        "FIR should suppress out-of-band tone: {fa} vs {za}"
    );
    assert!(
        ff < zf * 0.001,
        "FIR should not pass the out-of-band tone: {ff} vs {zf}"
    );
}

#[test]
fn fir_edge_latency_is_reported_and_zoh_is_zero() {
    let cases = [
        // (源速率, 目的速率, 目的节点速率为主, ZOH 总延迟, FIR 总延迟(base))
        (Rate::BASE, Rate::new(2, 1).unwrap(), 1usize, 0u64, 16u64),
        (Rate::new(2, 1).unwrap(), Rate::BASE, 1, 0, 16),
        (Rate::new(147, 160).unwrap(), Rate::BASE, 1, 0, 18),
        (Rate::BASE, Rate::new(147, 160).unwrap(), 1, 0, 33),
    ];
    for (src, dst, master, zoh_lat, fir_lat) in cases {
        let nodes = vec![ExecNode::source("s", src), ExecNode::gain("d", dst, 0, ONE)];
        let zoh =
            yue_graph::compile_exec_with_resampling(&nodes, master, ResampleMode::ZeroOrderHold)
                .unwrap();
        let fir =
            yue_graph::compile_exec_with_resampling(&nodes, master, ResampleMode::PolyphaseFir)
                .unwrap();
        println!(
            "edge {}:{} -> {}:{}  ZOH lat {}  FIR lat {} (half_len {})",
            src.num,
            src.den,
            dst.num,
            dst.den,
            zoh.total_latency_base,
            fir.total_latency_base,
            yue_resample::Resampler::plan_default(dst.num * src.den, dst.den * src.num)
                .map(|(_, _, h)| h)
                .unwrap_or(0)
        );
        assert_eq!(zoh.total_latency_base, zoh_lat);
        assert_eq!(fir.total_latency_base, fir_lat);
    }
}

#[test]
fn same_rate_graphs_are_identical_under_both_modes() {
    let nodes = vec![
        ExecNode::source("s0", Rate::BASE),
        ExecNode::source("s1", Rate::BASE),
        ExecNode::onepole("p", Rate::BASE, 0, ONE / 4),
        ExecNode::fir("f", Rate::BASE, 1, vec![ONE / 2, ONE / 4, ONE / 4]),
        ExecNode::mix("m", Rate::BASE, vec![2, 3]),
    ];
    let s0: Vec<i32> = (0..64i32).map(|i| (i * 17) % 2001 - 1000).collect();
    let s1: Vec<i32> = (0..64i32).map(|i| (i * 29) % 2001 - 1000).collect();
    let mut outs = Vec::new();
    for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
        let mut ex = Executor::prepare_with_resampling(&nodes, 4, 32, mode).unwrap();
        let mut out = vec![0i32; ex.max_output_block()];
        let mut got = Vec::new();
        for _ in 0..2 {
            let n = ex.process_block(32, &[&s0, &s1], &mut out).unwrap();
            got.extend_from_slice(&out[..n]);
        }
        outs.push(got);
    }
    assert_eq!(outs[0], outs[1]);
}
