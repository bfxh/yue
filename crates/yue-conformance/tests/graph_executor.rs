//! 图执行器一致性：随机 DAG 在不同分块方式下输出必须逐样本一致（含多速率与 PDC）。

use yue_core::ONE;
use yue_graph::{
    BiquadCoeffs, ExecNode, Executor, Op, Rate, ResampleMode, BIQUAD_COEF_MAX, MAX_SLEW_STEP,
};

fn lcg(seed: &mut u64) -> u32 {
    *seed = seed.wrapping_mul(6_364_136_223_846_793_005).wrapping_add(1);
    (*seed >> 33) as u32
}

fn source_buffers(nodes: &[ExecNode], total_base: usize, seed: &mut u64) -> Vec<Vec<i32>> {
    let mut out = Vec::new();
    for (i, node) in nodes.iter().enumerate() {
        if matches!(node.op, Op::Source) {
            let len = (total_base as u128 * node.rate.num as u128).div_ceil(node.rate.den as u128)
                as usize
                + 2;
            let mut v = Vec::with_capacity(len);
            for t in 0..len {
                let jitter = (lcg(seed) % 7) as i32;
                v.push(((i as i32 * 37 + t as i32 * 13 + 7 + jitter) % 2001) - 1000);
            }
            out.push(v);
        }
    }
    out
}

fn render_whole(
    nodes: &[ExecNode],
    master: usize,
    total_base: usize,
    sources: &[Vec<i32>],
    mode: ResampleMode,
) -> (Vec<i32>, usize) {
    let mut ex =
        Executor::prepare_with_resampling(nodes, master, total_base, mode).expect("prepare whole");
    let refs: Vec<&[i32]> = sources.iter().map(Vec::as_slice).collect();
    let mut buf = vec![0; ex.max_output_block()];
    let n = ex
        .process_block(total_base, &refs, &mut buf)
        .expect("whole block");
    (buf[..n].to_vec(), ex.compiled().total_latency_base as usize)
}

fn render_chunked(
    nodes: &[ExecNode],
    master: usize,
    total_base: usize,
    sources: &[Vec<i32>],
    seed: &mut u64,
    mode: ResampleMode,
) -> Vec<i32> {
    let max_chunk = 7usize.min(total_base.max(1));
    let mut ex =
        Executor::prepare_with_resampling(nodes, master, max_chunk, mode).expect("prepare chunked");
    let refs: Vec<&[i32]> = sources.iter().map(Vec::as_slice).collect();
    let mut buf = vec![0; ex.max_output_block()];
    let mut got = Vec::new();
    let mut pos = 0usize;
    while pos < total_base {
        let want = 1 + (lcg(seed) % max_chunk as u32) as usize;
        let len = want.min(total_base - pos);
        let n = ex.process_block(len, &refs, &mut buf).expect("chunk block");
        got.extend_from_slice(&buf[..n]);
        pos += len;
    }
    got
}

#[test]
fn random_single_rate_dags_are_chunking_invariant() {
    let mut seed = 0x5eed_1234u64;
    for case in 0..40 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let latency = lcg(&mut seed) % 5;
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), Rate::BASE)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), Rate::BASE, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => -ONE / 3,
                };
                ExecNode::gain(format!("g{i}"), Rate::BASE, inputs[0], gain)
            };
            nodes.push(node.with_latency(latency));
        }
        let total_base = 24usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        let (whole, _) = render_whole(
            &nodes,
            n - 1,
            total_base,
            &sources,
            ResampleMode::ZeroOrderHold,
        );
        let chunked = render_chunked(
            &nodes,
            n - 1,
            total_base,
            &sources,
            &mut seed,
            ResampleMode::ZeroOrderHold,
        );
        assert_eq!(chunked, whole, "case {case}");
    }
}

#[test]
fn random_multirate_dags_are_chunking_invariant() {
    let rates = [
        Rate::new(1, 2).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x0dd_ba11u64;
    for case in 0..40 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 24usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        let (whole, _) = render_whole(
            &nodes,
            n - 1,
            total_base,
            &sources,
            ResampleMode::ZeroOrderHold,
        );
        let chunked = render_chunked(
            &nodes,
            n - 1,
            total_base,
            &sources,
            &mut seed,
            ResampleMode::ZeroOrderHold,
        );
        assert_eq!(chunked, whole, "case {case}");
    }
}

#[test]
fn random_multirate_fir_dags_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x0f1a_55e5u64;
    for case in 0..40 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        let (whole, _) = render_whole(
            &nodes,
            n - 1,
            total_base,
            &sources,
            ResampleMode::PolyphaseFir,
        );
        let chunked = render_chunked(
            &nodes,
            n - 1,
            total_base,
            &sources,
            &mut seed,
            ResampleMode::PolyphaseFir,
        );
        assert_eq!(chunked, whole, "FIR case {case}");
    }
}

#[test]
fn random_dags_with_fir_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xf1a0_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            let is_fir = !inputs.is_empty() && lcg(&mut seed) % 3 == 0;
            if is_fir {
                let len = [1usize, 3, 5, 7][(lcg(&mut seed) % 4) as usize];
                let taps: Vec<i32> = (0..len)
                    .map(|_| (lcg(&mut seed) % 2001) as i32 - 1000)
                    .collect();
                nodes.push(ExecNode::fir(format!("f{i}"), rate, inputs[0], taps));
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "fir-node case {case} mode {mode:?}");
        }
    }
}

fn random_signed_coeff(seed: &mut u64, max: i64) -> i64 {
    let span = (2 * max + 1) as u64;
    let raw = (u64::from(lcg(seed)) << 1) | u64::from(lcg(seed) & 1);
    (raw % span) as i64 - max
}

#[test]
fn random_dags_with_biquad_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xb19ad5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let coeffs = BiquadCoeffs::new(
                    random_signed_coeff(&mut seed, BIQUAD_COEF_MAX),
                    random_signed_coeff(&mut seed, BIQUAD_COEF_MAX),
                    random_signed_coeff(&mut seed, BIQUAD_COEF_MAX),
                    random_signed_coeff(&mut seed, BIQUAD_COEF_MAX),
                    random_signed_coeff(&mut seed, BIQUAD_COEF_MAX),
                );
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::biquad(format!("b{i}"), rate, inputs[0], coeffs)
                        .with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "biquad-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_onepole_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x0e1e_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let k = match lcg(&mut seed) % 4 {
                    0 => 0,
                    1 => ONE,
                    _ => (lcg(&mut seed) % (ONE as u32 + 1)) as i32,
                };
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::onepole(format!("p{i}"), rate, inputs[0], k).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "onepole-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_mul_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x0a11_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let second = if inputs.len() > 1 {
                    inputs[1]
                } else {
                    inputs[0]
                };
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::mul(format!("x{i}"), rate, inputs[0], second).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "mul-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_slew_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x51e0_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let step = match lcg(&mut seed) % 4 {
                    0 => 0,
                    1 => MAX_SLEW_STEP,
                    2 => i64::from(ONE / 4),
                    _ => {
                        let wide = (u64::from(lcg(&mut seed)) << 32) | u64::from(lcg(&mut seed));
                        (wide % (MAX_SLEW_STEP as u64 + 1)) as i64
                    }
                };
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::slew(format!("r{i}"), rate, inputs[0], step).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "slew-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_dcblock_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xdcb1_0c5eu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let r = match lcg(&mut seed) % 4 {
                    0 => 0,
                    1 => ONE,
                    2 => ONE / 4,
                    _ => (lcg(&mut seed) % (ONE as u32 + 1)) as i32,
                };
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::dcblock(format!("h{i}"), rate, inputs[0], r).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "dcblock-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_clamp_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xc1a0_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let limit = match lcg(&mut seed) % 4 {
                    0 => 0,
                    1 => ONE,
                    2 => ONE / 2,
                    _ => (lcg(&mut seed) % (ONE as u32 + 1)) as i32,
                };
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::clamp(format!("c{i}"), rate, inputs[0], limit).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "clamp-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_abs_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xab50_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let latency = lcg(&mut seed) % 4;
                nodes.push(ExecNode::abs(format!("a{i}"), rate, inputs[0]).with_latency(latency));
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "abs-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_bias_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xb1a5_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if !inputs.is_empty() && lcg(&mut seed) % 3 == 0 {
                let span = 2 * (ONE as u32) + 1;
                let bias = (lcg(&mut seed) % span) as i32 - ONE;
                let latency = lcg(&mut seed) % 4;
                nodes.push(
                    ExecNode::bias(format!("b{i}"), rate, inputs[0], bias).with_latency(latency),
                );
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "bias-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_const_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0xc0a5_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() && lcg(&mut seed) % 2 == 0 {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            let node = if inputs.is_empty() {
                if lcg(&mut seed) % 2 == 0 {
                    ExecNode::source(format!("s{i}"), rate)
                } else {
                    let span = 2 * (ONE as u32) + 1;
                    let value = match lcg(&mut seed) % 4 {
                        0 => 0,
                        1 => ONE,
                        2 => -ONE,
                        _ => (lcg(&mut seed) % span) as i32 - ONE,
                    };
                    ExecNode::constant(format!("k{i}"), rate, value)
                }
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "const-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_minmax_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x4d1a_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if i >= 2 && lcg(&mut seed) % 3 == 0 {
                let a = (lcg(&mut seed) % i as u32) as usize;
                let b = (lcg(&mut seed) % i as u32) as usize;
                let latency = lcg(&mut seed) % 4;
                let node = if lcg(&mut seed) % 2 == 0 {
                    ExecNode::min(format!("n{i}"), rate, a, b)
                } else {
                    ExecNode::max(format!("n{i}"), rate, a, b)
                };
                nodes.push(node.with_latency(latency));
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "minmax-node case {case} mode {mode:?}");
        }
    }
}

#[test]
fn random_dags_with_square_nodes_are_chunking_invariant() {
    let rates = [
        Rate::new(2, 3).unwrap(),
        Rate::BASE,
        Rate::new(3, 2).unwrap(),
        Rate::new(2, 1).unwrap(),
    ];
    let mut seed = 0x5a17_5eedu64;
    for case in 0..30 {
        let n = 3 + (lcg(&mut seed) % 6) as usize;
        let mut nodes = Vec::new();
        for i in 0..n {
            let mut inputs = Vec::new();
            for j in 0..i {
                if lcg(&mut seed) % 3 == 0 {
                    inputs.push(j);
                }
            }
            if i == n - 1 && inputs.is_empty() {
                inputs.push(0);
            }
            let rate = rates[(lcg(&mut seed) % rates.len() as u32) as usize];
            if i >= 1 && lcg(&mut seed) % 3 == 0 {
                let a = (lcg(&mut seed) % i as u32) as usize;
                let latency = lcg(&mut seed) % 4;
                nodes.push(ExecNode::square(format!("q{i}"), rate, a).with_latency(latency));
                continue;
            }
            let node = if inputs.is_empty() {
                ExecNode::source(format!("s{i}"), rate)
            } else if lcg(&mut seed) % 2 == 0 {
                ExecNode::mix(format!("m{i}"), rate, inputs)
            } else {
                let gain = match lcg(&mut seed) % 3 {
                    0 => ONE,
                    1 => ONE / 2,
                    _ => ONE / 5,
                };
                ExecNode::gain(format!("g{i}"), rate, inputs[0], gain)
            };
            let latency = lcg(&mut seed) % 4;
            nodes.push(node.with_latency(latency));
        }
        let total_base = 36usize;
        let sources = source_buffers(&nodes, total_base, &mut seed);
        for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
            let (whole, _) = render_whole(&nodes, n - 1, total_base, &sources, mode);
            let chunked = render_chunked(&nodes, n - 1, total_base, &sources, &mut seed, mode);
            assert_eq!(chunked, whole, "square-node case {case} mode {mode:?}");
        }
    }
}
