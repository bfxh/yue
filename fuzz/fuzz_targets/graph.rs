#![no_main]
use libfuzzer_sys::fuzz_target;
use yue_graph::{
    compile_exec, compile_exec_with_resampling, BiquadCoeffs, ExecError, ExecNode, Executor, Op,
    Rate, ResampleMode, BIQUAD_COEF_MAX, MAX_SLEW_STEP,
};

fn rate_from(bits: u8) -> Rate {
    let num = u32::from(bits % 7) + 1;
    let den = u32::from((bits / 7) % 7) + 1;
    Rate::new(num, den).expect("nonzero rate")
}

fuzz_target!(|data: &[u8]| {
    if data.is_empty() {
        return;
    }
    let count = usize::from(data[0] % 13);
    let mut nodes = Vec::with_capacity(count);
    for i in 0..count {
        let base = 1 + i * 4;
        let b = |k: usize| data.get(base + k).copied().unwrap_or(0);
        let rate = rate_from(b(0));
        let kind = if i == 0 { 0 } else { b(1) % 16 };
        let mut node = match kind {
            0 => ExecNode::source(format!("n{i}"), rate),
            1 => {
                let input = b(2) as usize % i;
                let gain = i32::from(b(3) as i8) * 1024;
                ExecNode::gain(format!("n{i}"), rate, input, gain)
            }
            2 => {
                let fan_in = 1 + (b(2) as usize % i.min(3));
                let inputs = (0..fan_in)
                    .map(|k| (usize::from(b(3)) + k * 7) % i)
                    .collect();
                ExecNode::mix(format!("n{i}"), rate, inputs)
            }
            3 => {
                let input = b(2) as usize % i;
                let len = [1usize, 3, 5, 7][usize::from(b(3) % 4)];
                let taps = (0..len)
                    .map(|k| {
                        let v = i32::from(b(4 + k).wrapping_mul(37) as i8) * 4096;
                        v.clamp(-(1 << 30), 1 << 30)
                    })
                    .collect();
                ExecNode::fir(format!("n{i}"), rate, input, taps)
            }
            4 => {
                let input = b(2) as usize % i;
                let coeff_at = |k: usize| -> i64 {
                    match b(2) % 4 {
                        0 => BIQUAD_COEF_MAX,
                        1 => -BIQUAD_COEF_MAX,
                        _ => i64::from(b(4 + k) as i8) << 23,
                    }
                };
                let coeffs = BiquadCoeffs::new(
                    coeff_at(0),
                    coeff_at(1),
                    coeff_at(2),
                    coeff_at(3),
                    coeff_at(4),
                );
                ExecNode::biquad(format!("n{i}"), rate, input, coeffs)
            }
            6 => {
                let a = b(2) as usize % i;
                let c = b(3) as usize % i;
                ExecNode::mul(format!("n{i}"), rate, a, c)
            }
            7 => {
                let input = b(2) as usize % i;
                let step = match b(3) % 4 {
                    0 => 0,
                    1 => MAX_SLEW_STEP,
                    2 => i64::from(b(3)) << 22,
                    _ => ((i64::from(b(3)) << 24) | (i64::from(b(2)) << 12))
                        % (MAX_SLEW_STEP + 1),
                };
                ExecNode::slew(format!("n{i}"), rate, input, step)
            }
            8 => {
                let input = b(2) as usize % i;
                let r = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => 1 << 29,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::dcblock(format!("n{i}"), rate, input, r)
            }
            9 => {
                let input = b(2) as usize % i;
                let limit = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => 1 << 29,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::clamp(format!("n{i}"), rate, input, limit)
            }
            10 => {
                let input = b(2) as usize % i;
                ExecNode::abs(format!("n{i}"), rate, input)
            }
            11 => {
                let input = b(2) as usize % i;
                let bias = match b(3) % 4 {
                    0 => -(1 << 30),
                    1 => 0,
                    2 => 1 << 30,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::bias(format!("n{i}"), rate, input, bias)
            }
            12 => {
                let value = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    2 => -(1 << 30),
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::constant(format!("n{i}"), rate, value)
            }
            13 => {
                let a = b(2) as usize % i;
                let c = (a + 1 + usize::from(b(3)) % i) % i;
                ExecNode::min(format!("n{i}"), rate, a, c)
            }
            14 => {
                let a = b(2) as usize % i;
                let c = (a + 1 + usize::from(b(3)) % i) % i;
                ExecNode::max(format!("n{i}"), rate, a, c)
            }
            15 => {
                let input = b(2) as usize % i;
                ExecNode::square(format!("n{i}"), rate, input)
            }
            _ => {
                let input = b(2) as usize % i;
                let k = match b(3) % 4 {
                    0 => 0,
                    1 => 1 << 30,
                    _ => (i32::from(b(3)) << 22).min(1 << 30),
                };
                ExecNode::onepole(format!("n{i}"), rate, input, k)
            }
        };
        if b(3) % 5 == 0 && !matches!(node.op, Op::Fir) {
            node = node.with_latency(u32::from(b(3)) % 33);
        }
        nodes.push(node);
    }
    let tail = data.get(1 + count * 4).copied().unwrap_or(0);
    let master = if nodes.is_empty() {
        0
    } else {
        usize::from(tail) % nodes.len()
    };
    let max_block = 1 + usize::from(tail % 32) as usize;
    if tail & 0x80 != 0 {
        let rate = Rate::new(1, 1).expect("unit rate");
        let cyclic = vec![
            ExecNode::gain("a", rate, 1, 0),
            ExecNode::gain("b", rate, 0, 0),
        ];
        assert_eq!(compile_exec(&cyclic, 0), Err(ExecError::Cycle));
        assert_eq!(
            compile_exec_with_resampling(&cyclic, 0, ResampleMode::PolyphaseFir),
            Err(ExecError::Cycle)
        );
    }
    for mode in [ResampleMode::ZeroOrderHold, ResampleMode::PolyphaseFir] {
        let _ = compile_exec(&nodes, master);
        let _ = compile_exec_with_resampling(&nodes, master, mode);
        if let Ok(mut executor) = Executor::prepare_with_resampling(&nodes, master, max_block, mode)
        {
            let source_count = executor.compiled().source_nodes.len();
            let source_buf: Vec<i32> = data
                .iter()
                .take(32)
                .map(|&x| i32::from(x as i8) * 512)
                .collect();
            let sources: Vec<&[i32]> = (0..source_count).map(|_| source_buf.as_slice()).collect();
            let mut out = vec![0i32; executor.max_output_block()];
            for _ in 0..5 {
                match executor.process_block(max_block, &sources, &mut out) {
                    Ok(written) => assert!(written <= out.len()),
                    Err(_) => break,
                }
            }
        }
    }
});
