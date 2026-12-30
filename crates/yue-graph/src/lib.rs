//! 混音图：DAG 编译、延迟传播与 PDC 对齐。
//!
//! 约定：
//! - 反馈必须经过显式延迟节点；隐式环在编译期判红。
//! - 每个节点上报自己的 `latency`（样本数），`arrival` 是从源到该节点入口的累计延迟。
//! - 并行路径进同一节点时，短的那条要补 `pad` 个样本，补完两条路径的到达时间相等。

#![forbid(unsafe_code)]
#![warn(missing_docs)]

pub mod exec;

pub use exec::{
    compile_exec, compile_exec_with_resampling, BiquadCoeffs, ExecCompiled, ExecError, ExecNode,
    Executor, Op, Rate, ResampleMode, BIQUAD_COEF_MAX, MAX_BASE_BLOCK, MAX_FIR_TAPS, MAX_SLEW_STEP,
    MAX_WORK_SAMPLES,
};

use std::collections::VecDeque;

use yue_mix::MAX_VOICES;

/// 一个图节点。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Node {
    /// 名字（日志与诊断用）。
    pub name: String,
    /// 自身延迟（样本）。
    pub latency: u32,
    /// 输入节点下标。
    pub inputs: Vec<usize>,
}

impl Node {
    /// 构造。
    #[must_use]
    pub fn new(name: impl Into<String>, latency: u32, inputs: Vec<usize>) -> Self {
        Self {
            name: name.into(),
            latency,
            inputs,
        }
    }
}

/// 编译结果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Compiled {
    /// 拓扑序。
    pub order: Vec<usize>,
    /// 每个节点的入口累计延迟。
    pub arrival: Vec<u32>,
    /// 每个节点的每个输入需要补的延迟（与 `Node::inputs` 对齐）。
    pub pad: Vec<Vec<u32>>,
    /// 全图延迟（所有汇点的最大值）。
    pub total_latency: u32,
}

/// 图错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum GraphError {
    /// 有环。
    Cycle,
    /// 输入下标越界或自指。
    BadInput {
        /// 出错节点。
        node: usize,
        /// 出错输入。
        input: usize,
    },
    /// 空图。
    Empty,
    /// 扇入超过 [`MAX_VOICES`]（64 路，i64 累加安全上限）。
    TooManyInputs {
        /// 出错节点。
        node: usize,
        /// 实际输入数。
        count: usize,
    },
}

/// 编译：拓扑排序 + 延迟传播 + PDC 补齐。
pub fn compile(nodes: &[Node]) -> Result<Compiled, GraphError> {
    if nodes.is_empty() {
        return Err(GraphError::Empty);
    }
    let n = nodes.len();
    for (i, node) in nodes.iter().enumerate() {
        if node.inputs.len() > MAX_VOICES {
            return Err(GraphError::TooManyInputs {
                node: i,
                count: node.inputs.len(),
            });
        }
        for &j in &node.inputs {
            if j >= n || j == i {
                return Err(GraphError::BadInput { node: i, input: j });
            }
        }
    }

    let mut indeg: Vec<usize> = nodes.iter().map(|x| x.inputs.len()).collect();
    let mut succ: Vec<Vec<usize>> = vec![Vec::new(); n];
    for (i, node) in nodes.iter().enumerate() {
        for &j in &node.inputs {
            succ[j].push(i);
        }
    }

    let mut queue: VecDeque<usize> = (0..n).filter(|&i| indeg[i] == 0).collect();
    let mut order = Vec::with_capacity(n);
    while let Some(i) = queue.pop_front() {
        order.push(i);
        for &s in &succ[i] {
            indeg[s] -= 1;
            if indeg[s] == 0 {
                queue.push_back(s);
            }
        }
    }
    if order.len() != n {
        return Err(GraphError::Cycle);
    }

    let mut arrival = vec![0u32; n];
    let mut pad: Vec<Vec<u32>> = vec![Vec::new(); n];
    for &i in &order {
        let inputs = &nodes[i].inputs;
        let max_in = inputs.iter().map(|&j| arrival[j]).max().unwrap_or(0);
        pad[i] = inputs
            .iter()
            .map(|&j| max_in.saturating_sub(arrival[j]))
            .collect();
        arrival[i] = max_in.saturating_add(nodes[i].latency);
    }

    let mut referenced = vec![false; n];
    for node in nodes {
        for &j in &node.inputs {
            referenced[j] = true;
        }
    }
    let total_latency = (0..n)
        .filter(|&i| !referenced[i])
        .map(|i| arrival[i])
        .max()
        .unwrap_or(0);

    Ok(Compiled {
        order,
        arrival,
        pad,
        total_latency,
    })
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn chain_propagates_latency() {
        let nodes = vec![
            Node::new("src", 0, vec![]),
            Node::new("eq", 10, vec![0]),
            Node::new("bus", 20, vec![1]),
            Node::new("out", 30, vec![2]),
        ];
        let c = compile(&nodes).unwrap();
        assert_eq!(c.order, vec![0, 1, 2, 3]);
        assert_eq!(c.arrival, vec![0, 10, 30, 60]);
        assert_eq!(c.total_latency, 60);
    }

    #[test]
    fn parallel_paths_get_padded_to_equal_arrival() {
        let nodes = vec![
            Node::new("src", 0, vec![]),
            Node::new("fast", 10, vec![0]),
            Node::new("slow", 30, vec![0]),
            Node::new("mix", 0, vec![1, 2]),
        ];
        let c = compile(&nodes).unwrap();
        assert_eq!(c.arrival[1], 10);
        assert_eq!(c.arrival[2], 30);
        assert_eq!(c.pad[3], vec![20, 0]);
        assert_eq!(c.arrival[3], 30);
        assert_eq!(c.total_latency, 30);
    }

    #[test]
    fn cycle_is_rejected() {
        let nodes = vec![Node::new("a", 0, vec![1]), Node::new("b", 0, vec![0])];
        assert_eq!(compile(&nodes), Err(GraphError::Cycle));
    }

    #[test]
    fn self_input_is_rejected() {
        let nodes = vec![Node::new("a", 0, vec![0])];
        assert_eq!(
            compile(&nodes),
            Err(GraphError::BadInput { node: 0, input: 0 })
        );
    }

    #[test]
    fn empty_graph_is_rejected() {
        assert_eq!(compile(&[]), Err(GraphError::Empty));
    }

    #[test]
    fn fan_in_over_max_voices_is_rejected() {
        let nodes = vec![Node::new("s", 0, vec![]), Node::new("bus", 0, vec![0; 65])];
        assert_eq!(
            compile(&nodes),
            Err(GraphError::TooManyInputs { node: 1, count: 65 })
        );
    }

    #[test]
    fn sink_total_is_max_over_sinks() {
        let nodes = vec![
            Node::new("src", 5, vec![]),
            Node::new("a", 100, vec![0]),
            Node::new("b", 10, vec![0]),
        ];
        let c = compile(&nodes).unwrap();
        assert_eq!(c.total_latency, 105);
    }
}
