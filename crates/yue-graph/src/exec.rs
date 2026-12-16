//! 多速率 + PDC 的图执行器（M2）。
//!
//! 约定：
//! - 每个节点的 `rate` 是相对图基准采样率的比例 `num/den`（采样数/基准样本）。
//! - 节点的 `latency` 以**该节点自身采样率**的样本数计；执行器用延迟线真实延迟输出。
//! - 边上的重采样为确定性的零阶保持（取 `floor(pos)` 源样本）：无额外群延迟，
//!   但**不是**高质量抗混叠重采样器，质量重采样留给后续独立 crate。
//! - PDC：同一节点的输入先换算到目标节点采样域（向上取整），取最大值，短路径用
//!   整数延迟补到该最大值。
//! - 所有工作缓冲区在 [`Executor::prepare`] 中一次分配；[`Executor::process_block`]
//!   不做堆分配，并用 `yue_mix::mix_into` 求和。

#![forbid(unsafe_code)]

use std::collections::VecDeque;
use std::fmt;

use yue_core::ONE;
use yue_mix::{mix_into, Contribution, MixError, MAX_VOICES};

/// 相对图基准采样率的有理速率：`num / den` 个节点样本对应 1 个基准样本。
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Rate {
    /// 分子（必须非零）。
    pub num: u32,
    /// 分母（必须非零）。
    pub den: u32,
}

impl Rate {
    /// 1:1 基准速率。
    pub const BASE: Self = Self { num: 1, den: 1 };

    /// 构造并约分；任一分量为 0 返回 `None`。
    #[must_use]
    pub fn new(num: u32, den: u32) -> Option<Self> {
        if num == 0 || den == 0 {
            return None;
        }
        let g = gcd(num, den);
        Some(Self {
            num: num / g,
            den: den / g,
        })
    }
}

fn gcd(mut a: u32, mut b: u32) -> u32 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// 执行器支持的最小节点算子（刻意保持无状态、无 `dyn`）。
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Op {
    /// 外部输入源节点；`inputs` 必须为空。
    Source,
    /// 单输入增益节点；增益是 Q31，必须在 `[-ONE, ONE]`。
    Gain(i32),
    /// 多输入求和节点；输入数 1..=[`MAX_VOICES`]。
    Mix,
}

/// 执行图节点定义。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecNode {
    /// 名字（诊断用）。
    pub name: String,
    /// 相对基准采样率的速率。
    pub rate: Rate,
    /// 自身延迟（节点采样率下的样本数）。
    pub latency: u32,
    /// 输入节点下标。
    pub inputs: Vec<usize>,
    /// 节点算子。
    pub op: Op,
}

impl ExecNode {
    /// 创建一个外部输入源节点（延迟 0）。
    #[must_use]
    pub fn source(name: impl Into<String>, rate: Rate) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: Vec::new(),
            op: Op::Source,
        }
    }

    /// 创建一个单输入增益节点（延迟 0）。
    #[must_use]
    pub fn gain(name: impl Into<String>, rate: Rate, input: usize, gain: i32) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs: vec![input],
            op: Op::Gain(gain),
        }
    }

    /// 创建一个多输入求和节点（延迟 0）。
    #[must_use]
    pub fn mix(name: impl Into<String>, rate: Rate, inputs: Vec<usize>) -> Self {
        Self {
            name: name.into(),
            rate,
            latency: 0,
            inputs,
            op: Op::Mix,
        }
    }

    /// 设置节点自身延迟（节点采样率下的样本数）。
    #[must_use]
    pub fn with_latency(mut self, latency: u32) -> Self {
        self.latency = latency;
        self
    }
}

/// 图执行/编译错误。
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ExecError {
    /// 空图。
    Empty,
    /// 有环。
    Cycle,
    /// 输入下标越界或自指。
    BadInput {
        /// 出错节点（原始下标）。
        node: usize,
        /// 出错输入。
        input: usize,
    },
    /// `master` 下标越界。
    BadOutput(usize),
    /// 节点算子与输入数量不匹配（Source 带输入、Gain 非单输入、Mix 空输入）。
    BadArity {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 增益不在 `[-ONE, ONE]`。
    GainOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 扇入超过 [`MAX_VOICES`]。
    TooManyInputs {
        /// 出错节点（原始下标）。
        node: usize,
        /// 实际输入数。
        count: usize,
    },
    /// 速率分子或分母为 0。
    BadRate {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 延迟或延迟换算溢出 `u64`/`usize`。
    LatencyOverflow {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// `prepare` 的 `max_base_block` 为 0 或过大。
    InvalidBlockSize,
    /// 请求的基准块长超过 `prepare` 时声明的上限。
    BlockTooLarge {
        /// 上限。
        max: usize,
        /// 本次请求。
        got: usize,
    },
    /// 提供的外部源切片数量与 Source 节点数量不一致。
    SourceCount {
        /// 期望数量。
        expected: usize,
        /// 实际数量。
        got: usize,
    },
    /// 输出缓冲区小于本次主节点输出样本数。
    OutputTooSmall {
        /// 需要的最少样本数。
        needed: usize,
        /// 提供的样本数。
        got: usize,
    },
    /// 块长超过预分配工作缓冲区（理论上不应发生）。
    BufferOverflow {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// 全局样本位置/重采样索引溢出。
    PositionOverflow,
    /// 外部源样本不在 `[-ONE, ONE]`。
    SourceOutOfRange {
        /// 出错节点（原始下标）。
        node: usize,
    },
    /// `mix_into` 校验失败（正常路径不应发生，除非出现实现缺陷）。
    Mix {
        /// 出错节点（原始下标）。
        node: usize,
        /// 底层混音错误。
        error: MixError,
    },
}

impl fmt::Display for ExecError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Empty => f.write_str("empty graph"),
            Self::Cycle => f.write_str("graph has a cycle"),
            Self::BadInput { node, input } => write!(f, "node {node} has bad input {input}"),
            Self::BadOutput(m) => write!(f, "bad master node {m}"),
            Self::BadArity { node } => write!(f, "node {node} has invalid input arity"),
            Self::GainOutOfRange { node } => write!(f, "node {node} gain out of range"),
            Self::TooManyInputs { node, count } => {
                write!(f, "node {node} has {count} inputs (limit {MAX_VOICES})")
            }
            Self::BadRate { node } => write!(f, "node {node} has zero rate component"),
            Self::LatencyOverflow { node } => write!(f, "node {node} latency overflow"),
            Self::InvalidBlockSize => f.write_str("invalid max base block size"),
            Self::BlockTooLarge { max, got } => {
                write!(f, "base block {got} exceeds prepared max {max}")
            }
            Self::SourceCount { expected, got } => {
                write!(f, "expected {expected} source buffers, got {got}")
            }
            Self::OutputTooSmall { needed, got } => {
                write!(f, "output buffer needs {needed} samples, got {got}")
            }
            Self::BufferOverflow { node } => write!(f, "node {node} work buffer overflow"),
            Self::PositionOverflow => f.write_str("sample position overflow"),
            Self::SourceOutOfRange { node } => {
                write!(f, "source node {node} sample outside [-ONE, ONE]")
            }
            Self::Mix { node, error } => write!(f, "node {node} mix failed: {error}"),
        }
    }
}

impl std::error::Error for ExecError {}

/// 多速率图的编译结果。
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ExecCompiled {
    /// 拓扑序（原始节点下标）。
    pub order: Vec<usize>,
    /// 每个节点的到达时刻，单位是该节点自身速率的样本数。
    pub arrival: Vec<u64>,
    /// `pad[i][k]` 是节点 `i` 第 `k` 条输入需要补的延迟，单位是节点 `i` 的样本数。
    pub pad: Vec<Vec<u64>>,
    /// 主节点输出相对图起点的延迟，单位是基准采样率样本数（向上取整）。
    pub total_latency_base: u64,
    /// Source 节点下标（升序，对应 `process_block` 的 `sources` 顺序）。
    pub source_nodes: Vec<usize>,
    /// 主节点下标。
    pub master: usize,
}

fn ceil_ratio(numer: u128, denom: u128) -> Option<u64> {
    if denom == 0 {
        return None;
    }
    let q = numer / denom + u128::from(numer % denom != 0);
    u64::try_from(q).ok()
}

/// 把源节点到达时刻（源速率样本数）换算为目的速率样本数，向上取整。
fn convert_arrival(arrival: u64, dst: Rate, src: Rate) -> Option<u64> {
    let numer = u128::from(arrival)
        .checked_mul(u128::from(src.den))?
        .checked_mul(u128::from(dst.num))?;
    let denom = u128::from(src.num) * u128::from(dst.den);
    ceil_ratio(numer, denom)
}

/// 编译多速率执行图：校验、拓扑排序、延迟传播与 PDC 补齐。
///
/// # Errors
///
/// 空图、环、非法输入/速率/算子、扇入超限或延迟换算溢出时返回 [`ExecError`]。
pub fn compile_exec(nodes: &[ExecNode], master: usize) -> Result<ExecCompiled, ExecError> {
    if nodes.is_empty() {
        return Err(ExecError::Empty);
    }
    let n = nodes.len();
    if master >= n {
        return Err(ExecError::BadOutput(master));
    }
    for (i, node) in nodes.iter().enumerate() {
        if node.rate.num == 0 || node.rate.den == 0 {
            return Err(ExecError::BadRate { node: i });
        }
        for &j in &node.inputs {
            if j >= n || j == i {
                return Err(ExecError::BadInput { node: i, input: j });
            }
        }
        match node.op {
            Op::Source => {
                if !node.inputs.is_empty() {
                    return Err(ExecError::BadArity { node: i });
                }
            }
            Op::Gain(gain) => {
                if node.inputs.len() != 1 {
                    return Err(ExecError::BadArity { node: i });
                }
                if !(-ONE..=ONE).contains(&gain) {
                    return Err(ExecError::GainOutOfRange { node: i });
                }
            }
            Op::Mix => {
                if node.inputs.is_empty() {
                    return Err(ExecError::BadArity { node: i });
                }
                if node.inputs.len() > MAX_VOICES {
                    return Err(ExecError::TooManyInputs {
                        node: i,
                        count: node.inputs.len(),
                    });
                }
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
        return Err(ExecError::Cycle);
    }

    let mut arrival = vec![0u64; n];
    let mut pad: Vec<Vec<u64>> = vec![Vec::new(); n];
    for &i in &order {
        let dst = nodes[i].rate;
        if nodes[i].inputs.is_empty() {
            arrival[i] = u64::from(nodes[i].latency);
            continue;
        }
        let mut conv = Vec::with_capacity(nodes[i].inputs.len());
        let mut max_in = 0u64;
        for &j in &nodes[i].inputs {
            let v = convert_arrival(arrival[j], dst, nodes[j].rate)
                .ok_or(ExecError::LatencyOverflow { node: i })?;
            if v > max_in {
                max_in = v;
            }
            conv.push(v);
        }
        pad[i] = conv.iter().map(|&v| max_in - v).collect();
        arrival[i] = max_in
            .checked_add(u64::from(nodes[i].latency))
            .ok_or(ExecError::LatencyOverflow { node: i })?;
    }

    let master_rate = nodes[master].rate;
    let total_latency_base = ceil_ratio(
        u128::from(arrival[master]) * u128::from(master_rate.den),
        u128::from(master_rate.num),
    )
    .ok_or(ExecError::LatencyOverflow { node: master })?;

    let source_nodes: Vec<usize> = (0..n)
        .filter(|&i| matches!(nodes[i].op, Op::Source))
        .collect();

    Ok(ExecCompiled {
        order,
        arrival,
        pad,
        total_latency_base,
        source_nodes,
        master,
    })
}

struct DelayLine {
    buf: Vec<i32>,
    head: usize,
}

impl DelayLine {
    fn new(delay: usize) -> Self {
        Self {
            buf: vec![0; delay],
            head: 0,
        }
    }

    fn push(&mut self, x: i32) -> i32 {
        if self.buf.is_empty() {
            return x;
        }
        let out = self.buf[self.head];
        self.buf[self.head] = x;
        self.head += 1;
        if self.head == self.buf.len() {
            self.head = 0;
        }
        out
    }
}

struct EdgeState {
    scratch: Vec<i32>,
    delay: DelayLine,
}

/// 预分配好的多速率图执行器。
pub struct Executor {
    compiled: ExecCompiled,
    rates: Vec<Rate>,
    ops: Vec<Op>,
    orig: Vec<usize>,
    rank_of_node: Vec<usize>,
    inputs_rank: Vec<Vec<usize>>,
    source_slot: Vec<usize>,
    node_delay: Vec<DelayLine>,
    buffers: Vec<Vec<i32>>,
    edges: Vec<Vec<EdgeState>>,
    starts: Vec<u64>,
    lens: Vec<usize>,
    last: Vec<i32>,
    pending: Vec<Option<i32>>,
    max_base_block: usize,
    base_pos: u64,
    master_rank: usize,
}

fn max_block_len(rate: Rate, max_base_block: usize) -> Option<usize> {
    let numer = u128::try_from(max_base_block)
        .ok()?
        .checked_mul(u128::from(rate.num))?
        .checked_add(u128::from(rate.den) - 1)?;
    let len = numer / u128::from(rate.den) + 1;
    usize::try_from(len).ok()
}

fn samples_before(base_pos: u64, rate: Rate) -> Option<u64> {
    let numer = u128::from(base_pos).checked_mul(u128::from(rate.num))?;
    ceil_ratio(numer, u128::from(rate.den))
}

fn source_position(dest_idx: u64, dst: Rate, src: Rate) -> Option<u64> {
    let numer = u128::from(dest_idx)
        .checked_mul(u128::from(dst.den))?
        .checked_mul(u128::from(src.num))?;
    let denom = u128::from(dst.num) * u128::from(src.den);
    let q = numer / denom;
    u64::try_from(q).ok()
}

impl Executor {
    /// 编译图并预分配所有工作缓冲区。
    ///
    /// `max_base_block` 是单次 `process_block` 允许的最大基准块长（样本）。
    ///
    /// # Errors
    ///
    /// 图非法时返回 [`ExecError`]；`max_base_block` 为 0 或过大返回
    /// [`ExecError::InvalidBlockSize`]。
    pub fn prepare(
        nodes: &[ExecNode],
        master: usize,
        max_base_block: usize,
    ) -> Result<Self, ExecError> {
        if max_base_block == 0 {
            return Err(ExecError::InvalidBlockSize);
        }
        let compiled = compile_exec(nodes, master)?;
        let n = nodes.len();
        let order = compiled.order.clone();
        let mut rank_of_node = vec![0usize; n];
        for (rank, &orig) in order.iter().enumerate() {
            rank_of_node[orig] = rank;
        }
        let rates: Vec<Rate> = order.iter().map(|&i| nodes[i].rate).collect();
        let ops: Vec<Op> = order.iter().map(|&i| nodes[i].op).collect();
        let orig = order.clone();
        let inputs_rank: Vec<Vec<usize>> = order
            .iter()
            .map(|&i| nodes[i].inputs.iter().map(|&j| rank_of_node[j]).collect())
            .collect();
        let mut source_slot = vec![usize::MAX; n];
        for (slot, &orig_i) in compiled.source_nodes.iter().enumerate() {
            source_slot[rank_of_node[orig_i]] = slot;
        }
        let mut buffers = Vec::with_capacity(n);
        for &r in &rates {
            let cap = max_block_len(r, max_base_block).ok_or(ExecError::InvalidBlockSize)?;
            buffers.push(vec![0i32; cap]);
        }
        let mut node_delay = Vec::with_capacity(n);
        for &orig_i in &order {
            let d = usize::try_from(nodes[orig_i].latency)
                .map_err(|_| ExecError::LatencyOverflow { node: orig_i })?;
            node_delay.push(DelayLine::new(d));
        }
        let mut edges = Vec::with_capacity(n);
        for (rank, &orig_i) in order.iter().enumerate() {
            let mut row = Vec::with_capacity(inputs_rank[rank].len());
            for (k, _) in inputs_rank[rank].iter().enumerate() {
                let pad = usize::try_from(compiled.pad[orig_i][k])
                    .map_err(|_| ExecError::LatencyOverflow { node: orig_i })?;
                row.push(EdgeState {
                    scratch: vec![0i32; buffers[rank].len()],
                    delay: DelayLine::new(pad),
                });
            }
            edges.push(row);
        }
        let master_rank = rank_of_node[master];
        Ok(Self {
            compiled,
            rates,
            ops,
            orig,
            rank_of_node,
            inputs_rank,
            source_slot,
            node_delay,
            buffers,
            edges,
            starts: vec![0; n],
            lens: vec![0; n],
            last: vec![0; n],
            pending: vec![None; n],
            max_base_block,
            base_pos: 0,
            master_rank,
        })
    }

    /// 编译结果。
    #[must_use]
    pub fn compiled(&self) -> &ExecCompiled {
        &self.compiled
    }

    /// 下一次 `process_block` 的基准起点。
    #[must_use]
    pub fn base_pos(&self) -> u64 {
        self.base_pos
    }

    /// 主节点在 `max_base_block` 下可能输出的最大样本数（输出缓冲区上界）。
    #[must_use]
    pub fn max_output_block(&self) -> usize {
        self.buffers[self.master_rank].len()
    }

    /// 处理一个基准块，把主节点输出写入 `out[..返回的样本数]`。
    ///
    /// `sources[slot]` 对应 `compiled().source_nodes[slot]` 的完整外部输入缓冲
    ///（按该源节点速率采样）；超出切片长度的部分按静音处理。`out` 的长度必须
    /// 至少为本次主节点输出样本数（可用 [`Self::max_output_block`] 分配）。
    ///
    /// 所有可预检的错误（块过大、源数量不符、输出缓冲过小、源样本越界）都在
    /// 修改执行器状态之前返回；成功时推进 `base_pos`。
    ///
    /// # Errors
    ///
    /// 输入缓冲/源样本不满足契约，或内部混音校验失败时返回 [`ExecError`]。
    pub fn process_block(
        &mut self,
        base_len: usize,
        sources: &[&[i32]],
        out: &mut [i32],
    ) -> Result<usize, ExecError> {
        if base_len > self.max_base_block {
            return Err(ExecError::BlockTooLarge {
                max: self.max_base_block,
                got: base_len,
            });
        }
        if sources.len() != self.compiled.source_nodes.len() {
            return Err(ExecError::SourceCount {
                expected: self.compiled.source_nodes.len(),
                got: sources.len(),
            });
        }
        let t0 = self.base_pos;
        let t1 = t0
            .checked_add(u64::try_from(base_len).map_err(|_| ExecError::PositionOverflow)?)
            .ok_or(ExecError::PositionOverflow)?;
        let n = self.rates.len();
        for r in 0..n {
            let start = samples_before(t0, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let end = samples_before(t1, self.rates[r]).ok_or(ExecError::PositionOverflow)?;
            let len = usize::try_from(end - start).map_err(|_| ExecError::PositionOverflow)?;
            if len > self.buffers[r].len() {
                return Err(ExecError::BufferOverflow { node: self.orig[r] });
            }
            self.starts[r] = start;
            self.lens[r] = len;
        }
        let master_len = self.lens[self.master_rank];
        if out.len() < master_len {
            return Err(ExecError::OutputTooSmall {
                needed: master_len,
                got: out.len(),
            });
        }
        for (slot, &orig_i) in self.compiled.source_nodes.iter().enumerate() {
            let r = self.rank_of_node[orig_i];
            let start = self.starts[r];
            let len = self.lens[r];
            let src = sources[slot];
            let src_len = u64::try_from(src.len()).map_err(|_| ExecError::PositionOverflow)?;
            for t in 0..len {
                let idx = start + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                if idx < src_len {
                    let v = src[idx as usize];
                    if !(-ONE..=ONE).contains(&v) {
                        return Err(ExecError::SourceOutOfRange { node: orig_i });
                    }
                }
            }
        }
        for slot in self.pending.iter_mut() {
            *slot = None;
        }

        let master_rank = self.master_rank;
        let next_pos = t1;
        let Self {
            rates,
            ops,
            orig,
            inputs_rank,
            source_slot,
            node_delay,
            buffers,
            edges,
            starts,
            lens,
            last,
            pending,
            ..
        } = self;

        for r in 0..n {
            let len = lens[r];
            let start = starts[r];
            let op = ops[r];
            match op {
                Op::Source => {
                    let slot = source_slot[r];
                    let src = sources[slot];
                    let src_len =
                        u64::try_from(src.len()).map_err(|_| ExecError::PositionOverflow)?;
                    let out_buf = &mut buffers[r][..len];
                    let delay = &mut node_delay[r];
                    for (t, slot_out) in out_buf.iter_mut().enumerate() {
                        let idx =
                            start + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                        let raw = if idx < src_len { src[idx as usize] } else { 0 };
                        *slot_out = delay.push(raw);
                    }
                    if len > 0 {
                        pending[r] = Some(out_buf[len - 1]);
                    }
                }
                Op::Gain(_) | Op::Mix => {
                    let (prev_buffers, rest) = buffers.split_at_mut(r);
                    let out_buf = &mut rest[0][..len];
                    let gain = match op {
                        Op::Gain(g) => g,
                        _ => ONE,
                    };
                    let input_count = inputs_rank[r].len();
                    for k in 0..input_count {
                        let src_rank = inputs_rank[r][k];
                        let src_rate = rates[src_rank];
                        let dst_rate = rates[r];
                        let src_start = starts[src_rank];
                        let src_len = lens[src_rank];
                        let src_buf = &prev_buffers[src_rank];
                        let EdgeState { scratch, delay } = &mut edges[r][k];
                        let scratch = &mut scratch[..len];
                        for (t, slot_in) in scratch.iter_mut().enumerate() {
                            let dest_idx = start
                                + u64::try_from(t).map_err(|_| ExecError::PositionOverflow)?;
                            let src_idx = source_position(dest_idx, dst_rate, src_rate)
                                .ok_or(ExecError::PositionOverflow)?;
                            let sample = if src_idx < src_start {
                                if src_idx + 1 == src_start {
                                    last[src_rank]
                                } else {
                                    0
                                }
                            } else {
                                let off = usize::try_from(src_idx - src_start)
                                    .map_err(|_| ExecError::PositionOverflow)?;
                                if off < src_len {
                                    src_buf[off]
                                } else {
                                    0
                                }
                            };
                            *slot_in = delay.push(sample);
                        }
                    }
                    let mut contribs = [Contribution {
                        id: 0,
                        gain: 0,
                        samples: &[],
                    }; MAX_VOICES];
                    for (k, slot) in contribs.iter_mut().enumerate().take(input_count) {
                        *slot = Contribution {
                            id: u32::try_from(k).map_err(|_| ExecError::PositionOverflow)?,
                            gain,
                            samples: &edges[r][k].scratch[..len],
                        };
                    }
                    mix_into(&contribs[..input_count], out_buf).map_err(|error| {
                        ExecError::Mix {
                            node: orig[r],
                            error,
                        }
                    })?;
                    let delay = &mut node_delay[r];
                    for x in out_buf.iter_mut() {
                        *x = delay.push(*x);
                    }
                    if len > 0 {
                        pending[r] = Some(out_buf[len - 1]);
                    }
                }
            }
        }
        for r in 0..n {
            if let Some(v) = pending[r] {
                last[r] = v;
            }
        }
        out[..master_len].copy_from_slice(&buffers[master_rank][..master_len]);
        self.base_pos = next_pos;
        Ok(master_len)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn base() -> Rate {
        Rate::BASE
    }

    #[test]
    fn compile_exec_parallel_paths_get_exact_pads() {
        let nodes = vec![
            ExecNode::source("src", base()),
            ExecNode::gain("fast", base(), 0, ONE / 2).with_latency(10),
            ExecNode::gain("slow", base(), 0, ONE).with_latency(30),
            ExecNode::mix("bus", base(), vec![1, 2]),
        ];
        let c = compile_exec(&nodes, 3).unwrap();
        assert_eq!(c.order, vec![0, 1, 2, 3]);
        assert_eq!(c.arrival, vec![0, 10, 30, 30]);
        assert_eq!(c.pad[3], vec![20, 0]);
        assert_eq!(c.total_latency_base, 30);
        assert_eq!(c.source_nodes, vec![0]);
    }

    #[test]
    fn compile_exec_converts_latency_across_rates_with_ceil() {
        // src0 at 1/2 -> mix at 1/1; src1 at 2/1 latency 1 -> arrival 1 at 2x = 0.5 base -> ceil 1.
        let nodes = vec![
            ExecNode::source("half", Rate::new(1, 2).unwrap()),
            ExecNode::source("double", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let c = compile_exec(&nodes, 2).unwrap();
        assert_eq!(c.arrival, vec![0, 1, 1]);
        assert_eq!(c.pad[2], vec![1, 0]);
        assert_eq!(c.total_latency_base, 1);
    }

    #[test]
    fn compile_exec_rejects_bad_shapes() {
        assert_eq!(compile_exec(&[], 0), Err(ExecError::Empty));
        let src = ExecNode::source("s", base());
        assert_eq!(
            compile_exec(std::slice::from_ref(&src), 1),
            Err(ExecError::BadOutput(1))
        );
        let bad_rate = ExecNode::source("s", Rate { num: 0, den: 1 });
        assert_eq!(
            compile_exec(&[bad_rate], 0),
            Err(ExecError::BadRate { node: 0 })
        );
        let bad_src = ExecNode {
            inputs: vec![1],
            ..src.clone()
        };
        assert_eq!(
            compile_exec(&[bad_src, src.clone()], 0),
            Err(ExecError::BadArity { node: 0 })
        );
        let gain_bad = ExecNode::gain("g", base(), 0, ONE + 1);
        assert_eq!(
            compile_exec(&[src.clone(), gain_bad], 1),
            Err(ExecError::GainOutOfRange { node: 1 })
        );
        let empty_mix = ExecNode::mix("m", base(), vec![]);
        assert_eq!(
            compile_exec(&[empty_mix], 0),
            Err(ExecError::BadArity { node: 0 })
        );
        let cyc = vec![
            ExecNode::mix("a", base(), vec![1]),
            ExecNode::mix("b", base(), vec![0]),
        ];
        assert_eq!(compile_exec(&cyc, 0), Err(ExecError::Cycle));
    }

    #[test]
    fn fan_in_over_max_voices_is_rejected() {
        let mut nodes = vec![ExecNode::source("s", base())];
        nodes.push(ExecNode::mix("bus", base(), vec![0; MAX_VOICES + 1]));
        assert_eq!(
            compile_exec(&nodes, 1),
            Err(ExecError::TooManyInputs {
                node: 1,
                count: MAX_VOICES + 1
            })
        );
    }

    #[test]
    fn executor_pdc_aligns_parallel_paths_and_applies_latency() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("fast", base(), 0, ONE).with_latency(0),
            ExecNode::gain("slow", base(), 0, ONE).with_latency(2),
            ExecNode::mix("mix", base(), vec![1, 2]),
        ];
        let mut ex = Executor::prepare(&nodes, 3, 16).unwrap();
        let s = [100, 200, 300, 400, 500, 600];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(6, &[&s], &mut out).unwrap();
        assert_eq!(&out[..n], &[0, 0, 200, 400, 600, 800]);
        assert_eq!(ex.compiled().total_latency_base, 2);
    }

    #[test]
    fn executor_upsampling_from_half_rate_uses_previous_sample() {
        // source at 1/2, master at 1/1: output holds each source sample for 2 base samples.
        let nodes = vec![
            ExecNode::source("s", Rate::new(1, 2).unwrap()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 1).unwrap();
        let s = [10, 20, 30, 40];
        let mut got = Vec::new();
        let mut out = vec![0; ex.max_output_block()];
        for _ in 0..8 {
            let n = ex.process_block(1, &[&s], &mut out).unwrap();
            got.extend_from_slice(&out[..n]);
        }
        assert_eq!(got, vec![10, 10, 20, 20, 30, 30, 40, 40]);
    }

    #[test]
    fn executor_downsampling_takes_even_source_samples() {
        // source at base, master at 1/2: take source samples at positions 0, 2, 4, ...
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(1, 2).unwrap(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 1).unwrap();
        let s = [10, 20, 30, 40, 50, 60];
        let mut got = Vec::new();
        let mut out = vec![0; ex.max_output_block()];
        for _ in 0..6 {
            let n = ex.process_block(1, &[&s], &mut out).unwrap();
            got.extend_from_slice(&out[..n]);
        }
        assert_eq!(got, vec![10, 30, 50]);
    }

    #[test]
    fn executor_block_partitioning_telescopes_for_multirate_master() {
        // 3/2 master rate: block lengths alternate/round via ceil partition; concatenation must match.
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", Rate::new(3, 2).unwrap(), 0, ONE),
        ];
        let s: Vec<i32> = (1..=24).map(|x| x * 7).collect();
        let total_base = 16usize;

        let mut chunked = Vec::new();
        {
            let mut ex = Executor::prepare(&nodes, 1, 1).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            for _ in 0..total_base {
                let n = ex.process_block(1, &[&s], &mut out).unwrap();
                chunked.extend_from_slice(&out[..n]);
            }
        }
        let mut whole = Vec::new();
        {
            let mut ex = Executor::prepare(&nodes, 1, total_base).unwrap();
            let mut out = vec![0; ex.max_output_block()];
            let n = ex.process_block(total_base, &[&s], &mut out).unwrap();
            whole.extend_from_slice(&out[..n]);
        }
        assert_eq!(chunked, whole);
        assert_eq!(chunked.len(), 24);
    }

    #[test]
    fn executor_pdc_aligns_paths_from_different_rates() {
        // s0: rate 1/2, s1: rate 2/1 with latency 1 (0.5 base -> ceil 1 at mix rate 1/1).
        let nodes = vec![
            ExecNode::source("s0", Rate::new(1, 2).unwrap()),
            ExecNode::source("s1", Rate::new(2, 1).unwrap()).with_latency(1),
            ExecNode::mix("mix", base(), vec![0, 1]),
        ];
        let mut ex = Executor::prepare(&nodes, 2, 4).unwrap();
        assert_eq!(ex.compiled().pad[2], vec![1, 0]);
        let s0 = [100, 200, 300, 400];
        let s1: Vec<i32> = (1..=16).collect();
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&s0, &s1], &mut out).unwrap();
        assert_eq!(&out[..n], &[0, 102, 104, 206]);
    }

    #[test]
    fn executor_gain_and_mix_numerics_match_mix_into() {
        let nodes = vec![
            ExecNode::source("a", base()),
            ExecNode::source("b", base()),
            ExecNode::gain("ga", base(), 0, ONE / 2),
            ExecNode::gain("gb", base(), 1, -ONE / 4),
            ExecNode::mix("bus", base(), vec![2, 3]),
        ];
        let mut ex = Executor::prepare(&nodes, 4, 8).unwrap();
        let a = [ONE / 2, -ONE / 2, ONE, 0];
        let b = [ONE, ONE / 2, -ONE, 0];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&a, &b], &mut out).unwrap();
        let ca = Contribution {
            id: 0,
            gain: ONE / 2,
            samples: &a,
        };
        let cb = Contribution {
            id: 1,
            gain: -ONE / 4,
            samples: &b,
        };
        let mut expect = vec![0; 4];
        mix_into(&[ca, cb], &mut expect).unwrap();
        assert_eq!(&out[..n], &expect[..]);
    }

    #[test]
    fn executor_validates_before_mutating_state() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 4).unwrap();
        let bad = [10, ONE + 1, 30, 40];
        let mut out = vec![0; ex.max_output_block()];
        assert_eq!(
            ex.process_block(4, &[&bad], &mut out),
            Err(ExecError::SourceOutOfRange { node: 0 })
        );
        assert_eq!(ex.base_pos(), 0);
        assert_eq!(
            ex.process_block(1, &[&bad, &bad], &mut out),
            Err(ExecError::SourceCount {
                expected: 1,
                got: 2
            })
        );
        assert_eq!(
            ex.process_block(5, &[&bad], &mut out),
            Err(ExecError::BlockTooLarge { max: 4, got: 5 })
        );
        let mut tiny = [];
        assert_eq!(
            ex.process_block(1, &[&[10, 20]], &mut tiny),
            Err(ExecError::OutputTooSmall { needed: 1, got: 0 })
        );
        assert_eq!(ex.base_pos(), 0);
        let good = [10, 20, 30, 40];
        let n = ex.process_block(4, &[&good], &mut out).unwrap();
        assert_eq!(&out[..n], &good[..]);
    }

    #[test]
    fn executor_short_source_is_zero_filled() {
        let nodes = vec![
            ExecNode::source("s", base()),
            ExecNode::gain("g", base(), 0, ONE),
        ];
        let mut ex = Executor::prepare(&nodes, 1, 8).unwrap();
        let s = [10, 20];
        let mut out = vec![0; ex.max_output_block()];
        let n = ex.process_block(4, &[&s], &mut out).unwrap();
        assert_eq!(&out[..n], &[10, 20, 0, 0]);
    }
}
