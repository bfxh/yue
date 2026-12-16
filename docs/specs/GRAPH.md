# 多速率图执行器规范（M2 基础版）

本文规定 `yue-graph` 的 `Executor`（`crates/yue-graph/src/exec.rs`）的离散语义与边界。单速率图编译 `compile`/`Node` 保持原 API，不在此重复。

## 1. 数据模型

- **速率** `Rate { num, den }`：相对图基准采样率的有理比例，`num/den` 个节点样本对应 1 个基准样本；`num > 0`、`den > 0`，`Rate::new` 会约分。`Rate::BASE = 1/1`。
- **算子** `Op`（无状态、无 `dyn`）：
  - `Source`：外部输入源，`inputs` 必须为空；对应 `process_block` 的 `sources[slot]`，顺序等于 `compiled().source_nodes`（按节点下标升序）。
  - `Gain(i32)`：单输入，Q31 增益，必须在 `[-ONE, ONE]`。
  - `Mix`：多输入求和，输入数 1..=`MAX_VOICES`（64）。
- 图必须是有向无环图；`compile_exec(nodes, master)` 做校验、拓扑排序、延迟传播和 PDC 补齐。

## 2. 块划分（离散时间对齐）

基准时间 `t` 处的块 `[t0, t0+len)` 在速率 `n/d` 的节点上覆盖样本下标：

```
start = ceil(t0 * n / d)
end   = ceil((t0 + len) * n / d)
count = end - start
```

也就是节点样本 `k` 位于基准时刻 `k * d / n`，块按 `[t0, t0+len)` 精确切分。`Yue.Graph` 证明了：

- `samplesBefore n d 0 = 0`；
- `samplesBefore` 单调；
- `blockLen n d t 0 = 0`；
- `blockLen_add`：相邻块长度相加等于合并块长度（分块望远镜恒等式）。

## 3. 延迟与 PDC

- 节点的 `latency` 以**该节点自身采样率**的样本数计，执行器用每节点延迟线真实延迟输出（初值为 0）。
- 节点的 `arrival` 也以自身采样率样本数计：`Source` 的到达时刻就是它的 `latency`。
- 输入到达目的节点 `i` 的换算（从源节点 `j`）：

```
conv = ceil(arrival[j] * dst.den * src.num / (src.den * dst.num))
```

  其中 `dst = rate[i]`、`src = rate[j]`。目的节点先取所有输入 `conv` 的最大值 `M`，第 `k` 条输入的补齐量为 `pad[i][k] = M - conv_k`（单位为目的节点样本数）；节点自身 `arrival[i] = M + latency[i]`。
- `pad` 由边上的整数延迟线实现（初值为 0），因此补齐后每条输入在目的节点采样域恰好到达 `M`。`Yue.Graph` 的 `padList_aligns` 证明：对任意到达时刻列表，`x + (maxList xs - x) = maxList xs`。
- `ExecCompiled::total_latency_base` 是主节点输出相对图起点的延迟，换算到基准采样率并向上取整。

## 4. 边重采样（当前为确定性零阶保持）

从源速率 `src` 到目的速率 `dst`，目的全局样本 `k` 取源样本下标：

```
pos = floor(k * dst.den * src.num / (dst.num * src.den))
```

- 若 `pos` 落在源节点本块范围 `[src_start, src_end)` 内，直接取该样本；
- 若 `pos = src_start - 1`，取源节点上一块最后输出样本（跨块保持）；
- 源节点本块没有新样本时沿用上一块状态；块起点前不存在更早的越界访问。

这是**零阶保持**：无额外群延迟、实现简单、跨块可复现；但它没有抗混叠滤波，**不是高质量重采样器**，也不提供失真/频响误差界。质量重采样留待后续独立实现（多相 FIR 等）。

## 5. 预分配与执行

- `Executor::prepare(nodes, master, max_base_block)` 完成编译并一次性分配：
  - 每节点工作缓冲区（上界 `ceil(max_base_block * num / den) + 1`）；
  - 每节点延迟线（`latency` 个样本）；
  - 每条边的重采样暂存区与 PDC 延迟线（`pad` 个样本）。
- `Executor::process_block(base_len, sources, out) -> Result<usize, ExecError>`：
  - `base_len <= max_base_block`；`sources.len()` 等于 Source 节点数；`out.len()` 至少为本次主节点输出样本数；源样本必须在 `[-ONE, ONE]`（只校验切片内存在的部分）。
  - 超出源切片长度按静音处理。
  - **先校验后写入**：上述错误在修改任何执行器状态之前返回；成功后 `base_pos += base_len`，并返回写入 `out` 的样本数。
  - 热路径不做堆分配：输入暂存与混音贡献数组都使用预分配缓冲区或栈上固定数组；`Gain`/`Mix` 直接调用 `yue_mix::mix_into`（`id` 为输入槽位 `0,1,...`，严格递增）。
  - 主节点输出样本数随块变化（例如主节点速率为 `1/2` 时某些块可能是 0 个样本）；输出缓冲上界由 `Executor::max_output_block()` 给出。

## 6. 错误

`ExecError` 覆盖：`Empty`、`Cycle`、`BadInput`、`BadOutput`、`BadArity`、`GainOutOfRange`、`TooManyInputs`、`BadRate`、`LatencyOverflow`、`InvalidBlockSize`、`BlockTooLarge`、`SourceCount`、`OutputTooSmall`、`BufferOverflow`、`PositionOverflow`、`SourceOutOfRange`、`Mix`。`compile`/`compile_exec` 都拒绝超过 64 路扇入。

## 7. 测试与证明边界

- Rust：`crates/yue-graph/src/exec.rs` 单测覆盖 PDC 补齐、跨速率延迟取整、跨块重采样、分块一致性、增益/混音数值对拍、错误预检不推进状态、短源静音补齐；`crates/yue-conformance/tests/graph_executor.rs` 用固定种子随机 DAG（单速率与多速率）验证不同分块方式输出逐样本一致。
- Lean：`proofs/Yue/Graph.lean` 证明 PDC 补齐与块划分望远镜恒等式（整数抽象）。
- **未证明**：拓扑排序存在性、延迟传播的 DAG 归纳；执行器实现的精化（延迟线、环形缓冲、跨块 `last` 采样、预分配边界、`u64`/`u128` 溢出）；零阶保持重采样的频响/失真界；真实实时回调时序与性能。
