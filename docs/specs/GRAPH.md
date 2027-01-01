# 多速率图执行器规范（M2）

本文规定 `yue-graph` 的 `Executor`（`crates/yue-graph/src/exec.rs`）的离散语义与边界。单速率图编译 `compile`/`Node` 保持原 API，不在此重复。

## 1. 数据模型

- **速率** `Rate { num, den }`：相对图基准采样率的有理比例，`num/den` 个节点样本对应 1 个基准样本；`num > 0`、`den > 0`，`Rate::new` 会约分。`Rate::BASE = 1/1`。
- **算子** `Op`（无状态、无 `dyn`）：
  - `Source`：外部输入源，`inputs` 必须为空；对应 `process_block` 的 `sources[slot]`，顺序等于 `compiled().source_nodes`（按节点下标升序）。
  - `Const(i32)`：零输入内部常量源，`inputs` 必须为空（带输入返回 `BadArity`）；常量值 `value` 是 Q1.30 定点且在 `[-ONE, ONE]`（越界返回 `ConstOutOfRange`），每个节点样本输出 `value`。与 `Source` 不同，它不占用 `sources` 缓冲槽位（`compiled().source_nodes` 只列出 `Source` 节点按节点下标升序的列表）。
  - `Gain(i32)`：单输入，Q31 增益，必须在 `[-ONE, ONE]`。
  - `Mix`：多输入求和，输入数 1..=`MAX_VOICES`（64）。
  - `Fir`：单输入因果 FIR 滤波，节点 `taps: Vec<i32>` 是 Q31 抽头 `h[0]..h[L-1]`（`y[n] = Σ h[k]·x[n-k]`），必须非空、奇数长度、`L <= MAX_FIR_TAPS`（257）且每个抽头在 `[-ONE, ONE]`；节点 `latency` 必须等于固有中心延迟 `K = (L - 1) / 2`（`ExecNode::fir` 自动设置，`with_latency` 改成其他值会在编译时报错）。非 `Fir` 节点不得携带非空 `taps`。
  - `Biquad`：单输入双二阶 IIR 滤波（转置直接 II 型，零固有延迟），节点 `biquad: Option<BiquadCoeffs>` 给出 Q1.30 系数 `(b0, b1, b2, a1, a2)`（`a0` 归一化为 `ONE`），每个系数用 `i64` 存放且必须在 `[-BIQUAD_COEF_MAX, BIQUAD_COEF_MAX]`（`BIQUAD_COEF_MAX = 2·ONE = 2^31`）；差分方程为
    `y[n] = sat((b0*x[n] + s1*ONE) >> 30)`、`s1' = sat((b1*x[n] - a1*y[n] + s2*ONE) >> 30)`、`s2' = sat((b2*x[n] - a2*y[n]) >> 30)`，四舍五入偏移 `2^29`、每步状态与输出削波到 `[-ONE, ONE]`。非 `Biquad` 节点不得携带 `Some` 系数，`Biquad` 必须携带系数；`ExecNode::biquad` 自动设置 `latency = 0`，需要额外延迟时用 `with_latency`（由节点延迟线实现）。
  - `OnePole(i32)`：单输入单极点低通（指数平滑）节点，零固有延迟；平滑系数 `k` 是 Q1.30 定点且在 `[0, ONE]`（越界返回 `OnePoleCoefOutOfRange`）。差分方程为
    `y[n] = sat((k*x[n] + (ONE - k)*y[n-1] + HALF) >> 30)`（`HALF = 2^29`，初值 `y[-1] = 0`），每步输出削波到 `[-ONE, ONE]`；`k = ONE` 是恒等直通，`k = 0` 保持上一输出。两个权重非负且和为 `ONE`，累加器绝对值不超过 `ONE^2`。
  - `Mul`：双输入 Q31 乘法（VCA / 环形调制）节点，输入必须恰好 2 路（否则 `BadArity`），零固有延迟、无状态。每个节点样本计算
    `y[n] = sat((a[n] * b[n] + HALF) >> 30)`（`HALF = 2^29`，两路输入按各自输入边到达并补齐）；`a`/`b` 在 `[-ONE, ONE]` 时乘积绝对值不超过 `ONE²`，加 `HALF` 后连 `i64` 都不溢出，输出恒在 `[-ONE, ONE]`。交换两个输入结果不变；乘 `ONE` 在值域内恒等，乘 `0` 归零。
  - `Slew(i64)`：单输入压摆率限制（slew limiter）节点，零固有延迟；`step` 是每样本最大变化量（Q1.30 差值），必须在 `[0, MAX_SLEW_STEP]`（`MAX_SLEW_STEP = 2·ONE = 2^31`，越界返回 `SlewStepOutOfRange`）。设上一输出为 `y`、输入为 `x`：`x - y > step` 时 `y' = y + step`，`x - y < -step` 时 `y' = y - step`，否则 `y' = x`；结果削波到 `[-ONE, ONE]`（`x`/`y` 在值域内且 `step ≥ 0` 时分支值介于 `y` 与 `x` 之间，削波不改变值）。中间差值用 `i64`（`x - y` 可达 `2·ONE = 2^31`，超出 `i32`）。`step = 0` 保持上一输出（零初态静音），`step = 2·ONE` 在值域内恒等直通，`x = y` 是不动点。
  - `DcBlock(i32)`：单输入隔直高通（DC blocker）节点，零固有延迟；反馈系数 `r` 是 Q1.30 定点且在 `[0, ONE]`（越界返回 `DcBlockCoefOutOfRange`）。差分方程为
    `y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`（`HALF = 2^29`，初值 `x[-1] = y[-1] = 0`），每步输出削波到 `[-ONE, ONE]` 并作为新的 `y[n-1]`，`x[n-1]` 记为当前输入。`(x - x1)` 绝对值不超过 `2·ONE`、乘 `ONE` 后不超过 `2·ONE²`，加 `r·y1`（不超过 `ONE²`）后总绝对值不超过 `3·ONE²`，加 `HALF` 仍在 `i64` 范围。`r = ONE` 且 `y1 = x1` 时是恒等直通（零初态整条流输出等于输入）；`r = 0` 是饱和一阶差分（`y[n] = sat(x[n] - x[n-1])`，常值输入首样本直通、其后归零）；零初态首样本直通为 `clip(x)`。
  - `Clamp(i32)`：单输入硬限幅（clamp / hard clip）节点，零固有延迟、无状态；限幅值 `limit` 是 Q1.30 定点且在 `[0, ONE]`（越界返回 `ClampLimitOutOfRange`）。每个节点样本计算 `y[n] = clamp(x[n], -limit, limit)`：`x > limit` 取 `limit`，`x < -limit` 取 `-limit`，否则直通。`0 ≤ limit` 时输出对任意输入恒在 `[-limit, limit]`，因此 `limit = ONE` 在值域内是恒等直通（对任意输入等于 `clip(x)`），`limit = 0` 恒为静音；幂等、关于 0 对称、关于输入单调不降。`-limit` 不会在 `i32` 上溢出（`limit ≥ 0`）。
  - `Abs`：单输入全波整流（abs / full-wave rectifier）节点，零固有延迟、无状态；每个节点样本计算 `y[n] = |x[n]|`（`x < 0` 取 `-x`，否则直通），输出恒非负且在 `[0, ONE]` 内（输入 `x ∈ [-ONE, ONE]`，`-x` 不会在 `i32` 上溢出）；关于 0 对称、幂等、非负输入直通。
  - `Bias(i32)`：单输入直流偏置（bias / DC offset）节点，零固有延迟、无状态；偏置值 `bias` 是 Q1.30 定点且在 `[-ONE, ONE]`（越界返回 `BiasOutOfRange`）。每个节点样本计算 `y[n] = sat(x[n] + bias)`：`x + bias > ONE` 取 `ONE`，`x + bias < -ONE` 取 `-ONE`，否则直通（`x`/`bias` 在 `[-ONE, ONE]`，和落在 `[-2·ONE, 2·ONE]`，用 `i64` 计算后削波）。输出恒在 `[-ONE, ONE]`；`bias = 0` 在值域内恒等、零输入输出 `bias`、`bias = ONE` 把非负输入推满幅、`bias = -ONE` 对非正输入推负满幅；偏置与样本可交换、对样本与偏置分别单调不降。
  - `Min` / `Max`：双输入取小 / 取大选择节点，输入必须恰好 2 路（否则 `BadArity`），零固有延迟、无状态。每个节点样本计算 `y[n] = min(a[n], b[n])` / `y[n] = max(a[n], b[n])`（两路输入按各自输入边到达并补齐）；两路输入在 `[-ONE, ONE]` 时输出也在 `[-ONE, ONE]`。交换两输入结果不变、幂等、结合律，并满足吸收律 `min(a, max(a, b)) = a` 与 `max(a, min(a, b)) = a`；值域内 `min(x, ONE) = x`、`min(x, -ONE) = -ONE`、`max(x, -ONE) = x`、`max(x, ONE) = ONE`。
  - `Square`：单输入平方（waveshaper）节点，零固有延迟、无状态；输入必须恰好一路（否则 `BadArity`）。每个节点样本计算 `y[n] = sat((x[n] * x[n] + HALF) >> 30)`（`x` 在 `[-ONE, ONE]` 时平方不超过 `ONE²`，加 `HALF` 后连 `i64` 都不溢出，四舍五入右移 30 后削波到 `[-ONE, ONE]`）；输出恒非负且在 `[0, ONE]` 内，关于 0 对称 `square(-x) = square(x)`，`0 → 0`、`±ONE → ONE`、`HALF → ONE/4`。
- 图必须是有向无环图；`compile_exec(nodes, master)` / `compile_exec_with_resampling(nodes, master, mode)` 做校验、拓扑排序、延迟传播和 PDC 补齐。
- **边重采样模式** `ResampleMode`：
  - `PolyphaseFir`（默认，`compile_exec` / `Executor::prepare`）：每条异速率边使用 `yue-resample` 的流式多相 FIR，同速率边不插入重采样器；因果前瞻计入边延迟与 PDC；
  - `ZeroOrderHold`（显式模式）：确定性零阶保持，无额外延迟，保留早期 M2 行为（通过 `compile_exec_with_resampling(..., ZeroOrderHold)` / `Executor::prepare_with_resampling(..., ZeroOrderHold)` 选择）。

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

`Yue.GraphTopo`（23 条）进一步建模拓扑序与延迟传播：`inputMax` 极值可取得、`arrival_eq`、任意路径权值 `PathLat ≤ arrival` 且最长路径取到 `arrival`、`padFor` 对齐、`range_is_topo`/`TopoOrder`、可达节点下标严格增大因此无环，以及汇点列表与 `totalLatency` 由汇点取得。

## 3. 延迟与 PDC

- 节点的 `latency` 以**该节点自身采样率**的样本数计。对 `Source`/`Const`/`Gain`/`Mix`/`Biquad`/`OnePole`/`Mul`/`Slew`/`DcBlock`/`Clamp`/`Abs`/`Bias`/`Min`/`Max`/`Square`，执行器用每节点延迟线真实延迟输出（初值为 0）；对 `Fir`，`latency` 是因果卷积的固有延迟 `K = (L-1)/2`：原始卷积输出 `y[n]` 已相对输入中心晚 `K` 个样本，运行期不再叠加第二段延迟线，但 `latency` 仍照常参与到达时刻与 PDC 计算。
- 节点的 `arrival` 也以自身采样率样本数计：`Source` 与 `Const` 的到达时刻就是它的 `latency`。
- 输入到达目的节点 `i` 的换算（从源节点 `j`）：

```
base_conv = ceil(arrival[j] * dst.den * src.num / (src.den * dst.num))
```

  其中 `dst = rate[i]`、`src = rate[j]`。在 `PolyphaseFir` 模式下，若该边异速率，还要加上
  FIR 重采样器的因果前瞻延迟（换算到目的节点采样域并向上取整）：

```
half    = 该边 Resampler 的 latency_input_samples()   （源样本数）
delayDst = ceil(half * dst.num * src.den / (dst.den * src.num))
conv    = base_conv + delayDst
```

  也就是先对源节点到达时刻向上取整，再加上整数化的边延迟 `delayDst`。同速率边、以及
  `ZeroOrderHold` 模式的边 `delayDst = 0`。
- 目的节点先取所有输入 `conv` 的最大值 `M`，第 `k` 条输入的补齐量为 `pad[i][k] = M - conv_k`
  （单位为目的节点样本数）；节点自身 `arrival[i] = M + latency[i]`。
- `pad` 由边上的整数延迟线实现（初值为 0），因此补齐后每条输入在目的节点采样域到达 `M`。
  `Yue.Graph` 的 `padList_aligns` 证明：对任意到达时刻列表，`x + (maxList xs - x) = maxList xs`。
- `ExecCompiled::total_latency_base` 是主节点输出相对图起点的延迟，换算到基准采样率并向上取整。
- **边界**：PDC 的到达时刻是整数域近似（`ceil` 换算）；跨速率路径若存在非整数样本相位差，
  整数延迟线只能对齐到向上取整后的离散索引，不等于对任意输入都逐样本相位精确对齐。

## 4. 边重采样

### 4.1 `ZeroOrderHold`（显式模式）

从源速率 `src` 到目的速率 `dst`，目的全局样本 `k` 取源样本下标：

```
pos = floor(k * dst.den * src.num / (dst.num * src.den))
```

- 若 `pos` 落在源节点本块范围 `[src_start, src_end)` 内，直接取该样本；
- 若 `pos = src_start - 1`，取源节点上一块最后输出样本（跨块保持）；
- 源节点本块没有新样本时沿用上一块状态；块起点前不存在更早的越界访问。

这是**零阶保持**：无额外群延迟、实现简单、跨块可复现；但它没有抗混叠滤波，
**不是高质量重采样器**，也不提供失真/频响误差界。保留它用于向后兼容和低延迟草图。

### 4.2 `PolyphaseFir`（默认）

> 两种模式的实测量化对比（镜像/混叠抑制与 PDC 延迟）见 `docs/results/RESAMPLE-EDGE-EVAL.md` 与 `crates/yue-conformance/tests/graph_edge_resample_eval.rs`；默认切换依据见 `docs/governance/adr/0003-edge-resample-default-mode.md`（accepted，自 2027-01-01 起默认 `PolyphaseFir`）。

- `compile_exec` / `Executor::prepare` 默认启用；也可用
  `compile_exec_with_resampling` / `Executor::prepare_with_resampling(..., PolyphaseFir)` 显式选择，
  `Executor::resample_mode()` 返回当前模式。
- 对每条异速率边 `src -> dst`，按
  `up / down = (dst.num * src.den) / (dst.den * src.num)` 用 `gcd` 约分，构造独立的流式
  `Resampler`。约分后 `up > 2048`、系数表超限等错误在编译/配置阶段返回
  `ExecError::Resample { node, input, error }`；同速率边（约分后 `up = down`）不插重采样器。
- 每条边在目的节点求值前，把源节点**当前块**的 `src_len` 个输出样本顺序送入该边的
  `Resampler::process_into`（预分配 `fresh` 缓冲）。源节点块按拓扑序已经算完，因此输入流
  依次拼接就是完整源样本流，分块方式不改变结果。
- 因果前瞻 `half` 个源样本换算为目的域延迟 `delayDst = ceil(half * up / down)`。
  目的全局样本 `k` 的 FIR 结果取流输出的 `y[k - delayDst]`；`k < delayDst` 补 0。
  然后该结果再进入本边的 PDC `pad` 延迟线。
- 已产出但尚未被目的块消费的输出保存在每条边预分配的固定环形队列 `pending` 中；
  消费严格按 `y[0], y[1], ...` 顺序进行。每块调用只做预分配缓冲读写，不做堆分配。
- 因果性：若到基准时刻 `t` 源节点已有 `C = ceil(t * src_rate)` 个输入，重采样器已产出
  `outCount(C) = ceil(max(0, C - half) * up / down)` 个输出；对目的块结束时刻
  `dst_end = ceil(t * dst_rate)`，`outCount` 足以覆盖 `max(0, dst_end - delayDst)` 个需求
  （`Yue.Resample.outCount_latency_gap` 与 `ceilDivR_add_ge` 给出整数依据）。
- 运行期 `Resampler` 错误映射为 `ExecError::Resample`；若因果/队列不变量失效则返回
  `ExecError::ResampleUnderrun`（正常路径不应出现）。

## 5. 预分配与执行

- `Executor::prepare(nodes, master, max_base_block)` 等价于
  `prepare_with_resampling(..., PolyphaseFir)`；`max_base_block` 必须满足
  `1 <= max_base_block <= MAX_BASE_BLOCK`（`65_536`），否则返回 `ExecError::InvalidBlockSize`。
  `prepare_with_resampling` 完成编译并一次性分配：
  - 每节点工作缓冲区（上界 `ceil(max_base_block * num / den) + 1`）；
  - 每节点延迟线（`Source`/`Const`/`Gain`/`Mix`/`Biquad`/`OnePole`/`Mul`/`Slew`/`DcBlock`/`Clamp`/`Abs`/`Bias`/`Min`/`Max`/`Square` 为 `latency` 个样本；`Fir` 为 0 个额外延迟样本，改为预分配 `L` 个抽头副本与 `L-1` 个样本历史环，均计入预算）；`Biquad` 另为每节点保存固定 `(s1, s2)` 两个 `i32` 状态，`OnePole` 与 `Slew` 另为每节点各保存 1 个 `i32` 状态，`DcBlock` 另为每节点保存固定 `(x1, y1)` 两个 `i32` 状态（`Clamp`/`Abs`/`Bias`/`Const`/`Min`/`Max`/`Square` 无每节点状态；初值 0；与 `pending`/`last` 同属节点元数据，不计入样本预算）；
  - 每条边的重采样暂存区与 PDC 延迟线（`pad` 个样本）；
  - `PolyphaseFir` 的每条异速率边：`Resampler`（系数表 `up * (2*half_len+1)` 与输入历史
    `2*half_len+1` 个 `i32`，由 `Resampler::default_work_samples` 在构造前计入预算）、`fresh`
    输出暂存（上界 `ceil(src_max_block * up / down) + 2`）、`pending` 环形队列
    （容量 `fresh_cap + up + 16`）。容量推导依据：块结束时未消费输出 `< up/down + 2`
    （由 `outCount` 与其 `ceil` 上界得到），因此每块新产出叠加后不超过该容量。
- 所有预分配样本数（每节点缓冲、节点延迟线、每条边 PDC 延迟线、边暂存、FIR `fresh`/`pending`
  以及每条 FIR 边重采样器的系数表与环形历史）合计不得超过 `MAX_WORK_SAMPLES = 16_777_216`
  （64 MiB，i32）；超过时在分配对应缓冲前返回 `ExecError::ResourceLimit { node, samples }`。
  因此非法速率比、超大 `latency`、高扇入/大量 FIR 边图不会让很小的图定义申请无界内存。
- 编译期 `fir_edge_plan` 使用不分配系数表的 `Resampler::plan_default` 计算 `up/down/half_len`
  与延迟，不在每条边上临时生成系数表。
- `Executor::process_block(base_len, sources, out) -> Result<usize, ExecError>`：
  - `base_len <= max_base_block`；`sources.len()` 等于 `Source` 节点数（`Const` 节点不占外部槽位）；`out.len()` 至少为本次主节点输出样本数；源样本必须在 `[-ONE, ONE]`（只校验切片内存在的部分）。
  - 超出源切片长度按静音处理。
  - **先校验后写入**：上述错误在修改任何执行器状态之前返回；成功后 `base_pos += base_len`，并返回写入 `out` 的样本数。
  - 热路径不做堆分配：输入暂存、重采样 `fresh`、`pending` 环形队列、混音贡献数组与 `Fir` 节点历史环都使用预分配缓冲区或栈上固定数组；`Gain`/`Mix` 直接调用 `yue_mix::mix_into`（`id` 为输入槽位 `0,1,...`，严格递增）。`Fir` 节点对每条输入记录直接做 `i128` 抽头点积（`L <= 257`，界为 `257·ONE²`），加 `2^29` 后算术右移 30，再削波到 `[-ONE, ONE]`；历史缓冲按“最新在前”的逻辑顺序更新（实现为定长环形缓冲），单抽头 `[ONE]` 为恒等直通。`Biquad` 节点按转置直接 II 型逐样本计算三处 `i128` 累加（系数在 `±2·ONE`、状态与样本在 `[-ONE, ONE]` 时绝对值界分别为 `3·ONE²`/`5·ONE²`/`4·ONE²`，加 `2^29` 后连 `i64` 都不溢出），先削波到 `[-ONE, ONE]` 再写入 `i32` 输出与 `(s1, s2)` 状态；由于每步饱和，任意合法系数（含不稳定极点）下状态与输出始终在 `[-ONE, ONE]`，不会出现 `i32`/`i64`/`i128` 溢出；单位系数 `(ONE,0,0,0,0)` 从零状态为恒等直通，零输入保持静音。`OnePole` 节点按凸组合逐样本计算 `k*x + (ONE - k)*y`（`k ∈ [0, ONE]`、`x`/`y` 在 `[-ONE, ONE]` 时绝对值界 `ONE²`，加 `HALF` 后连 `i64` 都不溢出），四舍五入右移 30 并削波到 `[-ONE, ONE]` 后写入 `i32` 输出与状态；`k = ONE` 在值域内恒等直通，`k = 0` 保持上一输出（零初态保持静音），`x = y` 是不动点，热路径零堆分配。`Mul` 节点对两路已到达/补齐的输入逐样本相乘（`a*b` 绝对值界 `ONE²`，`i128` 中间量加 `HALF` 右移 30 后削波到 `[-ONE, ONE]`），再写入 `i32` 输出；无每节点状态，热路径零堆分配。`Slew` 节点按上一输出 `y` 与输入 `x` 的 `i64` 差值朝输入移动至多 `step`（`y ± step` 或 `x`），削波到 `[-ONE, ONE]` 后写入 `i32` 输出与状态；每步变化量绝对值不超过 `step`，热路径零堆分配。`DcBlock` 节点按 `((x - x1) * ONE + r * y1 + HALF) >> 30` 逐样本计算（`(x - x1) * ONE` 绝对值界 `2·ONE²`、加 `r * y1`（界 `ONE²`）后总和界 `3·ONE²`，`i128` 中间量加 `HALF` 后仍远小于 `i64` 上界），四舍五入右移 30 并削波到 `[-ONE, ONE]` 后写入 `i32` 输出与 `(x1, y1)` 状态；`r = ONE` 且 `y1 = x1` 时在值域内恒等直通，`r = 0` 是饱和一阶差分，热路径零堆分配。`Clamp` 节点逐样本做硬限幅（`x > limit` 取 `limit`，`x < -limit` 取 `-limit`，否则直通），输出恒在 `[-limit, limit]`；无状态，热路径零堆分配。`Abs` 节点逐样本取绝对值（`x < 0` 取 `-x`，否则直通），输出恒非负且在 `[0, ONE]`；无状态，热路径零堆分配。`Bias` 节点逐样本做饱和加 `sat(x + bias)`（和用 `i64` 计算后削波到 `[-ONE, ONE]`），输出恒在 `[-ONE, ONE]`；无状态，热路径零堆分配。`Const` 节点不读取输入或 `sources` 槽位，逐样本把常量 `value` 写入输出（`with_latency` 照常经节点延迟线延迟，延迟期间输出 0）；无状态，热路径零堆分配。`Min`/`Max` 节点对两路已到达/补齐的输入逐样本取小/取大（`x.min(y)`/`x.max(y)`），再写入 `i32` 输出；无每节点状态，热路径零堆分配。`Square` 节点逐样本计算 `sat((x * x + HALF) >> 30)`（`i128` 平方加 `HALF` 后右移 30 并削波到 `[-ONE, ONE]`），输出恒非负；无每节点状态，热路径零堆分配。
  - 主节点输出样本数随块变化（例如主节点速率为 `1/2` 时某些块可能是 0 个样本）；输出缓冲上界由 `Executor::max_output_block()` 给出。
  - FIR 模式没有额外的图结束 `flush` 接口；输出是在因果延迟线中延迟后的流，末尾不会补出依赖图时间范围之外未来输入的样本。

## 6. 错误

`ExecError` 覆盖：`Empty`、`Cycle`、`BadInput`、`BadOutput`、`BadArity`、`GainOutOfRange`、`TooManyInputs`、`BadRate`、`LatencyOverflow`、`InvalidBlockSize`、`ResourceLimit { node, samples }`、`BlockTooLarge`、`SourceCount`、`OutputTooSmall`、`BufferOverflow`、`PositionOverflow`、`SourceOutOfRange`、`Mix`、`Resample { node, input, error }`、`ResampleUnderrun { node }`、`InvalidFirTaps { node }`、`FirTapOutOfRange { node }`、`FirLatencyMismatch { node, expected, got }`、`BiquadCoefOutOfRange { node }`、`InvalidBiquad { node }`、`OnePoleCoefOutOfRange { node }`、`SlewStepOutOfRange { node }`、`DcBlockCoefOutOfRange { node }`、`ClampLimitOutOfRange { node }`、`BiasOutOfRange { node }`、`ConstOutOfRange { node }`。`compile`/`compile_exec` 都拒绝超过 64 路扇入；`Fir` 抽头形状/范围/固有延迟、`Biquad` 系数形状/范围、`OnePole` 系数范围、`Mul`/`Min`/`Max` 双输入 arity、`Slew` 步长/单输入 arity、`DcBlock` 系数/单输入 arity、`Clamp` 限幅值/单输入 arity 、`Abs` 单输入 arity 、`Bias` 偏置值/单输入 arity 、`Square` 单输入 arity 与 `Const` 常量值/零输入 arity 校验排在拓扑排序与 PDC 计算之前。

## 7. 测试与证明边界

- Rust：`crates/yue-graph/src/exec.rs` 单测覆盖 PDC 补齐、跨速率延迟取整、跨块重采样、分块一致性、增益/混音数值对拍、错误预检不推进状态、短源静音补齐、超大 `max_base_block`/速率/延迟/节点数触发 `InvalidBlockSize`/`ResourceLimit`；FIR 模式另覆盖延迟/PDC 补齐、单边结果与独立 `Resampler + delayDst` 逐样本对拍、整块与逐块执行一致、同速率边直通、比例超限拒绝、FIR 并行路径 PDC 对齐、最大 2048 相位上采样，以及大量 FIR 边时重采样器系数表计入预算并触发 `ResourceLimit`（`fir_resampler_coefficients_are_charged_to_work_budget`）。`Fir` 节点单测覆盖抽头形状/范围/固有延迟校验与错误变体、与独立直接卷积参考逐样本对拍、`[ONE]` 单抽头恒等、固有延迟进入 PDC 且不双倍延迟、跨空块分块一致性、多相 FIR 重采样边后接 FIR 节点的分块一致性（`fir_node_*`）。`Biquad` 节点单测覆盖系数形状/范围校验与 `InvalidBiquad`/`BiquadCoefOutOfRange`/`BadArity` 错误变体（含 `±2·ONE` 边界）、单位系数恒等、单极点 `y[n]=x[n]+0.5y[n-1]` 解析脉冲响应 `1, 1/2, 1/4, ...`、极端不稳定反馈 `±2·ONE` 下输出/状态饱和有界且与独立参考实现逐样本对拍（另 12 组随机系数覆盖范围极值）、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 Biquad 的整块/逐块一致（`biquad_node_*`）。`OnePole` 节点单测覆盖系数范围/形状校验与 `OnePoleCoefOutOfRange`/`BadArity` 错误变体（含 `0`/`ONE` 边界）、`k = ONE` 恒等直通、`k = 0` 保持与零初态静音、`k = ONE/2` 单位脉冲响应 `1/2, 1/4, 1/8, ...`、16 组随机系数与输入对独立参考实现逐样本对拍且输出有界、常值流收敛与不动点附近检查、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接单极点的整块/逐块一致（`onepole_node_*`）。`Mul` 节点单测覆盖双输入 arity 校验（0/1/3 路输入返回 `BadArity`）、边界值（`±ONE`、`0`、`HALF`）与交换接线对称、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块一致性、`with_latency` 延迟线，以及两路异速率输入（其中一路经 `1/1 → 3/2` 多相 FIR 边，边延迟 16 基准样本）的整块/逐块一致（`mul_node_*`）。`Slew` 节点单测覆盖单输入 arity 与步长范围校验（`-1`/`MAX_SLEW_STEP+1`/`i64::MIN`/`i64::MAX` 返回 `SlewStepOutOfRange`，含 `0`/`1`/`ONE`/`MAX_SLEW_STEP` 边界）、`step = 0` 保持与零初态静音、`step = MAX_SLEW_STEP` 恒等直通、`step = ONE/4` 从 0 到 `ONE` 的四步斜坡、16 组随机步长（含用 64 位组合得到的全范围随机值）与随机输入对独立参考实现逐样本对拍且输出有界、每步变化量 ≤ `step`、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 `Slew` 的整块/逐块一致（`slew_node_*`）。`DcBlock` 节点单测覆盖单输入 arity 与系数范围校验（0/1/2 路输入与 `-1`/`ONE+1`/`i32::MIN`/`i32::MAX` 越界返回 `BadArity`/`DcBlockCoefOutOfRange`，含 `0`/`1`/`ONE/2`/`ONE` 边界）、`r = ONE` 恒等直通、`r = 0` 单位脉冲响应 `[ONE, -ONE, 0, ...]` 与常值输入首样本直通后归零、`r = ONE/2` 常值输入指数衰减 `1/2, 1/4, 1/8, ...`、16 组随机系数与输入对独立参考实现逐样本对拍且输出有界、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 `DcBlock` 的整块/逐块一致（`dcblock_node_*`）。`Clamp` 节点单测覆盖单输入 arity 与限幅值范围校验（0/2 路输入与 `-1`/`ONE+1`/`i32::MIN`/`i32::MAX` 越界返回 `BadArity`/`ClampLimitOutOfRange`，含 `0`/`1`/`ONE/2`/`ONE` 边界）、`limit = ONE` 恒等直通、`limit = 0` 恒静音、`limit = ONE/2` 削波边界与内部直通、对称性 `clamp(-x) = -clamp(x)` 与幂等性、16 组随机限幅值与输入对独立参考实现逐样本对拍且输出在 `[-limit, limit]` 内、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 `Clamp` 的整块/逐块一致（`clamp_node_*`）。`Abs` 节点单测覆盖单输入 arity 校验（0/2 路输入返回 `BadArity`）、探针值验证 `|x|`（`-ONE→ONE`、`-ONE/2→ONE/2`、`-1→1`、`0→0` 等）、对称性 `|−x| = |x|`/幂等/非负、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]` 内、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 `Abs` 的整块/逐块一致（`abs_node_*`）。`Bias` 节点单测覆盖单输入 arity 与偏置值范围校验（0/2 路输入与 `-ONE-1`/`ONE+1`/`i32::MIN`/`i32::MAX` 返回 `BadArity`/`BiasOutOfRange`，含 `-ONE`/`0`/`ONE/2`/`ONE` 边界）、`bias = 0` 恒等、`bias = ONE/4` 平移、`bias = ±ONE` 饱和（`ONE` 推满幅、`-ONE` 推负满幅、满幅/零点精确值）、关于样本单调不降与同时取负对称、16 组随机偏置与输入对独立参考实现逐样本对拍且输出在 `[-ONE, ONE]` 内、跨空块分块一致性、`with_latency` 延迟线，以及多相 FIR 重采样边后接 `Bias` 的整块/逐块一致（`bias_node_*`）。`Const` 节点单测覆盖零输入 arity 与常量值范围校验（带 1 路输入返回 `BadArity`，`-ONE-1`/`ONE+1`/`i32::MIN`/`i32::MAX` 返回 `ConstOutOfRange`，含 `-ONE`/`0`/`ONE/3`/`ONE` 边界，且 `source_nodes` 为空）、无外部 `sources` 时跨空块输出恒定常量、作为 `Mix` 输入与外部源饱和相加且源槽位只计 `Source`、16 组随机常量值对拍且输出有界、跨空块分块/`with_latency` 延迟线输出前导 0、以及多相 FIR 重采样边后接 `Gain` 的整块/逐块一致（`const_node_*`）。`Min`/`Max` 节点单测覆盖双输入 arity 校验（0/1/3 路输入返回 `BadArity`，含合法两输入节点 `latency = 0` 与 `pad` 校验）、探针值与格语义（与最小值/最大值对拍、交换律、幂等、结合律、吸收律 `min(a, max(a, b)) = a`/`max(a, min(a, b)) = a` 及有界性）、16 组随机输入对独立参考实现逐样本对拍且输出有界、跨空块分块一致性、`with_latency(2)` 延迟线，以及两路异速率输入（其中一路经 `1/1 → 3/2` 多相 FIR 边，边延迟 16 基准样本）的整块/逐块一致（`minmax_node_*`）。`Square` 节点单测覆盖单输入 arity 校验（0/2 路输入返回 `BadArity`）、探针值 `0→0`/`±ONE→ONE`/`±HALF→ONE/4` 与对称/非负/非负区间单调、16 组随机输入对独立参考实现逐样本对拍且输出在 `[0, ONE]` 内、跨空块分块一致性、`with_latency(2)` 延迟线，以及多相 FIR 重采样边后接 `Square` 的整块/逐块一致（`square_node_*`）。
  `crates/yue-conformance/tests/graph_executor.rs` 用固定种子随机 DAG（单速率、多速率 ZOH、多速率 FIR 各 40 组，含 `Fir` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，含 `Biquad` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `OnePole` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Mul` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Slew` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `DcBlock` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Clamp` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Abs` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Bias` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Const` 节点（部分图没有外部 `Source`）的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Min`/`Max` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组，及含 `Square` 节点的多速率 ZOH/PolyphaseFir 混合 DAG 30 组）验证不同分块方式输出逐样本一致；`fuzz/fuzz_targets/graph.rs` 也随机生成 1/3/5/7 抽头 `Fir` 节点、合法范围内（含 `±2·ONE` 极值）的 `Biquad` 节点、`[0, ONE]` 的 `OnePole` 节点、双输入 `Mul` 节点、`[0, MAX_SLEW_STEP]` 的 `Slew` 节点、`[0, ONE]` 的 `DcBlock` 节点、`[0, ONE]` 的 `Clamp` 节点、无参数 `Abs` 节点、`[-ONE, ONE]` 的 `Bias` 节点、`Const` 常量源节点、无参数 `Min`/`Max` 双输入节点与 `Square` 单输入节点执行，`parser_fuzz_smoke.rs` 的确定性 `exercise_graph` 同步覆盖 `Fir`/`Biquad`/`OnePole`/`Mul`/`Slew`/`DcBlock`/`Clamp`/`Abs`/`Bias`/`Const`/`Min`/`Max`/`Square`，并有 `onepole_smooth`、`mul_vca`、`slew_declick`、`dcblock_remove` 与 `clamp_limit`、`abs_rectify` 与 `bias_offset`、`const_dc` 与 `min_pair`、`max_pair`、`square_shaper` 语料种子。
- Rust（续）：`crates/yue-conformance/tests/graph_edge_resample_eval.rs`（4 个测试）量化 ZOH 与 PolyphaseFir 的差异并锁定评估结论：2× 上采样镜像 ZOH −16.0 dB vs FIR −93.8 dB，2× 下采样带外音折返 ZOH −0.0 dB vs FIR 到测量噪声底，`1/1→2/1`/`2/1→1/1`/`147/160→1/1`/`1/1→147/160` 的 `total_latency_base`（ZOH 0，FIR 16/16/18/33），同速率图两模式逐样本一致。`crates/yue-conformance/tests/graph_latency.rs`（4 个测试）用独立 DFS 判环与记忆化最长路 oracle 对拍任意节点下标排列的随机 DAG 及任意随机有环/无环图，核对 `Compile` 的 `order`/`pad`/`arrival`/`total` 与 `GraphError::Cycle`。
- Lean：`proofs/Yue/Graph.lean` 证明 PDC 补齐与块划分望远镜恒等式；`proofs/Yue/GraphTopo.lean` 证明拓扑序存在性（`range_is_topo`）、无环可达（`topo_no_cycle`）、最长路径取得（`arrival_attained`）、`padFor` 对齐与汇点总延迟取得（`totalLatency_attained`）；`proofs/Yue/GraphFir.lean`（16 条）建模输入输出、历史与流式 `graphFirPush`/`graphFirRun`，证明合法抽头下点积与四舍五入偏移不溢出 `i128`、输出 `[-ONE, ONE]`/`i32` 界、历史长度保持、输出个数等于输入个数、任意输出有界、逐块拼接（`graphFirRun_append`）、单抽头恒等与直流不动点；`proofs/Yue/GraphBiquad.lean`（27 条）建模系数/状态与流式 `biquadPush`/`biquadRun`，证明三处 Q60 累加器分别不超过 `3/5/4·ONE²` 且加 `HALF` 后仍落在 `i64` 范围、每步输出与状态因削波落在 `[-ONE, ONE]` 与 `i32` 范围（对任意系数与初态）、输出个数等于输入个数、任意输出有界、合法初态下最终状态有界、单位系数恒等、仅 `b0` 非零时的首样本增益语义、任意系数下零输入保持静音与逐块拼接（`biquadRun_append`）；`proofs/Yue/GraphOnePole.lean`（24 条）建模单极点系数 `[0, ONE]` 的凸组合累加器界 `ONE²`、加 `HALF` 仍在 `i64` 范围、削波输出/状态 `[-ONE, ONE]` 与 `i32` 界（对任意系数与初态）、`k = ONE` 恒等、`k = 0` 保持、`x = y` 不动点、零输入静音、输出个数保持、常值流不动点与 `onePoleRun_append` 分块拼接；`proofs/Yue/GraphMul.lean`（25 条）建模双输入乘法的乘积 `ONE²` 界、加 `HALF` 仍在 `i64` 范围、输出 `[-ONE, ONE]` 与 `i32` 界（对任意输入）、交换律、乘 `ONE` 恒等、乘 `0` 归零、两边取负不变、边界值精确结果、等长配对输出个数保持、任意配对输出有界、`mulRun_append` 分块拼接、`mulRun_comm` 交换输入与全 `ONE`/全 `0` 流的化简；`proofs/Yue/GraphSlew.lean`（23 条）建模压摆率限制的未削波分支值在 `[-ONE, ONE]`（值域内且 `step ≥ 0`）、输出 `[-ONE, ONE]` 与 `i32` 界（对任意输入）、`step = 0` 保持、`step ≥ 2·ONE` 恒等、`x = y` 不动点、零输入静音、单步变化量受 `step` 限制、输出介于旧状态与输入之间，以及 `slewRun` 的输出个数保持、任意输出有界、初态有界下的最终状态有界、`slewRun_append` 分块拼接、`step = 0` 常值流、`step ≥ 2·ONE` 恒等流、零输入流与常值流不动点；`proofs/Yue/GraphDcBlock.lean`（26 条）建模隔直高通的累加器界 `(x - x1) * ONE + r * y1` 绝对值不超过 `3·ONE²`、加 `HALF` 仍在 `i64` 范围、输出 `[-ONE, ONE]` 与 `i32` 界（对任意系数与初态）、零初态首样本直通、`r = ONE` 且 `y1 = x1` 时恒等（零初态整条流输出等于输入）、`r = 0` 时饱和一阶差分、零输入静音、输出个数保持、任意输出有界、合法初态下最终状态两个分量有界、`dcRun_append` 分块拼接，以及 `r = 0` 时常值输入首样本直通后归零并进入稳态 `(c, 0)`；`proofs/Yue/GraphClamp.lean`（26 条）建模硬限幅在 `0 ≤ l` 时输出恒在 `[-l, l]`、`l ≤ ONE` 时 `[-ONE, ONE]`/`i32` 界（任意输入）、`|x| ≤ l` 直通、`l ≤ x → l`、`x ≤ -l → -l`、零输入保持、`l = 0` 恒静音、`l = ONE` 退化为 `clip` 且值域内恒等、幂等、对称、单调、非负/非正保持，以及 `clampRun` 输出个数保持、任意输出有界、`clampRun_append` 分块拼接、幂等、`l = ONE` 恒等、`l = 0` 全零、零输入保持与全 ≥ `l`/全 ≤ `-l` 流常值化；`proofs/Yue/GraphAbs.lean`（23 条）建模全波整流 `absVal`/`absRun`，证明输出恒非负、值域内输入输出在 `[0, ONE]`/`i32` 界、`absLe (absVal x) ONE ↔ absLe x ONE`、零输入保持、非负/非正语义、对称 `absVal (-x) = absVal x`、幂等、`x ≤ absVal x`/`-x ≤ absVal x`、非负区间单调，以及 `absRun` 输出个数保持、输出全非负、任意输出有界、`absRun_append` 分块拼接、幂等、对称输入流输出相同、零输入流保持、非负输入流恒等与常值流常值化；`proofs/Yue/GraphBias.lean`（25 条）建模直流偏置 `biasAdd`/`biasRun`，证明对任意偏置与输入输出 `[-ONE, ONE]`/`i32` 界、`bias = 0` 值域内恒等、零输入输出偏置、和不越界时等于 `x + bias`、上下满幅饱和、满幅端点精确结果、偏置与样本可交换、削波与偏置对样本/偏置单调不降、`bias = ONE` 对非负输入饱和与 `bias = -ONE` 对非正输入饱和，以及 `biasRun` 输出个数保持、任意输出有界、`biasRun_append` 分块拼接、`bias = 0` 恒等、零输入流输出全 `b` 与常值流常值化；`proofs/Yue/GraphConst.lean`（14 条）建模内部常量源 `constRun c n`，证明输出长度保持、所有输出等于 `c`、`|c| ≤ ONE` 时输出在 `[-ONE, ONE]`/`i32` 界、空流/单步展开/等于 `n` 个 `c` 重复、非空、逐块可拼接 `constRun_append`、以 `0`/`ONE`/`-ONE` 为常量的特例、映射 `f` 得到 `f c` 常值流与长度 1 为单元素；`proofs/Yue/GraphMinMax.lean`（42 条）建模双输入选择 `minVal`/`maxVal` 与逐样本流 `minRun`/`maxRun`，证明 `minVal`/`maxVal` 的交换律、幂等、结合律、左右界（`minVal_le_left`/`minVal_le_right`、`maxVal_ge_left`/`maxVal_ge_right`）、条件式 `minVal_eq_left`/`minVal_eq_right`/`maxVal_eq_left`/`maxVal_eq_right`、格吸收律 `minVal a (maxVal a b) = a`/`maxVal a (minVal a b) = a`、值域内 `minVal_min_one`/`minVal_min_neg_one`/`maxVal_max_neg_one`/`maxVal_max_one`、两路输入有界时输出在 `[-ONE, ONE]` 与 `i32` 界，以及 `minRun`/`maxRun` 的空流、单步展开、交换、幂等、等长配对输出个数保持、任意输出有界与等长前缀逐块拼接；`proofs/Yue/GraphSquare.lean`（23 条）建模单输入平方 `squareStep`/`squareRun`，证明平方非负、平方加偏移非负与 `i64` 界、输出恒非负且恒在 `[-ONE, ONE]`/`i32` 界、关于 0 对称、`0`/`±ONE`/`HALF` 的精确结果，以及 `squareRun` 输出个数保持、任意输出有界且非负、`squareRun_append` 分块拼接、输入流取负结果不变、全零流保持与单样本展开；`proofs/Yue/Resample.lean` 的 `ceilDivR_add_ge`/`outCount_latency_gap` 与 `Yue.ResampleFir` 的调度模型覆盖 FIR 边输出充足性与分块/flush 状态。
- **未证明**：图执行器内存实现的精化（延迟线、`pending` 环形缓冲容量界、跨块 `last` 采样、预分配边界、`u64`/`u128` 溢出、`Fir` 节点环形索引实现、`Biquad` 系数极点稳定性/频响、`OnePole` 的时间常数/频响、`Mul` 的 Rust 逐位精化与图级调度、`Slew` 的 Rust 逐位精化与图级调度、`DcBlock` 的 Rust 逐位精化与图级调度，`DcBlock` 对任意 `0 ≤ r < ONE` 的频响/收敛速度、`Clamp` 的 Rust 逐位精化与图级调度、`Abs` 的 Rust 逐位精化与图级调度、`Bias` 的 Rust 逐位精化与图级调度、`Const` 的 Rust 逐位精化与图级调度、`Min`/`Max` 的 Rust 逐位精化与图级调度、`Square` 的 Rust 逐位精化与图级调度）；整个执行图含重采样边的频响、失真与延迟误差界；真实实时回调时序与性能（`yue-cli --bin yue-callback-bench` 只提供软件节拍的每块耗时 P50/P90/P99/最大值与截止期错失统计，见 `docs/results/BENCH.md`，不是真实音频设备测量，也不是证明）。
- [独立 FIR 研究工程](../../research/resample-error-bound/) 的频带、定宽及流式定理只针对独立重采样器模型，不包含图上的混合、链路累计误差或 PDC 队列。
