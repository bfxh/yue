# FIR 默认边模式评估

评估问题：**是否把 `yue-graph` 异速率边的默认重采样模式从 `ZeroOrderHold`（ZOH）改为 `PolyphaseFir`（FIR）？** 对应路线图 M2 后续项与 [`ADR-0003`](../governance/adr/0003-edge-resample-default-mode.md)（状态 `accepted`，自 2027-01-01 起执行）。

**结论**：已按建议执行——`compile_exec` / `Executor::prepare` 的默认边模式切换为 `PolyphaseFir`，`ZeroOrderHold` 保留为显式选项（`compile_exec_with_resampling(..., ZeroOrderHold)` / `Executor::prepare_with_resampling(..., ZeroOrderHold)`）。以下数据为决策依据。

## 可复现实验

- `crates/yue-conformance/tests/graph_edge_resample_eval.rs`（4 个测试）：
  - `upsample_edge_zoh_images_while_fir_suppresses_them`：`1/1 → 2/1` 边，源信号为 `205/2048` 周期/基准样本的 Q31 正弦，取稳态最后 4096 个目的样本做整数频点 DFT，比较基带（205）与镜像（1843）幅度。
  - `downsample_edge_zoh_aliases_while_fir_attenuates`：`2/1 → 1/1` 边，源信号 `2866/4096` 周期/基准样本（高于目的 Nyquist 0.5），比较折返频点（1230）的幅度。
  - `fir_edge_latency_is_reported_and_zoh_is_zero`：四种典型速率组合的 `total_latency_base`（ZOH 恒为 0）。
  - `same_rate_graphs_are_identical_under_both_modes`：全同速率图在两种模式下逐样本一致。
- `yue-callback-bench`（同一张 7 节点含 44.1 kHz→48 kHz 边的图）`--zoh` 与默认模式对比，见 `docs/results/BENCH.md`。

## 质量：镜像 / 混叠抑制

| 场景 | `ZeroOrderHold` | `PolyphaseFir` |
| --- | --- | --- |
| 2× 上采样（`1/1 → 2/1`）镜像相对基带 | **−16.0 dB**（镜像幅度 42,033,227 vs 基带 265,124,125） | **−93.8 dB**（5,488 vs 268,440,927） |
| 2× 下采样（`2/1 → 1/1`）带外音折返（`2866/4096` → `1230/4096`） | **−0.0 dB**（满幅折返：268,435,456） | 抑制到测量噪声底（2,118 ≈ 相对 ZOH 折返 −102 dB；带外音本身被低通滤除） |

结论：ZOH 保留兼容与零延迟，但镜像/混叠是满幅量级；FIR 在同样的默认设计下把镜像压到 −93.8 dB、把带外音压到 Q31 量化噪声底。

## 延迟与 PDC

`total_latency_base`（48 kHz 基准样本；`Resampler::plan_default` 的 `half_len` 与 `delayDst = ceil(half · up / down)` 换算，见 `docs/specs/GRAPH.md` §3/§4.2）：

| 边（源 → 目的） | `ZeroOrderHold` | `PolyphaseFir` | 时间（48 kHz） | `half_len` |
| --- | --- | --- | --- | --- |
| `1/1 → 2/1`（48k → 96k） | 0 | 16 | 0.333 ms | 16 |
| `2/1 → 1/1`（96k → 48k） | 0 | 16 | 0.333 ms | 32 |
| `147/160 → 1/1`（44.1k → 48k） | 0 | 18 | 0.375 ms | 16 |
| `1/1 → 147/160`（48k → 44.1k） | 0 | 33 | 0.688 ms | 32 |

FIR 延迟由执行器 `total_latency_base` 与边 PDC 补齐统一上报、参与并行路径对齐；同速率边（约分后 `up = down`）不插重采样器，两种模式逐样本一致（`same_rate_graphs_are_identical_under_both_modes`）。

## 内存与计算代价

- 每条异速率边额外预分配系数表 `up · (2·half_len + 1)` 与输入历史 `2·half_len + 1` 个 `i32`，计入 `MAX_WORK_SAMPLES`（16,777,216 样本）预算：`1/1→2/1` 99 样本（396 B）、`2/1→1/1` 130 样本（520 B）、`44.1k→48k` 5,313 样本（≈20.8 KiB）、`48k→44.1k` 9,620 样本（≈37.6 KiB）。
- 同一张含 44.1 kHz→48 kHz 边的 7 节点图，软件节拍回调基准（64 帧块 = 1.333 ms 截止期，37,500 次 `process_block`，见 `docs/results/BENCH.md`）：FIR `p50 ≈ 7.8 µs` / `p99 ≈ 14.8 µs`；ZOH `p50 ≈ 3.3 µs` / `p99 ≈ 5.5 µs`；两者 `deadline_misses = 0`（本机参考值，受机器负载影响）。

## 兼容性影响（若采纳切换）

- 异速率边的输出值会改变（抗混叠后的结果），`total_latency_base` 增加上表数值；同速率图不受影响。
- 0.x 期间 Rust API 可变，但按 `GOVERNANCE.md` 需要 CHANGELOG 明示与一段弃用/并行期；`ResampleMode::ZeroOrderHold` 继续保留为显式选择。
- 依赖默认 ZOH 精确输出的多速率用例已改为显式 `ZeroOrderHold`；新增默认模式回归测试锁定默认值与显式 ZOH 的差异。`graph_executor.rs` 的多速率用例原本即显式传模式，无需改动。

## 未评估 / 边界

- 未评估通带纹波、群延迟、复杂多音信号与感知音质；FIR 默认设计的精确频带证书只覆盖三套已证表（44.1↔48 与 48↔24），本评估的 `2/1`、`1/2` 默认抽头只做了上面的点频测量。
- ZOH 的 −16 dB 与频率有关（镜像在 f→0 附近最强）；下采样「0 dB」同样依赖输入频率落在折返带内。
- 回调耗时是软件节拍基准，不是真实音频设备/实时内核测量。
- 本报告是测量与建议，不是证明；结论不改变 Lean 定理边界（见 `docs/specs/GRAPH.md` §7 与 `docs/proofs/THEOREMS.md`）。