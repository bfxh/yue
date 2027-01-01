# ADR-0003：异速率边默认重采样模式

- 状态：accepted
- 日期：2026-12-30
- 执行日期：2027-01-01
- 决策者：@bfxh
- 相关：[`docs/results/RESAMPLE-EDGE-EVAL.md`](../results/RESAMPLE-EDGE-EVAL.md)、`crates/yue-conformance/tests/graph_edge_resample_eval.rs`

## 背景

在本 ADR 提出时，`yue-graph` 的异速率边默认走 `ZeroOrderHold`（`compile_exec` / `Executor::prepare`，保留 M2 早期行为），`PolyphaseFir` 只能显式启用。ZOH 零延迟、实现简单，但没有抗混叠滤波；路线图把「评估是否把 FIR 设为默认边模式」列为 M2 后续项。现在 FIR 路径、PDC 联动与系数表预算都已就绪，可以基于实测数据做决定。

## 选项

1. **保持 ZOH 默认**：零兼容风险；但任何含异速率边的图默认都会产生满幅级的镜像/混叠（2× 上采样镜像 −16.0 dB，2× 下采样带外音折返 0.0 dB），对「音频后端底座」的默认行为不合理。
2. **切换默认到 `PolyphaseFir`**（建议）：同速率图零成本、逐样本一致；异速率边获得抗混叠质量（2× 上采样镜像 −93.8 dB，下采样带外音压到测量噪声底），代价是每条异速率边增加 16–33 个 48 kHz 基准样本的 PDC 延迟（0.33–0.69 ms，已由 `total_latency_base` 上报）、条数样本级系数表/历史内存，以及回调耗时约 2.4 倍（p50 7.8 µs vs 3.3 µs，仍远低于 1.333 ms 块截止期）。`ResampleMode::ZeroOrderHold` 保留为显式选择。
3. **不改默认，只提供便利构造函数/设置项**（例如给 `Executor` 加 `set_resample_mode`）：不破坏兼容也能用好默认，但默认行为仍会在无提示时产生混叠，等于把正确性推给调用方。

## 决定

选 **2**（已执行）：`compile_exec` / `Executor::prepare` 的默认边模式切到 `PolyphaseFir`，`ZeroOrderHold` 保留为显式模式；CHANGELOG 明示输出与延迟变化，现有默认 ZOH 的多速率测试改为显式 `ZeroOrderHold`。

维护者确认后于 2027-01-01 执行：`compile_exec` / `Executor::prepare` 默认改为 `PolyphaseFir`，新增 `default_edge_mode_is_polyphase_fir_and_zoh_stays_explicit` 回归测试锁定默认模式与显式 ZOH 的编译结果/延迟差异；同速率图两种模式仍逐样本一致。

## 后果

- 正面：默认行为对异速率边不再产生满幅镜像/混叠；同速率图零影响；延迟由已有的 PDC/`total_latency_base` 机制上报。
- 负面：异速率边输出值与 `total_latency_base` 相对旧默认改变；每条异速率边多出系数表/历史内存与约 2.4 倍回调计算量（本机 64 帧块 p99 14.8 µs）；`2/1`、`1/2` 默认抽头没有精确连续频带证书，只有点频测量。
- 已同步修改的文档/测试：`docs/specs/GRAPH.md`（默认模式说明）、`docs/specs/RESAMPLE.md`、`docs/positioning/SCOPE.md`、`docs/results/NEGATIVE.md`、`docs/results/RESAMPLE-EDGE-EVAL.md`、`README.md`、`CHANGELOG.md`，以及 `exec.rs` 中依赖默认 ZOH 的多速率用例（改为显式 `ZeroOrderHold`）；Lean 定理边界不变（不涉及模式语义的整数模型）。

## 兼容性

输出语义（异速率边样本值）与 `total_latency_base` 行为改变，0.x 期间允许但必须写 CHANGELOG 并保留 `ZeroOrderHold` 显式路径一个周期以上；数据契约（Q31 布局、C ABI、清单格式）不变。