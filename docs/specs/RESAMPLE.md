# `yue-resample` 规范（多相 FIR 有理速率重采样）

状态：独立 crate 已实现；**尚未接入** `yue-graph::Executor` 的边重采样与 PDC。图执行器目前仍使用确定性零阶保持。

## 1. 比例与时间轴

`Resampler` 的比例 `up/down` 表示**输出样本数 / 输入样本数**（输出/输入采样率）：

- 构造时用 `gcd` 约分；`up = 0` 或 `down = 0` 返回 `ZeroRatio`。
- 输出样本 `n` 对应的连续输入时间为 `n * down / up`，拆成
  `q = floor(n*down/up)`、`r = (n*down) mod up`（相位 `r ∈ [0, up)`）。
- 滤波中心在 `q + r/up`，输入抽头范围是 `q - half_len ..= q + half_len`，共 `2*half_len + 1` 个抽头。
- 因此因果前瞻为 `half_len` 个输入样本（`latency_input_samples()`）；这不是 0 延迟重采样器。
- 限制：约分后 `up ≤ MAX_PHASES = 2048`；`1 ≤ half_len ≤ MAX_HALF_LEN = 128`；
  系数表 `up * (2*half_len+1) ≤ MAX_COEFFICIENTS = 1,048,576`。
- 默认 `half_len = min(128, 16 * max(1, ceil(down/up)))`：下采样倍数越大，抽头越多以维持阻带；
  当 `down/up > 8` 时默认值被 128 封顶，阻带质量可能不足，调用方可显式指定 `with_half_len`（上限同样 128）。

## 2. 系数设计（确定性、离线构造）

对每个相位 `r = 0..up-1`，令 `frac = r/up`，对 `m = -half_len ..= half_len`：

- 截止频率：`fc = 0.5 * min(1, up/down)`（以输入采样率为单位的周期/样本）。
- 原型：`h(x) = 2*fc * sinc(2*fc*x)`，其中 `x = m - frac`，`sinc(z) = sin(pi*z)/(pi*z)`。
- 窗：Blackman 窗 `w(t) = 0.42 + 0.5*cos(pi*t) + 0.08*cos(2*pi*t)`，`t = x / (half_len + 1)`，
  且 `|t| >= 1` 时取 0。
- 量化：`raw = h(x) * w(t)` 量化到 Q31（`ONE = 2^30`，先四舍五入并夹到 `[-ONE, ONE]`）。
- 归一化：把中心抽头（`m = 0`）加上 `ONE - 相位系数和`，使每个相位的 Q31 系数和**恰好**为 `ONE`，
  所以稳态 DC 增益严格为 1（不依赖浮点近似）。
- 三角函数的确定性：构造时不调用平台 libm 的 `sin`/`cos`，而是用固定泰勒级数的
  `sin_pi(x)`（只使用 IEEE-754 基本四则运算与 `floor`/`round`）。这样系数生成不依赖平台数学库；
  但跨平台的 IEEE-754 严格一致性没有 Lean 证明，只作为实现约定记录在此。
- 构造阶段会分配系数表 `Vec<i32>` 和环形历史 `Vec<i32>`；`process_into` / `flush_into` 不分配。

## 3. 流式执行与缓冲语义

- 环形输入历史长度固定为 `taps = 2*half_len+1`，保存最近 `taps` 个输入样本。
- 输出 `n` 可计算的条件是 `q + half_len < in_count`（所有抽头都已到达，或超出输入起点按 0 处理）。
- 若送入 `input_len` 个输入后总输入数为 `C`，可确定的总输出数为
  `ceil(max(0, C - half_len) * up / down)`；`output_capacity` 返回本次块将新增的输出数。
- `process_into(input, out)`：
  1. 若已 flush 且 `input` 非空 → `AlreadyFlushed`；
  2. 预检每个输入样本是否在 `[-ONE, ONE]`（越界返回 `InputOutOfRange { index }`）；
  3. 预检 `out.len() >= output_capacity(input.len())`（不足返回 `OutputTooSmall { needed, got }`）；
  4. 全部预检通过后才推进状态；逐样本写入环形历史，并在条件满足时产出输出。
  任何错误都不修改 `ring`、`in_count`、`next_out` 或 `flushed`。
- `flush_into(out)`：补 `half_len` 个零输入抽头，排空剩余输出；总输出数恰好为
  `ceil(L * up / down)`（`L` 为 flush 前输入数）。重复调用返回 `Ok(0)`；flush 后 `process_into`
  非空输入返回 `AlreadyFlushed`。缓冲不足时同样在修改状态前报错。
- `reset()`：清空环形历史与计数、清除 flush 标记，保留系数表，热路径无分配。
- 累加：Q31 样本 × Q31 系数使用 `i128` 累加（避免多抽头超出 `i64`），出口按
  `(acc + 2^29) >> 30` 舍入并饱和到 `[-ONE, ONE]`。这里与 `yue-mix` 的 `i64` 累加约定不同：
  重采样单输出抽头数最多 257，使用 `i128` 是为了不依赖更紧的系数上界假设。

## 4. 错误类型

`ResampleError`：`ZeroRatio`、`RatioTooLarge { up, down }`、`InvalidHalfLen(usize)`、
`CoefficientsTooLarge { count }`、`InputOutOfRange { index }`、`OutputTooSmall { needed, got }`、
`AlreadyFlushed`、`PositionOverflow`，均实现 `Display` 与 `std::error::Error`。

## 5. 测试覆盖

`crates/yue-resample/src/lib.rs` 12 个单元测试：

- 比例校验/约分、`48000/44100 -> 160/147`、默认抽头与前瞻；
- 各相位 Q31 系数和恰好为 `ONE`，零相位系数关于中心对称；
- 稳态 DC 增益严格为 `ONE`；
- 多种比例的 flush 输出数恰好 `ceil(L*up/down)`、重复 flush、flush 后拒绝输入；
- 多种比例与不等长分块下，整块处理与分块+flush 逐样本一致；
- 输入越界/输出不足/flush 缓冲不足的错误不修改状态；
- `reset` 后重跑结果逐样本一致；
- 输入短于前瞻时不产出，达到前瞻后立即产出；
- 1/2 下采样对输入 Nyquist 交替音（0.5 cycle/input）的峰值抑制到 `< ONE/100`；
- 2x 上采样低频正弦的峰值/RMS 保持在合理范围；
- 脉冲响应有限且不越界。

`crates/yue-conformance/tests/resample_stream.rs`：固定种子随机化测试，遍历 `up,down ∈ 1..=6`
全部 36 组比例，随机抽头数、随机 Q31 输入和随机分块，验证分块输出与整块输出逐样本一致，
且总样本数等于 `ceil(len*up/down)`。

这些测试证明的是具体样本的数值行为与流式一致性，**不是**频响、混叠抑制或群延迟的解析误差界。

## 6. Lean 证明与边界

`proofs/Yue/Resample.lean` 10 条定理（`phaseAt` / `centerAt` / `outCount` 的自然数模型）：

- 相位 `< up`、相位零点、中心零点、`center*up + phase = n*down` 分解；
- 中心随输出序号单调；
- 相位以 `up` 为周期、中心每 `up` 个输出前进 `down`；
- 总输出数 `outCount` 的零点、单调性、`down=1` 时等于 `len*up`。

**未证明**：Blackman 窗 sinc 系数的频响/阻带衰减/通带纹波界、混叠抑制界、群延迟与相位线性度、
量化误差界、`i128` 累加无溢出、环形缓冲索引与逐样本精化、`process_into`/`flush_into` 的状态机精化、
跨平台浮点系数位级一致性、实时回调耗时/分配。连续声学与感知音质不在证明范围。

## 7. 与图执行器的关系（下一步）

当前 `yue-graph::Executor` 的边重采样仍是零阶保持（见 `docs/specs/GRAPH.md`）。
接入 `yue-resample` 需要额外解决两件事，尚未完成：

1. 因果前瞻 `half_len` 个源样本要计入节点/边的 PDC 延迟；
2. 块执行器要按源节点块增量驱动流式重采样器，并预分配每条边的输出/历史缓冲，
   保持 `process_block` 热路径零分配与既有数值对拍测试。

在接入完成前，`yue-resample` 是可独立使用的离线/流式重采样 crate，不改变图执行器的现有输出。
