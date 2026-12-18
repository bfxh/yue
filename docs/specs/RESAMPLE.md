# `yue-resample` 规范（多相 FIR 有理速率重采样）

状态：独立 crate 已实现，并已通过 `ResampleMode::PolyphaseFir` 接入 `yue-graph::Executor` 的异速率边重采样与 PDC（默认 `ZeroOrderHold` 保留向后兼容）。图侧语义见 `docs/specs/GRAPH.md`。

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
- 公开预检接口：`Resampler::plan_default(up, down)` 校验并返回约分后的 `(up, down, half_len)`，
  `Resampler::default_work_samples(up, down)` 返回默认配置下系数表与环形历史合计占用的 `i32`
  样本数；两者都不分配系数表，供图执行器在分配前做资源记账。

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

`crates/yue-resample/src/lib.rs` 16 个单元测试：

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
- 脉冲响应有限且不越界；
- `plan_default` / `default_work_samples` 与 `new` 的约分比例、默认抽头数和分配合计一致；
- 最大抽头 128 与最大相位 2048 系数表仍归一化到 `ONE`；
- 极端系数全部取 `ONE` 边界时累加/舍入/削波不溢出 `i128` 并饱和到合法 `i32` 范围；
- 最大抽头 DC 增益仍为 `ONE`。

`crates/yue-conformance/tests/resample_stream.rs`（2 个测试）：固定种子随机化测试遍历 `up,down ∈ 1..=6`
全部 36 组比例，随机抽头数、随机 Q31 输入和随机分块，验证分块输出与整块输出逐样本一致，
且总样本数等于 `ceil(len*up/down)`；另以独立 `readyCount` 公式核对运行中每次 `process_into` 的输出数与分块无关性。

这些测试证明的是具体样本的数值行为与流式一致性，**不是**频响、混叠抑制或群延迟的解析误差界。

## 6. Lean 证明与边界

`proofs/Yue/Resample.lean` 12 条定理（`phaseAt` / `centerAt` / `outCount` 的自然数模型）：

- 相位 `< up`、相位零点、中心零点、`center*up + phase = n*down` 分解；
- 中心随输出序号单调；
- 相位以 `up` 为周期、中心每 `up` 个输出前进 `down`；
- 总输出数 `outCount` 的零点、单调性、`down=1` 时等于 `len*up`；
- `ceilDivR_add_ge`：`ceil((a+b)/d) ≤ ceil(a/d) + ceil(b/d)`；
- `outCount_latency_gap`：`outCount len ≤ outCount (len-half) + latencyOut half`（其中
  `latencyOut half = ceil(half*up/down)`，是图侧 FIR 边延迟取整时“已产出输出足够消费”的整数依据）。

`proofs/Yue/ResampleFir.lean` 21 条定理（`Int`/`Nat` 数值界与调度模型）：

- 257 抽头极值 `firMaxAbs` 严格小于 `2^127`，加四舍五入偏移后仍落在 `i128` 范围；
- 任意等长点积与 FIR 累加的绝对值不超过 `firMaxAbs`，累加值及加偏移后的整数可用 `i128` 表示；
- 削波输出恒在 `[-ONE, ONE]` 且落在 `i32` 范围；归一化系数对合法常值输入输出恒等；
- 定义 `readyCount up down half len = outCount up down (len - half)`，证明中心可用当且仅当输出序号小于 `readyCount`、`readyCount` 对长度单调、flush 后达到 `outCount`、分块输出数可加且处理分块保持下一输出序号状态。

**未证明**：Blackman 窗 sinc 系数的频响/阻带衰减/通带纹波界、混叠抑制界、群延迟与相位线性度、
量化误差界、Rust 环形缓冲索引与逐位精化、`Resampler` 具体实现与上述整数调度/位宽模型的精化、
跨平台浮点系数位级一致性、实时回调耗时/分配。连续声学与感知音质不在证明范围。

## 7. 与图执行器的关系

`yue-graph::Executor` 通过 `compile_exec_with_resampling` / `Executor::prepare_with_resampling`
的 `ResampleMode::PolyphaseFir` 使用本 crate：

1. 每条异速率边独立构造 `Resampler`，比例 `up/down = dst_rate/src_rate`（约分），
   同速率边不插重采样器；比例/系数表超限返回 `ExecError::Resample`。
2. 因果前瞻 `half` 个源样本换算到目的域为 `delayDst = ceil(half * dst_rate/src_rate)`
   个目的样本，计入该边到达时刻与 PDC 补齐；执行时目的全局样本 `k` 取流输出
   `y[k - delayDst]`（`k < delayDst` 为 0），再过 PDC 延迟线。
3. 源节点每块输出按顺序送入边的 `Resampler::process_into`；新产出先进入预分配的
   `pending` 环形队列，再按目的块消费。`fresh` 与 `pending` 容量在 `prepare_with_resampling`
   一次分配，`process_block` 不堆分配。
4. 预检错误仍不推进执行器状态；FIR 配置错误在 `compile_exec_with_resampling` /
   `prepare_with_resampling` 阶段返回。
5. 每条 FIR 边的 `Resampler` 系数表与环形历史都计入 `Executor` 的 `MAX_WORK_SAMPLES` 预算；
   编译期使用 `plan_default` 不分配系数表，`prepare_with_resampling` 在构造前用
   `default_work_samples` 记账，超限返回 `ExecError::ResourceLimit`。

未改变默认 `compile_exec` / `Executor::prepare` 的零阶保持输出。
