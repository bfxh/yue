# 混音语义

## 输入

一条贡献：

```
Contribution {
  id: u32,          // 稳定身份，决定累加顺序
  gain: i32,        // Q31 增益
  samples: &[i32],  // Q31 样本
}
```

## 算法（逐样本、逐贡献）

1. 取所有贡献，按 `id` **升序**排序（不是插入顺序、不是线程完成顺序）。
2. 对每个贡献、每个样本：
   ```
   acc[t] += ((x * gain) + 2^29) >> 30
   ```
   `acc` 是 `i64` 数组，长度 = 输出长度；贡献样本不够时按静音补齐。
3. 输出前逐样本 `clamp(-ONE, ONE)` 并写回 `i32`。

## 为什么是 `i64`

每条贡献的 `samples` 和 `gain` 都在 `[-ONE, ONE]` 内（`Q31` 的构造/校验保证）：

- 中间积 `|x * g| ≤ ONE^2 = 2^60`，加 `2^29` 后仍远小于 `i64::MAX ≈ 2^63`；
- 算术右移 30 位后，单路增益项的绝对值 ≤ `ONE = 2^30`；
- 64 路累加的上界是 `64 * ONE = 2^36`，距 `i64` 两端都有巨大余量（`Yue.Acc` 的 `rawGain_bounds`、`sumQ_fits_64`、`sumQ_in_i64` 与 `mix_i64_headroom`）。

设计上限是 **64 路**；超过 64 路时，先分组预混或改用 `i128`，不能直接堆到同一个 `acc`。

这个数字是**契约**，不是建议。`mix`/`mix_slice` 现在也通过 `try_mix`/`try_mix_slice`
校验路数（≤64）、id 唯一（允许乱序，内部按 id 排序）、增益/样本在 `[-ONE, ONE]`，并限制
离线输出长度 `len ≤ MAX_MIX_SAMPLES = 16_777_216`；非法输入、超长或分配失败时 `try_*` 返回
对应 `MixError`（`TooLarge`/`AllocationFailed`/原有校验变体），`mix`/`mix_slice` 返回空向量
而不 panic。`mix_into`/`mix_slice_into` 仍零堆分配并保持原校验与错误语义。`yue-graph` 的
`compile`/`compile_exec` 在编译图时拒绝超过 64 路的扇入（`GraphError::TooManyInputs` /
`ExecError::TooManyInputs`）。

## 确定性

- 顺序由 `id` 唯一决定；相同 `id` 的贡献是调用方错误（应在图编译期拒绝；`mix_into` 运行时也会返回 `IdsNotStrictlyIncreasing`）。
- 整数运算无平台差异；没有 FMA、没有浮点重排。
- 分段渲染：`mix_slice(contribs, start, len)` 必须与整段渲染的对应区间逐样本相等。随机化测试 `mix_determinism.rs` 覆盖 200 组 × 乱序/分段组合。

## 削波

饱和发生在**输出出口**，不在中间累加。中间累加保留 `i64` 原始值，出口一次 `clamp`。这样多路相消（一路正、一路负）不会因为中途饱和而失真。

代价：超过 64 路时 `i64` 可能溢出。约束见上。

## 分配与实时性（重要）

离线/分段 API：

- `mix()` / `mix_slice()` 返回 `Vec<i32>`，内部还会为排序分配 `Vec<usize>`；输出长度受
`MAX_MIX_SAMPLES` 限制，分配使用 `try_reserve_exact`。它们**不是**硬实时接口，不能放在音频回调里。

零堆分配 API（当前已实现，位于 `yue-mix`）：

```
fn mix_into(contribs: &[Contribution<'_>], out: &mut [i32]) -> Result<(), MixError>
fn mix_slice_into(contribs: &[Contribution<'_>], start: usize, out: &mut [i32]) -> Result<(), MixError>
```

调用方提供输出缓冲区；要求 `contribs` 已按 `id` **严格升序**（排序顺序在图编译期固定），不排序、不分配。写入前完整校验：路数 ≤ `MAX_VOICES`（64）、`id` 严格递增、`gain`/`samples` 都在 `[-ONE, ONE]`，失败时返回 `MixError` 且不改动 `out`。校验通过后逐样本按 `id` 升序用 `i64` 累加并在出口饱和，数值与 `mix`/`mix_slice` 对应区间逐样本一致。M2 图执行器（`yue-graph::Executor`）已直接调用 `mix_into`，输入槽位 `id` 为 `0,1,...`。

注意：每次调用都会扫描输入做范围校验（这是 `i64` 不溢出的前提）；若调用方已在图编译期保证契约，开销只是线性扫描，不涉及分配。

## 与 Lean 模型的关系

`proofs/Yue/Mix.lean` 证明：

- `mix_two_bounds`：两路有界样本之和的界是 `2*ONE`。
- `mix_three_bounds`：三路之和的界是 `3*ONE`。
- `satAdd_bounds`：饱和加法输出恒在 `[-ONE, ONE]`。
- `satAdd_comm`：饱和加法可交换。
- `busSum_bounds`：任意长度列表经 `satAdd` 折叠后仍在范围内。

`proofs/Yue/Acc.lean` 补实际 `i64` 累加器、出口输出界与 `mix_into` 的纯函数校验/写入模型（34 条）：`rawGain_bounds` 与 `gainQ_eq_raw` 说明合法输入范围内 `gainQ` 等于未削波商 `(a*g + 2^29) / 2^30`（对应 Rust 算术右移）；`sumQ_bounds`/`sumQ_fits_64`/`sumQ_in_i64`/`mix_i64_headroom` 说明最多 64 路贡献时累加器绝对值不超过 `64 * ONE = 2^36`，严格落在 `i64` 两端范围内；`gainTermAt_bounds`/`mixAccAt_fits_64`/`mixAccAt_in_i64`/`mixOutAt_bounds` 把同一界落到逐槽位置并证明出口一次 `clip` 后输出恒在 `[-ONE, ONE]`；`Contrib`/`MixError`/`validateFrom`/`validateM` 与 `validateFrom_none_iff`/`validateM_none_iff`/`validateM_too_many`/`validateFrom_*_error` 建模路数上限优先与逐条 `id → gain → samples` 短路；`writeSlots`/`mixIntoModel` 与 `writeSlots_*`/`mixIntoModel_*` 建模校验失败时不产生输出、成功时输出长度保持且第 `t` 槽等于 `mixOutAt cs t`。

Lean 的 `Yue.Mix` 模型是"逐路饱和相加"（每加一路就钳一次），Rust 实现是"全部 `i64` 累加后钳一次"。两者**不是**同一个函数：前者用于证明"最终输出有界"的弱不变量，后者用于保真。`Yue.Acc` 的 `mixOutAt`/`mixIntoModel` 已在整数列表模型上补"先累加、出口一次 `clip`"与校验/写入语义，但仍不建模 Rust `i64` 溢出语义、`Vec`/切片/`usize`/`u32`、排序分配、原地别名或逐位精化。这个差异在 [`../proofs/THEOREMS.md`](../proofs/THEOREMS.md) 的"模型与实现差异"一节明确列出，不假装是精化关系。
