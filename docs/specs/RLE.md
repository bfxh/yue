# RLE 与 `YRL1` 线格式

## 范围

`yue-codec` 提供确定性的 16-bit 采样游程编码：同一游程按 65535 截断拆分，字节流固定为 `YRL1` 容器。它只消除连续重复样本，不是通用压缩器，也不做熵编码。

## 线格式

小端（little-endian）：

```
偏移  长度  字段
0     4     魔数 "YRL1"（ASCII 89,82,76,49）
4     4     count：展开后的 i16 样本总数（u32）
8     4*n   n 条记录，每条：
              run（u16，1..=65535）
              value（i16）
```

- 记录必须恰好 4 字节；尾部不足 4 字节或任意 1–3 字节残片均拒绝。
- `run == 0` 拒绝。
- 所有记录展开后的样本数必须等于头部 `count`；不等时拒绝。
- 单条记录的元素值按 `i16` 双补码小端写入；值域与音频点语义无关。

## 编码规则

- 贪心取最长相同前缀；单条游程最多 `u16::MAX = 65535`。
- 更长的同值段拆为若干条记录：先写若干个 `65535`，余量写为最后一条。
- 结果确定：同一输入总是产生同一字节流；不依赖平台字节序或浮点。

## 解码规则

`decode_rle` 严格按以下顺序校验，且在任何按 `count` 的分配之前做上限检查：

1. 长度 `< 8` 或魔数不是 `YRL1` → `CodecError::BadMagic`。
2. 记录区长度 `(len - 8) % 4 != 0` → `CodecError::BadLength`（拒绝 1–3 字节残尾）。
3. 头部 `count > (记录区字节数 / 4) * 65535` → `CodecError::BadLength`；不按不可信头部预分配。
4. 逐条检查 `run != 0` 并累加游程总数（`usize` 溢出 → `CodecError::BadLength`）。
5. 累加总数与头部 `count` 不一致 → `CodecError::BadLength`。
6. 展开总数超过 `MAX_RLE_SAMPLES = 16_777_216`（16M 个 `i16`，32 MiB）→ `CodecError::TooLarge`；
   该检查在结构校验之后、分配之前，畸形输入仍优先返回 `BadMagic`/`BadLength`。
7. 通过全部结构校验与资源上限后，按实际总量 `try_reserve_exact(count)`；分配失败 → `CodecError::OutOfMemory`。
8. 展开并返回值序列。

`decode_rle(encode_rle(xs)) == xs` 对任意 `i16` 序列成立（`count` 需能装入 `u32`，且分配成功；这是实现容量上限）。

## Lean 模型（`proofs/Yue/Rle.lean`，33 条）

- 值序列层：`spanEq` 剩余不增长与还原恒等式，`expand (runs xs) = xs`（列表级往返）；`expand_append`、`replicate_add_eq`。
- 65535 拆分：`splitRun` 按任意正上限拆分单条游程并保持展开；`splitRuns` 对游程列表逐条拆分并保持展开与原值；拆分出的每段满足 `0 < 长度 ≤ 上限`；`65535` 特例仍还原原序列。
- `YRL1` 字节层（`Option` 模型）：4 字节魔数 + 4 字节 count 小端 + 每条 4 字节记录；`recordBytes_length`（单条恒为 4 字节）、`recordsBytes_length`（`4 * 记录数`）、`decodeRecords_recordsBytes`（合法记录列表编码再解码逐项还原）、`yrl1Bytes_length`（`8 + 4 * 记录数`）、`decodeYrl1_yrl1Bytes`（完整字节流往返，且 count 与展开总数一致）。
- 错误变体与拒绝顺序（`Yrl1Error = badMagic | badLength`，对应 Rust `CodecError::BadMagic`/`CodecError::BadLength`）：
  - `decodeRecordsE_recordsBytes`/`decodeRecordsE_recordsBytes_append`：合法记录前缀不改变尾字节的错误/结果。
  - `decodeRecordsE_trailing_one`/`two`/`three`、`decodeYrl1E_recordsBytes_trailing_one`：1–3 字节残尾返回 `badLength`。
  - `decodeRecordsE_zero_run`、`decodeRecordsE_recordsBytes_append_zero_run`、`decodeYrl1E_zero_run_in_body`：记录层或完整 `YRL1` 流出现零游程返回 `badLength`。
  - `decodeYrl1E_short`、`decodeYrl1E_bad_magic_first`、`decodeYrl1E_bad_magic_second`：短输入（`< 8` 字节）或魔数首/次字节错误返回 `badMagic`。
  - `totalSamples_le_length_mul`、`decodeYrl1E_count_over_max`：合法游程展开总数不超过 `记录数 * 65535`；头部 `count` 超过该上限返回 `badLength`。
  - `decodeYrl1E_count_mismatch`：记录合法但头部 `count` 与展开总数不一致返回 `badLength`。
  - `decodeYrl1E_yrl1Bytes`：合法记录且 `totalSamples < 2^32` 时完整解码返回 `ok rs`。
- 模型假设：记录中的 `run` 为正且 `< 65536`，`value < 65536`（对应无符号化后的 16 位位模式），`totalSamples < 2^32`；字节值按 `Nat` 建模（`fromLE` 内按 256 取模），未单独证明输入字节都在 `0..256`。

## 测试覆盖

- `yue-codec` 单元测试：随机往返、全等长游程、空/单样本、坏魔数/计数不符、零游程拒绝、尾随残字节拒绝、65535 边界拆分的字节布局与头部小端 count；不可信头部 count 不分配（空记录 `u32::MAX`、超上限 `65536`、总数不符）；131070 最大合法双游程往返；新增 `rle_rejects_untrusted_count_without_allocating` 与 `rle_accepts_exact_maximum_and_multiple_runs`。
- `yue-conformance/tests/codec_roundtrip.rs`：500 组随机游程往返；`65534/65535/65536/131070/131071` 长游程的精确记录数、单条上限、展开总数与尾随字节拒绝；对抗性头部/记录（坏魔数、0..7 短输入、`u32::MAX` count、零游程、1..3 残尾与 131070 最大合法双游程）。

## 未证明的边界

- Rust 的 `i16` 双补码位模式到 Lean `Nat` 值域的映射、`usize`/`u32` 宽度与 `xs.len() as u32` 截断、`Vec` 分配与切片实现。
- `try_reserve_exact` 的实际分配失败与 `CodecError::OutOfMemory` 映射（Lean 的 `decodeYrl1E` 只区分 `badMagic`/`badLength`，不建模分配器）。
- Lean 中 `decodeYrl1E` 的 `Nat` 累加是无界的，未建模 Rust `usize` 累加溢出；Rust 在溢出时同样返回 `BadLength`，由实现测试覆盖。
- 编码器对真实 `runs` 结果生成记录的逐位精化；Lean 证明的是整数/列表模型上的性质，不是 Rust 代码已被证明正确。
- 压缩率或运行时间上界；Lean `decodeYrl1E` 未建模 Rust 侧的 `MAX_RLE_SAMPLES` 资源上限与 `CodecError::TooLarge`（Rust 实现在结构校验后、分配前拒绝）。