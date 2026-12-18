# 固定帧长编码接口与 PCM16 参考帧容器（M3 接口层）

本文规定 `yue-codec` 的 `frame` 模块：面向 Opus 级帧编码器的统一接口，以及一个不压缩、可逐字节验证的 PCM16 参考实现。它解决的是“逐帧调用、序号、丢包补偿、畸形包隔离”的接口契约，不是 Opus 编解码器本身。

## 1. 定位与边界

**做：**

- `FrameConfig`：采样率、声道数、每声道每帧样本数；提供 `opus_class` 预设（Opus 类采样率集合与 2.5/5/10/20/40/60 ms 时长）。
- `FrameEncoder` / `FrameDecoder`：与具体压缩格式无关的固定帧长编解码接口。
- `PcmFrameEncoder` / `PcmFrameDecoder`：未压缩 PCM16 参考实现，带魔数、版本、序号、载荷长度与 CRC32。
- 严格的错误预检：编码/解码/补偿失败时不修改调用方输出缓冲、不推进内部序号。

**不做：**

- 不实现 Opus 位流，也不声称与 Opus 互通；后续 Opus 适配器只能作为该接口的实现。
- 不实现有损压缩、心理声学模型、VBR、抖动缓冲、重传或自适应码率。
- 不把 CRC32 当密码学完整性：可被篡改者重算；防篡改请使用 `yue-bank` 的 SHA-256 对象寻址与 HMAC 清单签名。
- 参考实现的“丢包补偿”只是补静音，不评估听感或连续性质量。

## 2. 配置

`FrameConfig { sample_rate: u32, channels: u8, samples_per_channel: u16 }`。

合法范围：

- `1 ≤ sample_rate ≤ 192000`；
- `channels` 为 1 或 2；
- `1 ≤ samples_per_channel ≤ 5760`（`MAX_FRAME_SAMPLES`，覆盖 48 kHz 的 120 ms）。

`FrameConfig::opus_class(sample_rate, channels, duration_us)` 只接受：

- 采样率：`8000, 12000, 16000, 24000, 48000`；
- 帧时长（微秒）：`2500, 5000, 10000, 20000, 40000, 60000`；
- 换算 `samples_per_channel = sample_rate * duration_us / 1_000_000`（必须整除；上述组合均整除，例如 48 kHz / 20 ms → 960）。

派生量：`sample_count = channels * samples_per_channel`，`payload_bytes = sample_count * 2`。

## 3. 参考线格式

所有多字节整数为小端。固定头部 26 字节：

| 偏移 | 长度 | 字段 | 取值 / 语义 |
| --- | --- | --- | --- |
| 0 | 4 | magic | ASCII `YFR1` |
| 4 | 1 | version | `1` |
| 5 | 1 | format | `1` = PCM16LE（每样本 `i16`） |
| 6 | 1 | channels | 1 或 2，与配置一致 |
| 7 | 1 | reserved | 必须为 `0` |
| 8 | 4 | sample_rate | `u32` 小端，与配置一致 |
| 12 | 2 | samples_per_channel | `u16` 小端，与配置一致 |
| 14 | 4 | frame_index | `u32` 小端，逐帧加 1，`u32::MAX` 后回绕到 0 |
| 18 | 4 | payload_len | `u32` 小端，必须等于 `payload_bytes` |
| 22 | 4 | crc32 | 对字节 `0..22` 与载荷拼接后的 CRC32 |
| 26 | `payload_len` | payload | 交错 `i16` 小端样本，长度必须恰为 `sample_count * 2` |

数据包总长必须**恰好**为 `26 + payload_len`：短了报 `Truncated`，长了报 `TrailingBytes`。

CRC32 参数：IEEE 802.3 / ISO-HDLC，反射多项式 `0xEDB88320`，初值 `0xFFFFFFFF`，输出异或 `0xFFFFFFFF`；校验向量 `"123456789" → 0xCBF43926`。

## 4. 接口与语义

```rust
pub trait FrameEncoder {
    fn config(&self) -> FrameConfig;
    fn encode_into(&mut self, pcm: &[i16], out: &mut Vec<u8>) -> Result<FrameInfo, FrameError>;
    fn reset(&mut self);
}

pub trait FrameDecoder {
    fn config(&self) -> FrameConfig;
    fn decode_into(&mut self, packet: &[u8], out: &mut Vec<i16>) -> Result<FrameInfo, FrameError>;
    fn conceal_into(&mut self, out: &mut Vec<i16>) -> Result<FrameInfo, FrameError>;
    fn reset(&mut self);
}
```

`FrameInfo { frame_index: u32, payload_bytes: u32, concealed: bool }`。

约定：

- `encode_into` / `decode_into` 都**追加**到调用方缓冲，不清空原内容。
- 编码前检查 `pcm.len() == sample_count`；不匹配返回 `WrongFrameSize`，此时 `out` 不变、`next_index` 不变。
- 成功编码后 `next_index = next_index.wrapping_add(1)`；`reset()` 把 `next_index` 归零。
- 参考解码器期待 `frame_index` 严格等于 `expected_index`，否则返回 `OutOfOrder { expected, got }` 且不写 `out`、不推进序号；`reset()` 把 `expected_index` 归零。
- 丢包时调用方必须为丢失的帧调用 `conceal_into`：追加一帧全零样本，返回 `concealed = true, payload_bytes = 0`，并把期待序号加一（回绕规则同上）。这样发送端下一包序号仍能连续通过校验。
- 所有头部字段、长度、序号与 CRC 都在写 `out` 前完成校验；任何错误都不污染输出缓冲。
- `PcmFrameEncoder::with_start_index` / `PcmFrameDecoder::with_start_index` 用于片段续传或从任意序号起步；两端起始序号必须一致。

## 5. 错误模型

`FrameError`：

- `UnsupportedConfig` — 配置越界或 `opus_class` 组合不在允许集合。
- `WrongFrameSize { expected, got }` — 编码输入样本数不等于 `sample_count`。
- `Truncated { expected, got }` — 短于 26 字节头部，或短于头部加声明载荷。
- `BadMagic` / `BadVersion(u8)` / `BadFormat(u8)` / `BadReserved(u8)` — 容器头不支持。
- `ConfigMismatch` — 头内采样率/声道数/每帧样本数与解码器配置不一致。
- `PayloadSize { expected, got }` — 头内 `payload_len` 与配置计算值不一致。
- `TrailingBytes { expected, got }` — 载荷后有多余字节。
- `BadCrc { expected, got }` — CRC32 不匹配。
- `OutOfOrder { expected, got }` — 序号不连续（未按丢失帧数调用 `conceal_into`）。
- `Backend { stage, code }` — 有损后端适配层报告失败（`stage` 为 `Encode`/`Decode`/`Conceal`，`code` 由后端定义）；详见 `docs/specs/ADAPTER.md`。

## 6. 形式化关系

Lean 模块 `proofs/Yue/Frame.lean`（4 条定理）：

- `splitFuel_flatten`：容量 `cap > 0`、燃料不小于列表长度时，按 `cap` 切块再 `flatten` 还原原列表。
- `splitFrames_flatten`：`splitFrames cap xs` 拼接后等于 `xs`（固定帧长分包/合包的列表模型）。
- `nextIndex_step`：`i < 2^32 - 1` 时，下一序号 `(i+1) % 2^32 = i+1`（不提前回绕）。
- `nextIndex_wraps`：最大序号 `2^32 - 1` 的下一序号为 0。

另有 `proofs/Yue/FrameWire.lean`（26 条定理）：复用 `Yue.Wire` 的 `fromLE`/`takeN`/`dropN`，建立 `YFR1` 头部宽度和 26、配置匹配判定、载荷长度 `channels * samples_per_channel * 2`，并按 Rust `parse_packet` / `decode_into` 的顺序证明截断头（26）→魔数 `YFR1`→版本=1→格式=1→保留=0→配置匹配→载荷长度→总长度截断/尾随→抽象 CRC（前缀 22 字节 + 载荷）→序号匹配的严格短路优先级、全条件成功，以及解析/解码成功必然满足各前置条件（`parseYfr1_ok_*`、`decodeYfr1_ok_frame_index`、`decodeYfr1_ok_parse`）。抽象 `crc head payload` 可由 `Yue.Crc32.crc32Parts` 实例化（`crc32Parts_eq_crc32_append`）。

`proofs/Yue/Crc32.lean`（29 条）显式建模 IEEE 802.3 CRC32 递推（多项式 `0xEDB88320`、初值/输出异或 `0xFFFFFFFF`），证明空串、`"123456789" → 0xCBF43926`、状态界与拼接、异或线性及任意非空字节表单比特翻转检出；`proofs/Yue/FrameConfig.lean`（15 条）建模 `validate` 的采样率/声道/每声道样本边界、总样本 ≤ 11520 与载荷 ≤ 23040；`proofs/Yue/FrameState.lean`（25 条）建模 YFR1 解码与编码步骤：失败不改输出/待写字节与期待序号，成功追加并序号 `+1`/`u32::MAX` 后回绕、`conceal` 追加静音并推进序号。

**没有证明**：Rust 小端读写/`Vec` 追加/`FrameEncoder`/`FrameDecoder` trait 逐位实现精化、丢包补偿听感或抖动缓冲策略；Rust 侧由 `frame_wire.rs`（2 个）、`frame_config.rs`（2 个）、`frame_state.rs`（2 个）性质测试锁定偏移、错误优先级、配置边界与状态语义。

## 7. 测试覆盖

- `crates/yue-codec/src/frame.rs` 单测（8 个）：CRC32 已知向量、配置校验与 `opus_class` 预设、逐帧往返与序号、编码错长度无副作用、坏 CRC/乱序无副作用、头部各类畸形、静音补偿与序号连续、`reset`/起始序号/`u32::MAX` 回绕。
- `crates/yue-conformance/tests/frame_codec.rs`（2 个）：全部 60 组 Opus 类配置（5 采样率 × 2 声道 × 6 时长）随机 PCM 三帧往返；随机丢包补偿与逐包字节翻转拒绝，验证坏包不泄漏样本、不推进序号。
- `crates/yue-conformance/tests/frame_wire.rs`（2 个）：YFR1 硬编码头部偏移/长度与小端字段核对；叠加多项错误的包验证截断头→魔数→版本→格式→保留→配置→载荷长度→截断/尾随→CRC→`OutOfOrder` 的拒绝顺序，并验证合法包输出样本。
- `crates/yue-conformance/tests/frame_config.rs`（2 个）：`FrameConfig::validate` 六类越界组合与六类公开字段非法配置拒绝、最大合法配置 PCM/IMA 往返；PCM/有损编码器错误长度与后端失败不污染输出/序号/后端状态，成功保留前缀、序号回绕与 `reset`。
- `crates/yue-conformance/tests/frame_state.rs`（2 个）：YFR1/YLA1 解码坏 CRC/乱序/截短失败不改输出与期待序号，成功追加样本并推进/回绕，`conceal` 追加静音与序号推进，后端补偿失败不污染状态。
- `fuzz/fuzz_targets/frame_codec.rs` 状态化目标：从输入构造合法 `FrameConfig` 与起始序号（含 `u32::MAX-1`/`u32::MAX`），交替驱动 `LossyEncoder`/`LossyDecoder` 的编码、解码、截断/翻转/尾随损坏拒绝、补偿、reset、重放旧包与任意字节输入，断言成功前缀保留、序号 `+1`/回绕、失败不改输出/期待序号及补偿追加零。