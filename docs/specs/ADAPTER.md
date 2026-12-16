# 有损编码后端适配层与 IMA ADPCM 参考后端（M3 适配层）

本文规定 `yue-codec::adapter`：把有损帧编码后端包装成既有 `FrameEncoder` / `FrameDecoder` 的适配层，以及一个纯整数、零第三方依赖的 IMA ADPCM（4 bit/样本）后端。它提供真实有损压缩与独立参考码流对拍，但**不实现 Opus 位流**。

## 1. 定位与边界

**做：**

- `LossyBackend` trait：后端只负责“一帧 PCM ↔ 一段不透明载荷 + 帧间状态复位”，不接触容器头、序号或 CRC。
- `LossyEncoder<B>` / `LossyDecoder<B>`：实现 `FrameEncoder` / `FrameDecoder`，负责 `YLA1` 容器头、32 位序号回绕、CRC32、错误阶段映射与“失败不污染调用方缓冲/不推进序号”。
- `ImaAdpcmBackend`：内置 IMA ADPCM 4-bit 有损后端，每声道独立预测器与步长索引、跨帧保持、纯整数运算、确定性输出。
- 独立参考实现生成的 golden 码流向量，用于逐字节对拍。

**不做：**

- 不实现 Opus 位流，也不声称与 Opus/Ogg Opus 互通；外部 Opus 后端需自行实现 `LossyBackend` 并单独验证码流。
- 不引入第三方运行时或 FFI（全仓 `forbid(unsafe_code)`）。
- 不提供心理声学模型、VBR、DTX、丢包隐藏（PLC）或音质评测。
- IMA ADPCM 是固定 4:1 压缩（相对 PCM16 的 4 bit/样本），只保证码流可复现与确定性往返，不宣称高保真。

## 2. 容器线格式 `YLA1`

所有多字节整数为小端；头部 26 字节，偏移布局与 `YFR1` 相同：

| 偏移 | 长度 | 字段 | 取值 / 语义 |
| --- | --- | --- | --- |
| 0 | 4 | magic | ASCII `YLA1` |
| 4 | 1 | version | `1` |
| 5 | 1 | format | 后端格式号；IMA ADPCM 为 `1` |
| 6 | 1 | channels | 1 或 2，与配置一致 |
| 7 | 1 | reserved | 必须为 `0` |
| 8 | 4 | sample_rate | `u32` 小端，与配置一致 |
| 12 | 2 | samples_per_channel | `u16` 小端，与配置一致 |
| 14 | 4 | frame_index | `u32` 小端，逐帧加 1，`u32::MAX` 后回绕到 0 |
| 18 | 4 | payload_len | `u32` 小端，后端载荷字节数（ImaAdpcm 为 `ceil(sample_count / 2)`） |
| 22 | 4 | crc32 | 对字节 `0..22` 与载荷拼接后的 CRC32（参数同 FRAME.md） |
| 26 | `payload_len` | payload | 不透明后端载荷 |

数据包总长必须恰好为 `26 + payload_len`。容器头校验在调用后端之前完成；CRC 校验失败不会把字节交给后端。

## 3. 后端 trait 与适配语义

```rust
pub enum BackendError {
    UnsupportedConfig,
    Failed(u16), // 错误码由后端定义，原样进入 FrameError::Backend
}

pub trait LossyBackend {
    fn config(&self) -> FrameConfig;
    fn format(&self) -> u8;
    fn encode_payload(&mut self, pcm: &[i16], payload: &mut Vec<u8>) -> Result<(), BackendError>;
    fn decode_payload(&mut self, payload: &[u8], out: &mut Vec<i16>) -> Result<(), BackendError>;
    fn conceal_payload(&mut self, out: &mut Vec<i16>) -> Result<(), BackendError>;
    fn reset_state(&mut self);
}
```

约定：

- 后端只追加输出；适配层使用临时缓冲，因此后端失败不会修改调用方 `out`。
- 后端返回 `Err` 时必须保持内部状态不变（IMA 后端在解码前先校验载荷长度）。
- `decode_payload` / `conceal_payload` 成功追加的样本数必须等于 `config.sample_count()`；否则适配层返回 `FrameError::Backend { stage, code: ADAPTER_ERR_OUTPUT_SIZE }`。
- `LossyEncoder::new` / `LossyDecoder::new` 校验配置本身合法且与 `backend.config()` 一致，否则返回 `UnsupportedConfig` / `ConfigMismatch`。
- 错误映射：`BackendError::UnsupportedConfig → FrameError::UnsupportedConfig`；`BackendError::Failed(code) → FrameError::Backend { stage, code }`，阶段为调用点（`Encode` / `Decode` / `Conceal`）。
- `reset()` 同时把序号归零并调用 `backend.reset_state()`。

## 4. IMA ADPCM 后端

- 4 bit/样本：每个 nibble 含 1 位符号 + 3 位幅度码；两个 nibble 打成一个字节，高半字节在前；样本总数为奇数时末尾低半字节补 0。
- 步长表 89 项、索引增量表 16 项，采用标准 IMA/DVI ADPCM 表；每声道独立维护 `predictor`（钳在 `i16` 范围）与 `step_index`（钳在 `0..=88`）。
- 多声道按交错样本顺序轮转声道状态；状态跨帧保持，`LossyEncoder::reset` 或后端 `reset_state` 归零。
- 丢包补偿 `conceal_payload` 追加一帧全零样本并把声道状态归零。
- 载荷长度：`ImaAdpcmBackend::payload_bytes(config) = ceil(sample_count / 2)`；相对 PCM16 为 4:1。
- 错误码：`IMA_ERR_PAYLOAD_SIZE = 0x0101`（载荷长度与配置不符）。

## 5. 错误模型补充

`FrameError` 新增 `Backend { stage: BackendStage, code: u16 }`，`BackendStage` 为 `Encode` / `Decode` / `Conceal`。适配层自有错误码：

- `ADAPTER_ERR_TOO_LARGE = 0xFFFE`：编码载荷长度超过 `u32`。
- `ADAPTER_ERR_OUTPUT_SIZE = 0xFFFD`：后端解码/补偿输出样本数不等于配置帧长。

其余容器错误（`Truncated`、`BadMagic`、`BadVersion`、`BadFormat`、`BadReserved`、`ConfigMismatch`、`TrailingBytes`、`BadCrc`、`OutOfOrder`、`WrongFrameSize`）沿用 `FrameError` 语义。

## 6. 形式化关系

Lean 模块 `proofs/Yue/Adpcm.lean`（5 条定理）：

- `unpack_pack_even` / `unpack_pack_odd`：合法 nibble 序列（均 `< 16`）打包后拆包，偶数长度还原原序列，奇数长度还原为末尾补 `0`。
- `nextStepIndex_le_max`：当前步长索引 `≤ 88` 时，下一索引仍 `≤ 88`（下界由 `Nat` 保证）。
- `nextStepIndex_zero_low` / `nextStepIndex_max_high`：索引 0 遇负增量钳在 0、索引 88 遇正增量钳在 88。

**没有证明**：IMA 预测器/步长表的数值误差界、音频失真或 SNR、`i16` 饱和路径、`Vec` 实现与模型精化、`YLA1` 字节头与 CRC32、trait 适配器实现，以及任何 Opus 位流性质。

## 7. 测试覆盖

- `crates/yue-codec/src/adapter_tests.rs` 单测（11 个）：载荷长度公式、静音精确往返、奇数样本补零、独立参考 nibble 对拍、适配器逐帧往返与序号、编码失败无副作用、解码错误映射与隔离、丢包补偿、`reset` 归位、构造配置校验、截断/尾随字节拒绝。
- `crates/yue-conformance/tests/frame_adapter.rs`（5 个）：4 组独立 Python 参考实现生成的 golden 码流与解码 PCM 逐字节对拍；全部 60 组 Opus 类配置三帧正弦往返（含压缩比与 SNR 下限）；跨帧状态连续性；丢包+字节篡改隔离；后端错误码/输出长度/`UnsupportedConfig` 映射与无副作用。