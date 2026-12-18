# 有损编码后端适配层与 IMA ADPCM 参考后端（M3 适配层）

本文规定 `yue-codec::adapter`：把有损帧编码后端包装成既有 `FrameEncoder` / `FrameDecoder` 的适配层，以及一个纯整数、零第三方依赖的 IMA ADPCM（4 bit/样本）后端。它提供真实有损压缩与独立参考码流对拍，但**不实现 Opus 位流**。

## 1. 定位与边界

**做：**

- `LossyBackend` trait：后端只负责“一帧 PCM ↔ 一段不透明载荷 + 帧间状态复位”，不接触容器头、序号或 CRC。
- `LossyEncoder<B>` / `LossyDecoder<B>`：实现 `FrameEncoder` / `FrameDecoder`，负责 `YLA1` 容器头、32 位序号回绕、CRC32、错误阶段映射与“失败不污染调用方缓冲/不推进序号”。
- `lossy_wire`：`YLA1` 固定头部的纯函数字节层——公开偏移常量、`encode_prefix` / `encode_header` / `read_header`、逐字段校验、长度与 CRC 校验；不持有状态、不做 IO，便于逐函数测试与后续精化。
- `ImaAdpcmBackend`：内置 IMA ADPCM 4-bit 有损后端，每声道独立预测器与步长索引、跨帧保持、纯整数运算、确定性输出。
- 独立参考实现生成的 golden 码流向量，用于逐字节对拍。
- `external-backend` feature 下的 `external` 模块：外部后端格式号保留区间（`64..=255`）、`ExternalBackendFactory` 与 `open_encoder` / `open_decoder` 骨架，仅定义接口，不链接任何第三方编解码器。
- 同 feature 下的 `opus` 模块：`OpusConfig` 固化 Opus 类采样率/帧时长，`OpusSkeletonFactory` 提供 fail-closed 骨架（格式 `240`，调用返回 `OPUS_ERR_NOT_LINKED = 0xFF01`）。

**不做：**

- 不实现 Opus 位流，也不声称与 Opus/Ogg Opus 互通；外部 Opus 后端需自行实现 `LossyBackend` 或 `ExternalBackendFactory` 并单独验证码流。`external` 只是接入骨架，不包含 Opus 实现。
- 不引入第三方运行时或 FFI（全仓 `forbid(unsafe_code)`）；`external-backend` 是空依赖 feature，不改变 `Cargo.lock` 依赖集合。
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

### 2.1 字节层纯函数（`yue-codec::lossy_wire`）

- 公开常量：`LOSSY_MAGIC`、`LOSSY_VERSION`、`LOSSY_PREFIX_BYTES = 22`、`LOSSY_HEADER_BYTES = 26`，以及每个字段的偏移常量 `LOSSY_OFFSET_*`（`MAGIC`/`VERSION`/`FORMAT`/`CHANNELS`/`RESERVED`/`SAMPLE_RATE`/`SAMPLES`/`FRAME_INDEX`/`PAYLOAD_LEN`/`CRC`）。
- `LossyHeader`：解析后的固定头部字段结构（含 `crc32`）。
- `encode_prefix(config, format, frame_index, payload_len) -> [u8; 22]` 与 `encode_header(..., crc32) -> [u8; 26]`：纯函数写小端字段。
- `read_header(bytes) -> Result<LossyHeader, FrameError>`：只检查长度（短于 26 返回 `Truncated { expected: 26, got }`），再逐字段解码，不校验取值。
- 逐字段校验：`validate_magic`、`validate_version`、`validate_format`、`validate_reserved`、`validate_config`，各自只返回对应错误变体。
- `check_packet_len(packet_len, payload_len)`：用 `checked_add` 计算 `26 + payload_len`，分别返回 `Truncated`（加法溢出或偏短）或 `TrailingBytes`（偏长），成功返回总长。
- `verify_crc(prefix, payload, expected_crc)`：对 22 字节前缀与载荷拼接重算 CRC32，失配返回 `BadCrc { expected, got }`。
- `LossyDecoder` 的解析顺序固定为：`read_header → validate_magic → validate_version → validate_format → validate_reserved → validate_config → check_packet_len → verify_crc → OutOfOrder`（容器全部通过后才检查序号，再进入后端 `decode_payload`，IMA 后端先检查载荷长度 `ceil(sample_count / 2)`，最后核对解码样本数）；因此多种同时损坏时报告最先命中的错误。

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
- `impl<B: LossyBackend + ?Sized> LossyBackend for Box<B>` 提供装箱后端的透明委托，便于外部工厂返回 `Box<dyn LossyBackend>` 并直接放进 `LossyEncoder` / `LossyDecoder`。

### 3.1 外部后端接入骨架（feature `external-backend`）

开启方式：`cargo test --workspace --all-features`（Makefile 与 CI 均加 `--all-features`；默认构建不编译该模块）。

- `EXTERNAL_FORMAT_MIN = 64`、`EXTERNAL_FORMAT_MAX = 255`；`is_external_format(u8)` 判断保留区间；`ExternalFormat::new(u8)` 只接受 `64..=255`，否则 `FrameError::UnsupportedConfig`。
- `ExternalBackendFactory`：`format() -> ExternalFormat`、`supports(config) -> bool`、`create_encoder(config)`、`create_decoder(config)`；后两者返回 `Result<Box<dyn LossyBackend>, FrameError>`，编码端与解码端实例必须相互独立。
- `open_encoder(factory, config)` / `open_decoder(factory, config)`：先校验配置合法，再检查 `supports`，创建实例并核对 `backend.config() == config` 且 `backend.format() == factory.format().get()`；不符返回 `ConfigMismatch`，工厂自身错误原样上抛。返回类型是 `LossyEncoder<Box<dyn LossyBackend>>` / `LossyDecoder<Box<dyn LossyBackend>>`，容器头、CRC32、序号与错误映射沿用适配层。
- `external` 不实现任何具体外部格式；`64..=255` 的载荷语义、码流校验、专利/许可证与质量指标由接入方负责。

### 3.2 Opus 外部适配器骨架（feature `external-backend`）

- `OpusConfig::new(sample_rate, channels, duration_us)` 只接受 `OPUS_CLASS_SAMPLE_RATES`（8/12/16/24/48 kHz）与 `OPUS_CLASS_FRAME_US`（2.5/5/10/20/40/60 ms）组合，并复算 `FrameConfig::opus_class`；`from_config` 反推标准时长。
- `OpusSkeletonFactory::new(config)` 占用保留格式号 `OPUS_SKELETON_FORMAT = 240`，只支持该配置；`create_encoder`/`create_decoder` 返回 fail-closed 后端，任何 `encode_payload`/`decode_payload`/`conceal_payload` 都返回 `BackendError::Failed(OPUS_ERR_NOT_LINKED = 0xFF01)`，适配层映射为对应阶段的 `FrameError::Backend` 且不改写输出/不推进序号。
- 真实 Opus 后端只需实现 `ExternalBackendFactory`（可复用格式号 `240` 或另行约定）并替换工厂；本模块不链接 libopus、不读取/写入 Ogg、不实现 Opus 位流。

## 4. IMA ADPCM 后端

- 4 bit/样本：每个 nibble 含 1 位符号 + 3 位幅度码；两个 nibble 打成一个字节，高半字节在前；样本总数为奇数时末尾低半字节补 0。
- 步长表 89 项、索引增量表 16 项，采用标准 IMA/DVI ADPCM 表；每声道独立维护 `predictor`（钳在 `i16` 范围）与 `step_index`（钳在 `0..=88`）。
- 多声道按交错样本顺序轮转声道状态；状态跨帧保持，`LossyEncoder::reset` 或后端 `reset_state` 归零。
- 丢包补偿 `conceal_payload` 追加一帧全零样本并把声道状态归零。
- 载荷长度：`ImaAdpcmBackend::payload_bytes(config) = ceil(sample_count / 2)`；相对 PCM16 为 4:1。
- 错误码：`IMA_ERR_PAYLOAD_SIZE = 0x0101`（载荷长度与配置不符）。
- 数值安全：`proofs/Yue/AdpcmState.lean`（21 条）建模 89 项步长表正且有界、`imaDelta ≤ 4 * step`、更新前中间值落在 `i32`、`i16` 饱和、预测器 `[-32768, 32767]` 与索引 `[0, 88]` 不变量，以及任意 nibble 序列编解码保持不变量（不建模量化失真/SNR 或 Rust 位级实现）。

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

Lean 模块 `proofs/Yue/LossyDecode.lean`（41 条定理）：

- `imaPayloadBytes_zero_iff` / `imaPayloadBytes_pos` / `imaPayloadBytes_even` / `imaPayloadBytes_odd` / `imaPayloadBytes_bounds`：IMA 载荷字节数 `ceil(sampleCount / 2)` 的零值等价、正值、偶数/奇数公式与 `s ≤ 2 * payload ≤ s + 1` 容量界。
- `decodeYla1_wire_error_priority` / `decodeYla1_short_truncated` / `decodeYla1_bad_magic` / `decodeYla1_bad_version` / `decodeYla1_bad_format` / `decodeYla1_bad_reserved` / `decodeYla1_config_mismatch` / `decodeYla1_packet_len_error_priority` / `decodeYla1_truncated_body_priority` / `decodeYla1_trailing_priority` / `decodeYla1_bad_crc_priority`：复用 `Yue.Wire.parseAndValidate`，容器错误按截断头→魔数→版本→格式→保留→配置→长度截断/尾随→抽象 CRC 严格短路并包装为 `wire`。
- `decodeYla1_of_wire_ok` / `decodeYla1_outOfOrder_priority` / `decodeYla1_outOfOrder_of_bytes` / `decodeYla1_wrongPayloadSize_priority` / `decodeYla1_wrongPayloadSize_of_bytes` / `decodeYla1_ok_of_all` / `decodeYla1_ok_of_bytes`：容器通过后序号不匹配先返回 `OutOfOrder`，序号匹配后才检查载荷长度并返回 `WrongPayloadSize`，全部通过则成功。
- `parseAndValidate_ok_props` / `decodeYla1_ok_components` / `wireHeaderOfBytes_eq_of_parse_ok` / `decodeYla1_ok_parse` / `decodeYla1_ok_frameIndex` / `decodeYla1_ok_payloadLen` / `decodeYla1_ok_totalLen` / `decodeYla1_ok_input_length` / `decodeYla1_ok_length_ge` / `decodeYla1_ok_magic` / `decodeYla1_ok_version` / `decodeYla1_ok_format` / `decodeYla1_ok_reserved` / `decodeYla1_ok_config` / `decodeYla1_ok_crc`：成功结果拆解及长度/魔数/版本/格式/保留/配置/CRC/序号/载荷长度等前置条件。
- `decodeYla1Ima_ok_payloadBytes` / `decodeYla1Ima_outOfOrder_priority` / `decodeYla1Ima_wrongPayloadSize_priority`：IMA 包装模型（预期载荷由 `channels * samplesPerChannel` 计算）的成功载荷长度、序号错优先与载荷长度错分支。

Lean 模块 `proofs/Yue/Wire.lean`（96 条定理）：

- `fromLE_leBytesAux_lt`、`fromLE_leBytesAux_two` / `fromLE_leBytesAux_four`：任意 `x < 256^n` 的 `n` 字节小端往返，以及 16/32 位特例。
- `leBytesAux_length` / `beBytesAux_length`：小端与大端字节表长度恰为 `n`。
- `fromLE_append` / `fromBE_append` / `fromBE_reverse` / `fromBE_beBytesAux_lt`：小端/大端拼接权重与高低位反转恒等式，以及大端往返。
- `takeN_append_length` / `dropN_append_length` / `takeN_length_of_le` / `dropN_length`：切片与原表长度关系。
- `takeFieldLE_leBytes_concat` / `takeFieldBE_beBytes_concat` / `takeFieldLE_none_iff` / `takeFieldBE_none_iff` / `takeFieldLE_some_of_le` / `takeFieldBE_some_of_le` / `takeFieldLE_some_length` / `takeFieldBE_some_length`：切字段成功/失败条件与剩余长度精化。
- `decodeFieldsLE_encode` / `decodeFieldsBE_encode`：所有值小于 `256^宽度` 时字段串编解码逐字段还原。
- `decodeFieldsLE_isSome_iff` / `decodeFieldsBE_isSome_iff` / `decodeFieldsLE_none_of_length_ne` / `decodeFieldsBE_none_of_length_ne` / `decodeFieldsLE_none_of_short` / `decodeFieldsLE_none_of_long` / `decodeFieldsBE_none_of_short` / `decodeFieldsBE_none_of_long` / `decodeFieldsLE_some_spec` / `decodeFieldsBE_some_spec`：字段流解码成功当且仅当字节数恰等于宽度和（截断与尾随字节均拒绝），成功时输出值个数等于字段个数。
- `yla1_prefix_widths_sum` / `yla1_prefix_bytes_eq` / `yla1_header_bytes_eq` / `yla1_header_widths_sum` / `yla1_header_bytes_eq_widths_sum`：字段宽度和 22、前缀 22、固定头部总长 26 及字段宽度和一致。
- `encodeFieldsLE_length` / `fieldOffsets_length` / `yla1_prefix_offsets_eq` / `yla1_header_offsets_eq` / `parseYla1Header_none_of_short` / `parseYla1Header_isSome_iff` / `parseYla1Header_encode`：字段串编码长度、偏移列表长度与 YLA1 前缀/头部累计偏移，以及 26 字节长度预检与头部逐字段还原。
- `abiV1_widths_sum` / `abiV1_bytes_eq` / `abiV1_offsets_eq`：C1 64 字节结构体字段宽度和 64、累计偏移 `[0,4,8,16,28,40,44,48,52,64]`。
- `abiV1_decode_encode` / `abiV1_encode_length`：9 个 C1 字段按宽度小端串接后逐字段还原，合法字段串长度恰为 64。
- `leBytesAux_zero` / `fromLE_replicate_zero` / `fromLE_eq_zero_iff` / `leBytesAux_eq_zero_iff`：零值字节编码为全零、全零字节还原为零、每字节 `< 256` 时小端还原为零当且仅当全零（模型 `reserved0`/`reserved1` 全零校验）。
- `parseWireHeader_error_of_short` / `parseWireHeader_ok_of_ge` / `parseWireHeader_isOk_iff`：`read_header` 的模型——输入短于 26 字节时精确返回 `Truncated 26 len`，至少 26 字节必成功解析出 `WireHeader`。
- `validateHeader_bad_magic` / `validateHeader_bad_version` / `validateHeader_bad_format` / `validateHeader_bad_reserved` / `validateHeader_bad_config` / `validateHeader_none_iff`：头部字段按 magic → version → format → reserved → config 短路，各自返回带实际值的错误变体；通过当且仅当魔数、版本、格式、保留字节与三项配置全部合法。
- `checkCrc_none_iff` / `checkCrc_some_of_ne`：CRC 相等判定模型（相等返回 `none`，不等返回 `BadCrc expected actual`；不计算 CRC32）。
- `checkPacketLen_overflow_truncated` / `checkPacketLen_short_truncated` / `checkPacketLen_long_trailing` / `checkPacketLen_ok` / `checkPacketLen_ok_iff`：`check_packet_len` 的模型——`maxWord` 抽象平台 `usize` 上限，溢出/偏短返回精确 `Truncated`、偏长返回精确 `TrailingBytes`、恰等返回 `26 + payload_len`。
- `validatePacket_*_priority`（magic/version/format/reserved/config/truncated/trailing）、`validatePacket_bad_crc`、`validatePacket_ok_of_all`、`validatePacket_ok_iff`：完整校验顺序模型——头部字段 → 长度（溢出/截断/尾随）→ CRC，以及成功充要条件。
- `parseAndValidate_short_truncated` / `parseAndValidate_isOk_iff`：`read_header` 长度预检先于所有字段校验；串联校验成功当且仅当头部解析与完整校验都成功。

**没有证明**：完整 `u8` 数组布局与 Rust `Vec`/切片实现精化、`to_le_bytes`/`from_le_bytes` 逐位精化、Rust `parse_packet`/`decode_into`/`encode_into` 的逐位实现精化（校验顺序、错误变体、CRC32 递推/检错、状态机失败无副作用、序号/IMA 载荷长度优先级与成功前置条件已由 `Yue.Wire`/`Yue.FrameWire`/`Yue.LossyDecode`/`Yue.Crc32`/`Yue.FrameState` 覆盖整数模型）、外部工厂实现、音频失真或 SNR、Rust `i16` 位级实现精化（步长表界、增量界、`i16` 饱和与任意 nibble 序列状态不变量已由 `Yue.AdpcmState` 覆盖），以及任何 Opus 位流性质。

## 7. 测试覆盖

- `crates/yue-codec/src/adapter_tests.rs` 单测（13 个）：载荷长度公式、静音精确往返、奇数样本补零、独立参考 nibble 对拍、适配器逐帧往返与序号、编码失败无副作用、解码错误映射与隔离、丢包补偿、`reset` 归位、构造配置校验、截断/尾随字节拒绝，以及 IMA 小状态穷举/随机参考模型对拍与全 nibble 序列编解码状态不变量回归。
- `crates/yue-codec/src/lossy_wire.rs` 单测（4 个）：固定偏移逐字节布局、编码/解析字段往返、各字段校验错误变体、长度边界与 `payload_len = u32::MAX` 溢出。
- `crates/yue-codec/src/external.rs` 单测（5 个，仅 `--all-features`）：外部格式区间边界、工厂打开编解码端并用格式号 200 往返、工厂不支持/非法配置预检、返回实例格式不符拒绝、`Box` 后端逐方法委托；另有一个 `# Example` doctest（最小 `ByteBackend` + 工厂，验证输出包头的格式号）。
- `crates/yue-codec/src/{adapter_tests.rs,lossy_wire.rs,external.rs}` 合计 22 个单测 + 1 个 doctest。
- `crates/yue-conformance/tests/frame_adapter.rs`（5 个）：4 组独立 Python 参考实现生成的 golden 码流与解码 PCM 逐字节对拍；全部 60 组 Opus 类配置三帧正弦往返（含压缩比与 SNR 下限）；跨帧状态连续性；丢包+字节篡改隔离；后端错误码/输出长度/`UnsupportedConfig` 映射与无副作用。
- `crates/yue-conformance/tests/frame_adapter_wire.rs`（9 个）：硬编码 26 字节头布局对拍、边界字段组合往返、头部每个字节 × 3 种掩码篡改全部拒绝且不改输出、所有截断长度与尾随字节精确错误、校验顺序优先级与 `u32::MAX` 载荷长度拒绝、`check_packet_len` 纯函数边界表、`read_header` 逐长度 0..25 先于字段校验返回精确 `Truncated` 且 26 字节畸形头可读出原始字段、`magic → version → format → reserved → config → 长度 → CRC` 完整逐级短路（含 `BadCrc` 期望/实际值）、三类配置字段不一致均返回 `ConfigMismatch`。
- `crates/yue-conformance/tests/wire_fields.rs`（5 个）：1..=4 字节宽度大端/小端与反转往返；200 组随机字段串 LE/BE 编解码往返及截断/尾随拒绝；`encode_header` 26 字节与手写 `YLA1` 字段 LE 拼接逐字节一致并解析复核；300 组随机宽度/字节下小端与大端字段流仅当字节数等于宽度和时接受（截断/尾随均拒绝）；100 组随机 26 字节头逐长度 0..25 返回 `Truncated`、逐字段按文档偏移读取且尾随字节不影响头部解析。
- `crates/yue-conformance/tests/lossy_decode.rs`（2 个）：硬编码头部偏移与 13 层多错叠加包校验（短头→魔数→版本→格式→保留→配置→截断→尾随→坏 CRC→`OutOfOrder` 优先于 IMA 载荷长度错→坏载荷长度→成功），以及 1..=2 声道 × 1..=32 样本的 `payload_bytes = ceil(sample_count/2)` 边界、奇数样本载荷向上取整、合法包成功前置条件与解码后 `OutOfOrder` 不污染输出/不推进序号。
- `crates/yue-conformance/tests/external_backend.rs`（2 个，仅测试用 `Raw16LeBackend` 示例，不引第三方）：格式号 200 多帧往返与 `YLA1` 字段/序号/载荷检查；不支持配置拒绝与工厂返回不匹配 format/config 时 `ConfigMismatch`。
- `crates/yue-conformance/tests/frame_state.rs`（2 个）与 `frame_config.rs`（2 个）：锁定 YLA1 解码/补偿状态机失败无副作用与序号回绕、后端失败不消耗状态、最大合法配置 IMA 往返与配置边界。