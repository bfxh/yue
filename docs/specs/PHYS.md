# PHYS：PHYS-AUDIO 离线桥（C0 / C1 参考实现）

`yue-phys` 是 `yue` 面向 PHYS-AUDIO 项目的**离线**兼容桥：消费物理侧输出的离散 `Impulse` 事件，校验、渲染为参考脉冲 WAV，并与另一份 WAV 做对拍。它**不实现物理建模**（波动方程、模态、房间声学、麦克风），也**不承诺实时回调**（C2）。

契约定义与协商流程见 [`docs/integration/PHYS-AUDIO.md`](../integration/PHYS-AUDIO.md)；向对方仓库提交 C0 的现成材料见 [`docs/interop/yue-c0.md`](../interop/yue-c0.md) 与 [`docs/interop/README.md`](../interop/README.md)；本文件说明 `yue-phys` crate 的已实现行为、API、CLI、测试覆盖与证明边界。

## 状态口径

- **C0 数据契约**：`yue` 侧解析、校验与拒绝规则已实现并有单元/一致性测试；独立契约文本、5 个 golden 与最小校验脚本位于 `docs/interop/` 与 `interop/phys-c0/`，已提交 issue `bfxh/BSHSQ#325`，文档/测试向量 PR `bfxh/BSHSQ#326`（squash `acafcc3`）已合入 BSHSQ `main`，C0 golden 校验已复跑通过。
- **C1 离线桥（yue 侧）**：参考渲染、64 字节 ABI 笔试解码、WAV 对拍与 golden 向量已实现并自测通过；ABI 字段宽度/偏移与保留零校验另有 Lean 模型（`Yue.Wire`）。
- **C1 联合对拍（已完成）**：BSHSQ `7ca6734` 新增 `vxl_phys_acoustics::c0::render_c0_impulses`、`scripts/render_c0.py` 与 `crates/vxl-phys-acoustics/tests/c0_impulse.rs`；4 个合法 golden 由 `yue phys render` 与 `render_c0.py` 渲染出的 48 kHz 单声道 PCM16 WAV 逐字节一致，`phys compare` 均为 `max_abs=0.0 / snr_db=inf`，`bad_normal` 双方拒绝。该对拍验证参考脉冲桥，不代表 BSHSQ A1–A10 物理声学模型与 `yue` 输出一致；64 字节 C ABI 已由 `scripts/check_bshsq_abi.sh` 与 BSHSQ `7ca6734` 的 `vxl-phys-acoustics` 桥接静态库实际链接验证（单条/延迟/双事件/静音 PCM16 与 `bad_normal` 错误码）。

## 模块与 API

`crates/yue-phys`，零第三方依赖，`#![forbid(unsafe_code)]`，`#![warn(missing_docs)]`；依赖 `yue-bank`（SHA-256/十六进制）、`yue-codec`（`Wav`）、`yue-core`（`Q31`/`ONE`）。

| 项 | 作用 |
| --- | --- |
| `PHYS_CONTRACT_VERSION = 1` | C0 manifest 与事件契约版本 |
| `PHYS_ABI_VERSION = 1`、`PHYS_ABI_BYTES = 64` | C1 草案结构体版本与固定字节数 |
| `ABI_OFFSET_*`（`VERSION`/`FLAGS`/`FRAME`/`POSITION`/`NORMAL`/`ENERGY`/`MATERIAL_ID`/`RESERVED0`/`RESERVED1`） | C1 字段字节偏移常量（0/4/8/16/28/40/44/48/52） |
| `ABI_FIELD_WIDTHS = [4,4,8,12,12,4,4,4,12]` | C1 字段宽度表，与 Lean `Yue.Wire.abiV1Widths` 一致 |
| `NORMAL_UNIT_TOLERANCE = 1e-6` | 法线长度与 1.0 的允许偏差 |
| `REFERENCE_PEAK = 0.25f32` | 参考脉冲在 Q31 域的峰值因子 |
| `MAX_RENDER_FRAMES = 10_000_000`、`MAX_SAMPLE_RATE = 192_000` | 防畸形 manifest 触发超大分配 |
| `MAX_JSON_DEPTH = 64` | JSON 对象/数组嵌套深度上限（含最外层容器），超限返回 `JsonTooDeep`，防递归栈溢出 |
| `MAX_EVENT_LINE_BYTES = 64 * 1024`、`MAX_EVENTS = 1_000_000` | 事件 JSONL 单行与总条数上限，超限返回 `EventLineTooLong` / `TooManyEvents` |
| `DEFAULT_MAX_RELATIVE_ERROR = 1e-4`、`DEFAULT_MIN_SNR_DB = 80.0` | 默认对拍容差 |
| `PhysError` | 解析、校验、ABI、WAV 对拍错误（无 `unsafe`、无 panic 路径） |
| `PhysManifest` | C0 `manifest.json` 解析结果 |
| `Impulse` | 一条 C0 JSONL 事件 |
| `AbiImpulseV1` | C1 64 字节结构体解出的只读字段 |
| `CompareTolerance`、`CompareReport` | 对拍容差与报告 |
| `parse_manifest(text)` | 解析并校验 manifest |
| `verify_manifest_checksum(&manifest, events_bytes)` | 对事件 JSONL **原始字节**算 SHA-256 并比对 |
| `parse_events(text, frame_count)` | 解析 JSONL 并逐条校验（单行 ≤ `MAX_EVENT_LINE_BYTES`、条数 ≤ `MAX_EVENTS`） |
| `parse_bundle(manifest_text, events_text)` | 先验 SHA-256，再解析事件 |
| `decode_abi_impulse_v1(bytes, frame_count)` | 解码 64 字节小端结构体并校验 |
| `render_impulses(&manifest, &events)` | 渲染参考脉冲为 PCM16 `Wav` |
| `compare_wav(reference, candidate, delay_reference, delay_candidate, tolerance)` | 延迟对齐与逐样本/SNR 对拍 |

## C0：Manifest 与事件

### `manifest.json`

```json
{
  "v": 1,
  "sample_rate": 48000,
  "channels": 1,
  "frame_count": 48000,
  "source": "phys-audio",
  "checksum": "<事件 JSONL 原始字节的 SHA-256，64 位小写/大写十六进制>",
  "delay_samples": 0
}
```

- 必需字段：`v`、`sample_rate`、`channels`、`frame_count`、`source`、`checksum`。
- `delay_samples` 可选，缺省为 0；仅保存在 `PhysManifest` 里，不参与参考渲染，供调用方传给 `compare_wav` 或 CLI `--delay-ref/--delay-cand`。
- 未知字段忽略；任何已知字段出现两次直接返回 `DuplicateField`（避免解析器与调用方对“哪个值权威”产生分歧）。
- 手写递归下降 JSON 解析器限制对象/数组嵌套深度不超过 `MAX_JSON_DEPTH = 64`（含最外层容器）；超限在继续递归前返回 `JsonTooDeep`，因此未知字段里的深层嵌套不能触发栈溢出。
- 配置限制：`v == 1`；`1 <= sample_rate <= 192000`；`channels == 1`；`frame_count <= 10_000_000`。不满足分别映射为 `UnsupportedVersion` 或 `InvalidConfig`。
- `checksum` 必须恰好是 `parse_hex` 接受的 64 位十六进制（32 字节），否则 `BadChecksumField`；`parse_hex` 按字节解析，含非 ASCII 字符的 64 字节字符串只会被拒绝，不会触发 UTF-8 切片 panic。
- 校验和按事件文本的**原始字节**计算，换行符、空格与字段顺序都影响结果；调用方不要先重新序列化。

### `events.jsonl`

一行一个 JSON 对象，UTF-8；空行忽略；未知字段忽略；已知字段重复拒绝。

```json
{"v":1,"frame":0,"position":[0.0,0.0,1.0],"normal":[0.0,0.0,-1.0],"energy":1.0,"material":"reference"}
```

逐条校验顺序（`parse_events` 与 `render_impulses` 共用 `validate_impulse`）：

1. `v == 1`（否则 `UnsupportedVersion`）；
2. `frame < frame_count`（否则 `FrameOutOfRange`）；
3. `position` / `normal` / `energy` 全部有限（否则 `NonFinite`）；
4. `energy` 在 `[0.0, 1.0]` 内（否则 `EnergyOutOfRange`）；
5. `normal` 长度在 `1 ± 1e-6` 内（f64 计算长度，否则 `NormalNotUnit`）；
6. 事件按 `frame` 非降序（否则 `NotSorted`）；同一帧多条事件允许并保持输入顺序。

`material` 是不透明字符串，只允许 JSON 字符串类型，不参与语义比较。内置 JSON 解析器拒绝注释、尾随逗号、前导零数字、非法转义与尾随字符；字符串支持 `\uXXXX` 代理对（含 surrogate pair），`XXXX` 只接受四个 ASCII 十六进制数字（不接受 `+`/`-` 符号）。

## C1：64 字节结构体字节布局（草案）

`decode_abi_impulse_v1` 只做纯安全 Rust 的字节解码，**不提供 C FFI/链接符号**（全仓 `forbid(unsafe_code)`）。布局固定 64 字节、小端：

| 偏移 | 字节 | 字段 | 类型 | 校验 |
| --- | --- | --- | --- | --- |
| 0 | 4 | `abi_version` | `u32` | 必须为 1，否则 `UnsupportedVersion` |
| 4 | 4 | `flags` | `u32` | 只允许 bit0，其余位为 1 返回 `AbiBadFlags` |
| 8 | 8 | `frame` | `u64` | `< frame_count`，否则 `FrameOutOfRange` |
| 16 | 12 | `position[3]` | `f32` ×3 | 全部有限 |
| 28 | 12 | `normal[3]` | `f32` ×3 | 全部有限且长度在 `1 ± 1e-6`，否则 `NormalNotUnit` |
| 40 | 4 | `energy` | `f32` | 有限且在 `[0, 1]` |
| 44 | 4 | `material_id` | `u32` | 不透明 |
| 48 | 4 | `reserved0` | `u32` | 必须为 0，否则 `AbiBadReserved` |
| 52 | 12 | `reserved1[12]` | `[u8; 12]` | 必须全 0，否则 `AbiBadReserved` |

输入字节数不是 64 返回 `AbiLength`。字段读取与校验顺序：长度 → 版本 → flags → frame → 读取各字段 → `reserved0`/`reserved1` 必须全零（否则 `AbiBadReserved`）→ `position` 有限 → `normal` 有限 → `energy` 有限 → `energy` 范围 → `normal` 单位长度。任何字段变更必须升 `abi_version`，不复用布局。

Rust 解码器直接使用公开常量 `ABI_OFFSET_*` 与 `ABI_FIELD_WIDTHS` 定位字段；`crates/yue-conformance/tests/phys_abi.rs` 验证这些常量与 Lean `Yue.Wire.abiV1Widths` / `fieldOffsets` 的累计偏移表 `[0,4,8,16,28,40,44,48,52,64]` 逐项一致、字段区间无重叠且覆盖 0..64。

Lean 侧 `Yue.Wire` 对 64 字节布局给出的整数模型（不代替 Rust 实现精化）：

- `abiV1Widths.sum = 64`、`abiV1Bytes = 64`；
- `fieldOffsets abiV1Widths = [0, 4, 8, 16, 28, 40, 44, 48, 52, 64]`；
- 9 个字段宽度依次为 `abiV1Widths` 且每值小于 `256^宽度` 时，小端串接后按宽度切分逐字段还原（`abiV1_decode_encode`），合法字段串编码长度恰为 64（`abiV1_encode_length`）；
- 字段值小于 `256^w` 时其 `w` 字节小端编码全零当且仅当字段值为 0（`leBytesAux_eq_zero_iff`），对应 `reserved0`（`w=4`）与 `reserved1[12]`（`w=12`）的全零校验。

## 参考渲染语义（C1 离线桥）

`render_impulses` 是**确定性参考脉冲桥**，不是物理模型：

- 输出单声道 PCM16 `Wav`，`sample_rate` 与 `frame_count` 来自 manifest，长度恰为 `frame_count` 个样本。
- 每个事件只在 `frame` 这一个样本位置贡献：`gain = Q31::from_f32(energy * 0.25)`（`REFERENCE_PEAK = 0.25`，即 `energy = 1.0` 时 Q31 幅度 0.25、PCM16 样本 8192）。
- 同帧多条事件在 `i64` 累加器中求和，累加后钳到 `[-ONE, ONE]`（`ONE = 2^30`），再经 `i16::from(Q31)` 转 PCM16。
- 全零事件数组或无事件都渲染为全零 WAV。
- 浮点只出现在 `Q31::from_f32` 与法线长度校验；采样点本身是整数定点路径，同输入同输出。

## WAV 对拍语义

`compare_wav` 对两份 `Wav` 的判据：

1. 两份都必须是单声道（`channels == 1`）且采样率相同，否则 `WavFormatMismatch`。
2. 容差必须有限且非负（`max_relative_error >= 0`、`min_snr_db >= 0`），否则 `InvalidTolerance`。
3. 分别丢弃 `delay_reference` / `delay_candidate` 个前导样本；延迟超过对应总帧数返回 `DelayOutOfRange`。
4. 对齐后的两段只比较较短一方长度；未参与比较的尾部长度记录在 `a_tail_frames` / `b_tail_frames`。
5. 每对样本（`x` 参考，`y` 候选）：
   - 绝对差 `|y - x|`，记录最大绝对差；
   - 相对误差 `|y - x| / max(|x|, 1.0)`，记录最大相对误差（分母以 i16 样本单位为量纲）；
   - 累加信号功率 `Σx²` 与误差功率 `Σ(y - x)²`。
6. SNR：误差全零为 `snr_db = None`（视为无限 SNR，`passes_snr = true`）；否则信号功率为 0 时 `snr_db = Some(-∞)`；否则 `10 * log10(signal_power / error_power)`。
7. 通过判据：`passes_relative = max_relative_error <= max_relative_error 阈值`；`passes_snr = snr_db >= min_snr_db`；`passed = passes_relative || passes_snr`（任一满足即通过）。

局限：尾部多出的样本不参与比较，也不判失败；只比较单声道 PCM16，不支持多声道/浮点 WAV；延迟由调用方显式给出，不从数据自动估计。

## Golden 向量

位于 `crates/yue-conformance/tests/golden/phys/<用例>/{manifest.json,events.jsonl}`（纯文本，无二进制音频素材）。每个 manifest 的 `checksum` 是该目录 `events.jsonl` 原始字节的 SHA-256，`sample_rate = 48000`、`channels = 1`、`frame_count = 48000`。

| 用例 | 事件 | 期望参考渲染 | `events.jsonl` SHA-256 |
| --- | --- | --- | --- |
| `unit_origin` | `frame=0, energy=1` | 样本 0 = 8192，其余全 0 | `5743c5715109ac989b38d6dd394e5f4afc1d921784773446f57dcb60a0e44b7d` |
| `delayed` | `frame=480, energy=1` | 前 480 样本为 0，从 480 起与 `unit_origin` 平移一致 | `d0ae7b2bdde45ae6529373437398d168478b408c04b6a5475e9003c6acaa78af` |
| `double` | 同帧两条 `energy=1` | 该样本 = 16384（单条 2 倍，不削波） | `5bbe1e4fd79e509b3e2069495158ac6e0323ee0fd03c601c991ee695440db0a6` |
| `silent` | `frame=0, energy=0` | 全 0 | `6c354007608691eaf9049d036511ea33e6f5245940d698f25276b742dfde9795` |
| `bad_normal` | `normal=[0,0,0]` | 拒绝：`NormalNotUnit`，不渲染 | `9ace5f0252b8fa0f373c11cb11d258ae67de3230ce6ab971e65f47fc2135ec3c` |

`crates/yue-conformance/tests/phys_c1.rs`（4 个测试）：

- golden 与独立参考实现（直接按 `round(energy*0.25*32768)` 计算期望样本）逐样本对拍；
- 逐用例硬约束：首样本/延迟/双事件倍数/全零；
- `bad_normal` 必须返回 `Err(NormalNotUnit)`；
- `compare_wav` 相同 WAV 通过、480 延迟对齐通过、样本 +100 损坏时相对误差与 SNR 双判据均失败。

`crates/yue-conformance/tests/phys_abi.rs`（4 个测试）：

- `c1_abi_offsets_match_lean_field_offsets`：偏移常量与 Lean 累计偏移逐项一致、宽度和 64、字段区间无重叠且满覆盖；
- `c1_abi_decodes_each_field_at_its_documented_offset`：逐字段写小端值验证只影响对应字段（含 `position`/`normal` 分量偏移）；
- `c1_abi_reject_branches_cover_all_malformed_classes`：全部 `0..64` 与 `65..72` 长度、非法版本、flags bit1..31 逐位、frame 边界、保留区 48..64 逐字节多取值、position/normal 各分量 NaN/±Inf、非单位法线、energy 非有限/越界；
- `c1_abi_reject_priority_follows_documented_order`：成对触发时错误按“长度 → 版本 → flags → frame → 保留区 → position/normal/energy 有限 → energy 范围 → normal 单位长度”优先返回。

### CLI

```bash
# manifest + events → PCM16 WAV（写文件）
cargo run -p yue-cli -- phys render <manifest.json> <events.jsonl> <out.wav>

# 对拍两份 WAV；不通过时退出码 1；输出 ok/fail frames=... max_abs=... max_rel=... snr_db=...
cargo run -p yue-cli -- phys compare <ref.wav> <cand.wav> \
  [--delay-ref N] [--delay-cand N] [--rel 1e-4] [--snr-db 80]
```

`phys render` 按 `parse_bundle`（先校验 SHA-256，再解析；事件限制单行 ≤64 KiB、总数 ≤1,000,000）→ `render_impulses` 渲染（`try_reserve_exact`，失败返回 `PhysError::OutOfMemory`）→ 写 16-bit PCM WAV（临时文件 + rename 原子替换）；任何解析/校验/写文件错误都以非零退出码和错误消息返回。`phys compare` 使用 `CompareTolerance::default()`，可用 `--rel` / `--snr-db` 覆盖；`snr_db=inf` 表示零误差。

## 错误模型

`PhysError` 变体：`MalformedJson`、`JsonTooDeep`、`MissingField(&'static str)`、`DuplicateField(&'static str)`、`WrongFieldType(&'static str)`、`InvalidNumber(&'static str)`、`UnsupportedVersion(u32)`、`InvalidConfig(&'static str)`、`FrameOutOfRange { frame, frame_count }`、`NonFinite(&'static str)`、`EnergyOutOfRange`、`NormalNotUnit`、`NotSorted { prev, current }`、`BadChecksumField`、`ChecksumMismatch { expected, actual }`、`AbiLength { expected, got }`、`AbiBadFlags(u32)`、`AbiBadReserved`、`WavFormatMismatch`、`DelayOutOfRange { delay, frames }`、`InvalidTolerance`。实现 `std::error::Error`，所有公开结构体与函数均有文档。

## 测试与治理

- `yue-phys` 单元测试 9 个：bundle 解析/参考渲染、JSON 未知字段与转义/代理对、畸形 JSON/类型/重复字段、事件字段拒绝、manifest 校验和与配置（含非 ASCII checksum 拒绝）、JSON 嵌套深度上限与 20,000 层嵌套不栈溢出、饱和与排序、64 字节 ABI 布局、`compare_wav` 延迟/阈值/稀疏噪声 SNR 分支。
- `crates/yue-conformance/tests/phys_c1.rs` 4 个；`crates/yue-conformance/tests/phys_abi.rs` 4 个（C1 字节偏移与拒绝分支性质测试）；`crates/yue-cli/tests/cli.rs` 新增 `phys_render_and_compare_roundtrip` 1 个（动态生成临时 manifest/events，不提交音频素材）。
- `interop/phys-c0/validate_c0.py` 是给 PHYS-AUDIO 仓库的最小 C0 校验脚本（仅 Python 标准库）；`--self-test interop/phys-c0/golden` 覆盖 5 个 golden（4 通过 + `bad_normal` 拒绝）。
- `scripts/check_repo.py` 将 `yue-phys` 列入期望 crate 清单；`yue-phys` 不属于热路径 crate（含 `Vec`/`String` 解析与离线渲染分配），不受“热路径禁 `dyn`/禁隐式分配”约束，但仍零第三方依赖、无 `unsafe`。

## 形式化边界

`yue-abi`（第 17 个 crate）导出 64 字节脉冲 C ABI：`yue_phys_abi_version()` 与 `yue_phys_decode_impulse_v1(const uint8_t input[64], uint64_t frame_count, yue_phys_impulse_v1 *out)`，返回 `0` 或稳定负数错误码；头文件 `interop/phys-c1/yue_phys_abi.h` 用 `_Static_assert` 锁定 64 字节布局，`scripts/check_c_abi.sh` 构建静态库并运行 `abi_smoke.c`；`scripts/check_bshsq_abi.sh` 额外与 BSHSQ `vxl-phys-acoustics` 桥接静态库及 `joint_smoke.c` 实际链接运行。

`yue-phys` 的 JSON 解析器、SHA-256 校验、浮点合法性、参考渲染与 WAV 对拍判据**没有 Lean 精化证明**，只有 Rust 单元与一致性测试；理由：涉及浮点 `f32`/`f64`、指数格式数字解析、变长 JSON 与 `Vec` 实现，当前没有可信的误差与解析器模型。相邻的整数字节层（小端/大端字节表、字段串编解码、YLA1 前缀宽度与偏移）由 `proofs/Yue/Wire.lean` 的 18 条基础定理覆盖；C1 64 字节 ABI 另含 10 条布局定理（`abiV1Widths` 宽度和 64、`fieldOffsets` 累计偏移表、`abiV1_decode_encode` 字段级精化、`abiV1_encode_length`、`leBytesAux_eq_zero_iff` 保留零判定）；另含 26 条字节级精化定理（字段流成功当且仅当字节数等于宽度和、截断/尾随拒绝、YLA1 前缀/头部累计偏移 `[0,4,5,6,7,8,12,14,18,22]`/`[0,4,5,6,7,8,12,14,18,22,26]`、26 字节长度预检与头部字段还原）以及 28 条 `YLA1` 校验顺序/错误变体定理（`parseWireHeader` 长度预检、magic → version → format → reserved → config 短路、`checkPacketLen` 溢出/截断/尾随、`checkCrc`、`validatePacket` 与 `parseAndValidate`），以及 14 条字节偏移与原始字节优先级定理（`parseWireHeader_eq_ok_of_ge`、`wireHeaderOfBytes_fields_at_offsets` 逐字段对齐偏移 0/4/5/6/7/8/12/14/18/22 与宽度表、`validateHeader_wireHeaderOfBytes_none_iff`、`parseAndValidate_of_ge` 与 `parseAndValidate_*_of_bytes` 从原始字节起的截断/字段/长度/CRC 严格优先级），共 96 条（见 `docs/proofs/THEOREMS.md`）。这些定理仍不建模 Rust `to_le_bytes`/`f32` 解码器，也不精化 Rust 无副作用行为；新增 `proofs/Yue/AbiDecode.lean` 的 23 条定理建立了 `decode_abi_impulse_v1` 的字节级错误优先级模型（长度 → 版本 → flags → frame → 保留区 → position/normal/energy 有限性 → energy 范围 → normal 单位长度）与成功前置条件（浮点有限性/范围/单位长度抽象为布尔谓词，不含 `f32` 位模式、`1e-6` 容差或 Rust 逐位精化）；`phys_abi.rs` 的 4 个性质测试在 Rust 侧锁定偏移与拒绝分支。

不证明、不承诺：连续声波/房间声学、感知音质、真实硬件时序、BSHSQ A1–A10 物理声学模型输出与 `yue` 的一致性（C1 联合对拍只确认 C0 事件到参考脉冲 WAV 的桥；物理模型输出对拍如需另行协商）、C2 实时回调。