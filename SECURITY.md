# 安全与威胁模型

## 范围

`yue` 处理的是**不可信输入**：外部 WAV、清单文件、物理事件 JSONL、图定义/速率/延迟参数；`yue-bank` 另含面向可信内网的明文 HTTP/1.1 远端对象存储（无 TLS，不支持不可信网络）。除 SHA-256/HMAC-SHA256 外不做通用加密，也不执行第三方代码。

## 资产

- 进程内存安全（Rust，`forbid(unsafe_code)`）。
- 整数/缓冲区边界（解析器、重采样、混音）。
- 内容哈希的碰撞抵抗（SHA-256）。
- 可用性（恶意文件导致 OOM/panic 也是缺陷）。

## 威胁

| 威胁 | 入口 | 缓解 |
| --- | --- | --- |
| 畸形 WAV（越界 chunk、超大帧数、头部溢出、超大/特殊文件） | `read_wav` / `write_wav` | 严格边界检查，chunk 结束偏移与长度计算用 `checked_add`；`write_wav` 校验声道数/采样率并用 checked 算术限制 RIFF/u32 长度与 `byte_rate`（`Unsupported`/`TooLarge`），错误返回 `CodecError`，不 panic、不写部分文件；`read_wav` 在 `open` 前先用元数据拒绝目录/设备/FIFO（避免 Unix 上打开 FIFO 阻塞），只接受普通文件；元数据超过 `MAX_WAV_BYTES = 256 MiB` 直接返回 `TooLarge`，并用 `take(MAX_WAV_BYTES + 1)` 封顶读取、`try_reserve_exact` 分配，文件增长超限仍拒绝 |
| 清单注入（重复 hash、坏行、非十六进制、非 ASCII 边界、超长行/超多 Cue/控制字符名） | `Manifest::parse` | 逐行校验 64 hex，`parse_hex` 按字节解析而非 UTF-8 字符串切片，非 ASCII 输入安全返回 `None`；未知关键字/坏行返回 `BadLine`/`BadHash`；单行 ≤ `MAX_MANIFEST_LINE_BYTES = 4096` 字节、Cue 总数 ≤ `MAX_MANIFEST_CUES = 100_000`，Cue 名拒绝控制字符；不 panic |
| 资源耗尽（巨大 `len` 传给滤波冲激响应/混音、超大 WAV、RLE 解压放大、图预分配放大、多条 FIR 边重采样器系数表叠加） | `Biquad::impulse_response(n)` / `mix(contribs, len)` / `read_wav` / `decode_rle` / `Executor::prepare*` / `compile_exec_with_resampling` | `impulse_response(n)` 用 `try_reserve_exact(n)`，超大/不可分配 `n` 返回空向量不 panic；图执行器限制 `max_base_block ≤ MAX_BASE_BLOCK = 65536`，并把节点缓冲、延迟线、边暂存、FIR `fresh`/`pending` 以及每条 FIR 边的 `Resampler` 系数表与环形历史合计限制在 `MAX_WORK_SAMPLES = 16_777_216` 样本（分配前记账；超限返回 `InvalidBlockSize`/`ResourceLimit`）；图编译计划用不分配系数表的 `Resampler::plan_default`；`read_wav` 只接受普通文件且读取上限 `MAX_WAV_BYTES = 256 MiB`，样本缓冲分配失败返回 `OutOfMemory`；`decode_rle` 在结构校验后、分配前限制展开样本 ≤ `MAX_RLE_SAMPLES = 16_777_216`（32 MiB），超限返回 `CodecError::TooLarge`；调用方仍负责 `mix(contribs, len)` 的 `len` 合理性 |
| 整数溢出 | Q31/gain/混音/时间换算 | `i64` 中间值 + 出口 clamp；`saturating_add`；`Rational::new` 与 `Tempo` 换算改用 `i128`/`u128` 并显式处理可表示范围；`Tempo::samples_per_beat` 的商超出 `u64` 时返回 `None` 而非截断；测试覆盖极值 |
| 本地 CAS 符号链接/非普通文件/大对象校验内存放大 | `LocalStore::open/contains/get/put/verify_object/verify_manifest/verify_all` | 用 `symlink_metadata` 拒绝符号链接、目录、设备等非普通对象文件（`NotRegularFile`）；`objects/`、`objects/<xx>/` 与 `tmp/` 必须是真实目录（`NotDirectory`），不跟随目录符号链接在根目录外读写；`verify_object`/`verify_manifest`/`verify_all` 与 `put` 去重校验按 64 KiB 分块流式重算 SHA-256，不按对象大小分配内存；`get` 用 `try_reserve_exact`，分配失败返回 `Io(OutOfMemory)`；CAS 根目录本身视为本地受信任路径 |
| 远端异常/恶意 HTTP 响应（控制字符注入终端/日志、零超时 panic、响应体分配失败 abort） | `HttpRemote::read_head` / `with_timeout` / `request` | 头部总长 ≤ 64 KiB、UTF-8 校验；状态行与每个头部行拒绝任何 Unicode 控制字符（含 ESC/C0/C1/DEL/制表符/裸 CR/LF），返回 `RemoteError::Protocol`，不把原始转义序列拼进 `Backend`/`Protocol` 错误文本；零超时在连接前返回 `RemoteError::Config`，不触发 `connect_timeout` panic；响应体用 `try_reserve_exact` 分配，失败返回 `RemoteError::Io(OutOfMemory)` 而非 abort |
| 本地 CLI 输入文件过大/特殊文件（OOM 或 FIFO 阻塞） | `yue hash` / `store put/verify` / `sign` / `verify-signature` / `remote` / `phys render` | `hash` 先检查普通文件再以 64 KiB 分块流式计算 SHA-256；其余整文件读入先检查元数据拒绝目录/设备/FIFO，按普通文件读取，统一上限 `MAX_CLI_INPUT_BYTES = 256 MiB`，用 `try_reserve` + `take(limit + 1)` 封顶，超限/分配失败返回错误而不 panic |
| SHA-256 实现错误 | `yue-bank` | NIST 三组向量 + 空串/长串测试 |
| 供应链 | Cargo 依赖 | 零运行时依赖；`Cargo.lock` 只含本仓库成员 |
| 恶意物理事件与深层 JSON / 非有限浮点边界 | C0 manifest / JSONL / `yue-pcm` | 契约要求拒绝 NaN/Inf、越界 frame、重复字段与非单位法线；手写 JSON 解析器限制嵌套深度 `MAX_JSON_DEPTH = 64`，超限返回 `JsonTooDeep`，防止递归栈溢出；`\uXXXX` 仅接受四个 ASCII 十六进制数字；`quantize`/`dither` 对 NaN/Inf 输入输出有限且 `[-1,1]` 内（NaN 归零、Inf 饱和、非有限抖动忽略） |

## 非威胁（明确不防）

- 侧信道、时序攻击（没有秘密数据）。
- 数字版权/水印（不做 DRM）。
- 恶意宿主注入（不做插件沙箱）。
- 音频内容本身的社会工程（不判断"这段声音是否骗人"）。

## 报告

- 私下联系维护者 `@bfxh`（GitHub profile 里的邮箱），不要先开 public issue。
- 48 小时内确认；7 天内给修复计划或说明不修。
- 修复后在本文件加一条"已修复"记录（不含利用细节），必要时发 GitHub Security Advisory。

## 已修复记录

- 2026-12-18：`Biquad::impulse_response(usize::MAX)` 直接 `Vec::with_capacity(n)` 会容量溢出 panic；现改用 `try_reserve_exact(n)`，不可分配时返回空向量并加回归测试。
- 2026-12-18：`LocalStore::verify_object`/`verify_manifest`/`verify_all` 与 `put` 去重校验此前用 `fs::read` 把整个对象读入内存（大对象/稀疏文件可致 OOM）；现改为 64 KiB 分块流式重算 SHA-256，`verify_manifest`/`verify_all` 不再分配对象大小缓冲；`get` 也改用元数据长度 + `try_reserve_exact`，分配失败返回 `Io(OutOfMemory)`。
- 2026-12-18：`yue-codec::write_wav` 输出缓冲与 `read_wav` 样本缓冲直接 `with_capacity`/`collect`，大但合法的长度在分配失败时 abort；现均用 `try_reserve_exact` 并映射为 `CodecError::OutOfMemory`。
- 2026-12-18：`decode_rle` 虽在结构校验后按实际总量 `try_reserve_exact`，但合法小字节流可用 65535 倍游程放大（约 1KB 输入声明 16M+ 样本）触发大额分配/展开 OOM；现新增 `MAX_RLE_SAMPLES = 16_777_216`（32 MiB），在结构校验后、分配前超限返回 `CodecError::TooLarge`，畸形输入仍优先返回 `BadMagic`/`BadLength`。
- 2026-12-18：`yue-pcm::quantize` 与 `dither` 对 NaN 输入执行 `clamp` 仍返回 NaN（非有限 `lsb` 也会污染输出），违反值域/有限输出契约；现 NaN 样本归零、Inf 饱和到 `[-1,1]`、非有限抖动按 0 处理并加回归测试。
- 2026-12-18：`yue-bank::Manifest::parse` 未限制单行长度与 Cue 数，且允许 Cue 名携带控制字符（可被日志/终端展示注入）；新增 `MAX_MANIFEST_LINE_BYTES = 4096`、`MAX_MANIFEST_CUES = 100_000` 并拒绝控制字符名（均返回 `BadLine(行号)`）。
- 2026-12-18：`yue-phys` 手写 JSON 的 `\uXXXX` 解析用 `u16::from_str_radix`，会接受 `+041` 之类带符号非法转义；现先校验恰好四个 ASCII 十六进制数字再解析。
- 2026-12-18：`HttpRemote` 读取 `Content-Length` 响应体用 `vec![0u8; len]`，默认 64 MiB 或配置大上限下分配失败会 abort 进程；现用 `try_reserve_exact` 并返回 `RemoteError::Io(OutOfMemory)`。
- 2026-12-18：`yue-cli` 的 `hash` 用 `fs::read` 整文件读入，`store put/verify`、`sign`、`verify-signature`、`remote`、`phys render` 的清单/密钥/签名/事件文件读取同样无界，超大文件或 `/dev/zero`、FIFO 可导致 OOM 或阻塞；现 `hash` 流式分块哈希，其余读取先检查普通文件元数据再 `open`，上限 `MAX_CLI_INPUT_BYTES = 256 MiB`，分配用 `try_reserve` 并封顶读取。
- 2026-12-18：`yue-codec::read_wav` 此前先 `File::open` 再检查元数据，Unix 上路径为 FIFO 时会先阻塞在 `open`；现改为 `open` 前先检查元数据拒绝非普通文件，`open` 后再核对一次，FIFO 用例验证不再阻塞。
- 2026-12-18：`yue-bank::HttpRemote::with_timeout(Duration::ZERO)` 把零超时传给 `TcpStream::connect_timeout`，标准库会 panic；现连接/请求前返回 `RemoteError::Config`，不再 panic。
- 2026-12-18：`yue-time::Tempo::samples_per_beat` 在极端慢速（如 `Rational::new(1, i64::MAX)`）下 `60 * sample_rate * den / num` 超出 `u64`，此前用 `as u64` 静默截断为错误样本数；现改用 `u64::try_from(...).ok()` 返回 `None`，`samples_per_bar` 随之返回 `None`。
- 2026-12-18：`yue-codec::read_wav` 此前用 `fs::read` 整文件读入且不设上限，超大文件或 `/dev/zero`、FIFO 等特殊路径可触发 OOM/阻塞；现只接受普通文件，元数据超过 `MAX_WAV_BYTES = 256 MiB` 直接返回 `CodecError::TooLarge`，并以 `try_reserve_exact` + `take(MAX_WAV_BYTES + 1)` 封顶读取（读取期间文件增长超限仍拒绝）。
- 2026-12-18：`yue-bank::HttpRemote::read_head` 把服务端可控的 reason 短语与非法状态行/头部行原样写入 `Protocol`/`Backend` 错误文本，CLI 打印到终端可注入 ANSI ESC 等控制序列；现拒绝含任何 Unicode 控制字符（含 ESC、C0/C1、DEL、制表符、裸 CR/LF）的响应状态行/头部行并返回 `Protocol`。
- 2026-12-18：`yue-graph` FIR 执行器在 `prepare_with_resampling` 中为每条异速率边分配的 `Resampler` 系数表与环形历史未计入 `MAX_WORK_SAMPLES`，多条边可叠出数 GB 内存；现于构造前精确记账（`Resampler::default_work_samples`），超限返回 `ExecError::ResourceLimit`，并让编译期 `fir_edge_plan` 使用不分配系数表的 `Resampler::plan_default`。
- 2026-12-18：`yue-bank::LocalStore` 只拒绝对象文件本身的符号链接，`objects/`、`objects/<xx>/`、`tmp/` 被替换为符号链接时仍可把读写引到根目录外；现用 `symlink_metadata` 校验目录为真实目录，违反时返回 `StoreError::NotDirectory`。
- 2026-12-18：`yue-graph` 执行器 `prepare` 只检查整数转换溢出，未限制 `max_base_block`、节点速率比与 `latency`/PDC 延迟线分配，小图可请求数 GB 工作缓冲或延迟线；新增 `MAX_BASE_BLOCK = 65536`、`MAX_WORK_SAMPLES = 16_777_216` 与 `ExecError::ResourceLimit`，在分配前统一记账拒绝。
- 2026-12-18：`yue-time` 在 `Rational::new(i64::MIN, ...)` 的 `.abs()`/符号翻转、`Tempo::bar_of_sample(0, ...)`、`sample_at` 零速度以及极端 `i128` 乘除会 panic；改用 `i128`/`u128` checked 运算并对不可表示有理数明确 panic、对退化/溢出换算返回 0/`u64::MAX`。
- 2026-12-18：`yue-bank::LocalStore` 的 `contains/get/put` 会跟随对象路径上的符号链接（如指向 `/dev/zero` 或外部文件）；改为 `symlink_metadata` 只接受普通文件，新增 `StoreError::NotRegularFile`。

- 2026-12-18：`yue-bank::parse_hex` 对字节长度为 64 的含多字节 UTF-8 字符串做非字符边界切片会 panic；改为按字节半字节解析，覆盖清单、PHYS checksum 与签名标签解析。
- 2026-12-18：`yue-phys` 手写 JSON 解析器缺少递归深度限制，深层嵌套数组可触发栈溢出；新增 `MAX_JSON_DEPTH = 64` 与 `PhysError::JsonTooDeep`，manifest 与 JSONL 事件共用该限制。
- 2026-12-18：`yue-cli render` 未校验时长/采样率上界，`write_wav` 未检查长度与 `byte_rate` 算术；`write_wav` 改为 checked 算术并新增 `CodecError::TooLarge`，CLI 限制 10,000,000 帧并拒绝 0 采样率、非有限或负时长。

## 支持版本

只有最新 tag 受支持；0.x 不做 backport。CI 在 Ubuntu/macOS/Windows 上跑测试，但**未做** sanitizer/fuzz；这是已知缺口（见 `docs/results/NEGATIVE.md`）。

## 安全相关设计约束

1. 所有 crate `#![forbid(unsafe_code)]`。
2. 解析器只返回 `Result`，不 `panic`、不 `unwrap` 外部输入。
3. 所有长度/索引转换用 `checked_*` 或显式范围检查。
4. 混音热路径不分配（M2 目标；M0 的 `Vec` API 标注离线）。
5. 内容哈希用 SHA-256；不使用 MD5/SHA-1。
