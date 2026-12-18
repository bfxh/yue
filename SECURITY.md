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
| 畸形 WAV（越界 chunk、超大帧数、头部溢出、超大/特殊文件） | `read_wav` / `decode_wav` / `write_wav` | 严格边界检查，chunk 结束偏移与长度计算用 `checked_add`；`write_wav` 校验声道数/采样率并用 checked 算术限制 RIFF/u32 长度与 `byte_rate`（`Unsupported`/`TooLarge`），输出前在同目录写临时文件再 `rename` 替换目标（失败清理临时文件，避免 I/O 中途失败留下半截目标）；`read_wav` 在 `open` 前先用元数据拒绝目录/设备/FIFO（避免 Unix 上打开 FIFO 阻塞），只接受普通文件并拒绝零采样率；元数据超过 `MAX_WAV_BYTES = 256 MiB` 直接返回 `TooLarge`，并用 `take(MAX_WAV_BYTES + 1)` 封顶读取、`try_reserve_exact` 分配，文件增长超限仍拒绝；`decode_wav` 纯字节入口复用同一解析/上限/分配校验，并纳入 `fuzz` 的 `wav` 目标与种子语料 |
| 清单注入（重复 hash、坏行、非十六进制、非 ASCII 边界、超长行/超多 Cue/控制字符名、程序化构造的换行/空白名与非法 key id） | `Manifest::parse` / `try_to_text` / `to_text` / `ManifestSignature` | 逐行校验 64 hex，`parse_hex` 按字节解析而非 UTF-8 字符串切片，非 ASCII 输入安全返回 `None`；未知关键字/坏行返回 `BadLine`/`BadHash`；单行 ≤ `MAX_MANIFEST_LINE_BYTES = 4096` 字节、Cue 总数 ≤ `MAX_MANIFEST_CUES = 100_000`，Cue 名拒绝控制字符；`Manifest::try_to_text` 对空名/空白/控制字符/超长行/超 Cue 数返回 `BadLine`，`to_text` 校验失败返回空串；`ManifestSignature::try_to_text` 校验 `key_id`，`to_text` 对非法 `key_id` 返回空串，`sign`/`verify` 拒绝不可安全序列化的清单（`SignatureError::BadManifest`）；不 panic |
| 资源耗尽（巨大 `len` 传给滤波冲激响应/混音、超大 WAV、RLE 解压放大、图预分配放大、多条 FIR 边重采样器系数表叠加、语音池长期增长、FFT 长度溢出） | `Biquad::impulse_response(n)` / `mix`/`mix_slice`/`try_mix*` / `read_wav` / `decode_rle` / `Executor::prepare*` / `compile_exec_with_resampling` / `Pool::start` / `yue-fft` | `impulse_response(n)` 用 `try_reserve_exact(n)`，超大/不可分配 `n` 返回空向量不 panic；`mix`/`mix_slice` 经 `try_mix`/`try_mix_slice` 校验输入并把输出限制在 `MAX_MIX_SAMPLES = 16_777_216`，分配失败返回 `MixError::AllocationFailed` / 空向量；图执行器限制 `max_base_block ≤ MAX_BASE_BLOCK = 65536`，并把节点缓冲、延迟线、边暂存、FIR `fresh`/`pending` 以及每条 FIR 边的 `Resampler` 系数表与环形历史合计限制在 `MAX_WORK_SAMPLES = 16_777_216` 样本（分配前记账；超限返回 `InvalidBlockSize`/`ResourceLimit`）；图编译计划用不分配系数表的 `Resampler::plan_default`；`read_wav` 只接受普通文件且读取上限 `MAX_WAV_BYTES = 256 MiB`，样本缓冲分配失败返回 `OutOfMemory`；`decode_rle` 在结构校验后、分配前限制展开样本 ≤ `MAX_RLE_SAMPLES = 16_777_216`（32 MiB），超限返回 `CodecError::TooLarge`；语音池只无限保留活跃语音，非活跃语音保留超过 `MAX_RETAINED_VOICES = 4096` 时淘汰最旧 Stopped/Virtual；`fft`/`ifft` 分配用 `try_reserve_exact` 并返回 `FftError::AllocationFailed`，`next_pow_two` 用 `checked_next_power_of_two`，卷积溢出/分配失败返回空向量 |
| 整数溢出 | Q31/gain/混音/时间换算 | `i64` 中间值 + 出口 clamp；`saturating_add`；`Rational::new` 与 `Tempo` 换算改用 `i128`/`u128` 并显式处理可表示范围；`Tempo::samples_per_beat` 的商超出 `u64` 时返回 `None` 而非截断；测试覆盖极值 |
| 本地 CAS 符号链接/非普通文件/大对象校验内存放大 | `LocalStore::open/contains/get/put/verify_object/verify_manifest/verify_all` | 用 `symlink_metadata` 拒绝符号链接、目录、设备等非普通对象文件（`NotRegularFile`）；`objects/`、`objects/<xx>/` 与 `tmp/` 必须是真实目录（`NotDirectory`），不跟随目录符号链接在根目录外读写；`verify_object`/`verify_manifest`/`verify_all` 与 `put` 去重校验按 64 KiB 分块流式重算 SHA-256，不按对象大小分配内存；`get` 用 `try_reserve_exact`，分配失败返回 `Io(OutOfMemory)`；CAS 根目录本身视为本地受信任路径 |
| 远端异常/恶意 HTTP 响应（控制/格式字符注入终端/日志、宽松数字解析、零超时 panic、响应体分配失败 abort） | `HttpRemote::read_head` / `with_timeout` / `request` | 头部总长 ≤ 64 KiB、UTF-8 校验；状态行与每个头部行拒绝 Unicode 控制字符（含 ESC/C0/C1/DEL/制表符/裸 CR/LF）及 bidi/格式字符（U+200B–U+200F、U+2028–U+202E、U+2060–U+2069、U+FEFF），返回 `RemoteError::Protocol`，不把原始转义序列拼进 `Backend`/`Protocol` 错误文本；状态码必须恰好 3 位 ASCII 数字，`Content-Length` 只接受非空 ASCII 数字串；零超时在连接前返回 `RemoteError::Config`，不触发 `connect_timeout` panic；响应体用 `try_reserve_exact` 分配，失败返回 `RemoteError::Io(OutOfMemory)` 而非 abort |
| 本地 CLI 输入文件过大/特殊文件（OOM 或 FIFO 阻塞） | `yue hash` / `store put/verify` / `sign` / `verify-signature` / `remote` / `phys render` | `hash` 先检查普通文件再以 64 KiB 分块流式计算 SHA-256；其余整文件读入先检查元数据拒绝目录/设备/FIFO，按普通文件读取，统一上限 `MAX_CLI_INPUT_BYTES = 256 MiB`，用 `try_reserve` + `take(limit + 1)` 封顶，超限/分配失败返回错误而不 panic |
| SHA-256 实现错误 | `yue-bank` | NIST 三组向量 + 空串/长串测试 |
| 供应链 | Cargo 依赖 | 零运行时依赖；`Cargo.lock` 只含本仓库成员 |
| 恶意物理事件与深层 JSON / 非有限浮点边界 / 渲染分配 | C0 manifest / JSONL / `yue-pcm` / `render_impulses` | 契约要求拒绝 NaN/Inf、越界 frame、重复字段与非单位法线；手写 JSON 解析器限制嵌套深度 `MAX_JSON_DEPTH = 64`，超限返回 `JsonTooDeep`，防止递归栈溢出；事件单行 ≤ `MAX_EVENT_LINE_BYTES = 64 KiB`（`EventLineTooLong`）、总条数 ≤ `MAX_EVENTS = 1_000_000`（`TooManyEvents`）；`render_impulses` 的累加/输出缓冲用 `try_reserve_exact`，失败返回 `OutOfMemory`；`\uXXXX` 仅接受四个 ASCII 十六进制数字；`quantize`/`dither` 对 NaN/Inf 输入输出有限且 `[-1,1]` 内（NaN 归零、Inf 饱和、非有限抖动忽略） |

## 非威胁（明确不防）

- 侧信道、时序攻击（没有秘密数据）。
- 本地文件路径在“元数据检查→打开”之间的并发替换竞态（纯安全 Rust、零依赖下无法跨平台使用 `O_NONBLOCK` 彻底消除）；本地输入路径按本地用户可信处理，下载/远端路径主要由 `HttpRemote` 字节上限防护。
- 数字版权/水印（不做 DRM）。
- 恶意宿主注入（不做插件沙箱）。
- 音频内容本身的社会工程（不判断"这段声音是否骗人"）。

## 报告

- 私下联系维护者 `@bfxh`（GitHub profile 里的邮箱），不要先开 public issue。
- 48 小时内确认；7 天内给修复计划或说明不修。
- 修复后在本文件加一条"已修复"记录（不含利用细节），必要时发 GitHub Security Advisory。

## 已修复记录

- 2026-12-18（工程加固）：新增 `fuzz/` 四个 cargo-fuzz 目标与零依赖确定性 `parser_fuzz_smoke`；新增 `yue-abi` 安全 C ABI 导出、`interop/phys-c1/yue_phys_abi.h` 与 `scripts/check_c_abi.sh`；新增 `yue-codec::opus` 配置约束与 fail-closed 骨架；新增 `yue-bench` 基准与 CI 回归冒烟；Lean 补 Voice 保留上限/id 回绕、mix 长度上限与 PHYS 事件上限模型（346 条定理）。
- 2026-12-18（工程加固续）：`fuzz/corpus/` 提交 4 目标共 28 个种子文件，`parser_fuzz_smoke` 增加 `committed_fuzz_seed_corpus_is_exercised` 回归；CI 新增 `fuzz-run` 对 4 目标带语料短时运行。`scripts/check_bshsq_abi.sh` 完成 `yue-abi` 静态库与 BSHSQ `7ca6734` `vxl-phys-acoustics` 桥接库的实际链接冒烟。Lean 新增 `Yue.Http`（响应头控制/格式字符与三位状态码边界）、`Yue.Abi`（C ABI 错误码映射）及 `Yue.Voice` 淘汰顺序细化（21 模块、371 条定理）。
- 2026-12-18（工程加固续二）：`yue-codec::decode_wav` 提供纯字节 WAV 解析并纳入 `fuzz` 的 `wav` 目标；新增 `frame` fuzz 目标覆盖 `PcmFrameDecoder` 与 `LossyDecoder<ImaAdpcmBackend>`/`conceal_into`；语料扩至 6 目标 42 个文件。Lean 新增 `Yue.AbiDecode`（23 条，C1 64 字节解码错误优先级与成功前置条件，浮点部分为抽象谓词），共 22 模块、394 条定理。
- 2026-12-18（工程加固续三）：Lean 新增 `Yue.FrameWire`（26 条，YFR1 26 字节头、配置/载荷长度、截断/尾随、抽象 CRC 与序号检查的短路优先级），`frame_wire.rs` 用多错叠加包锁定偏移与拒绝顺序；共 23 模块、420 条定理、303 个 `#[test]`。
- 2026-12-18（工程加固续五）：修复 `Tempo::sample_at` 极端参数下 `i128` 中间乘法溢出误饱和（改 `i128` 快速路径 + 256 位精确二分，仅真实结果超 `u64` 饱和），`time_exact.rs` 加入回归；Lean 新增 `Yue.Crc32`（29 条，显式 IEEE CRC32 递推/标准向量/线性/单比特检错与帧容器桥接）、`Yue.FrameState`（25 条，YFR1/YLA1/conceal/编码状态机无副作用与 `u32::MAX` 回绕）、`Yue.FrameConfig`（15 条，配置边界与载荷上界）并扩展 `Yue.Time` 到任意 `beat`/`tick` 与溢出见证；新增 `frame_state.rs`、`frame_config.rs` 一致性测试；fuzz 扩至 9 目标 48 个种子（新增 voice/graph/resample）；共 27 模块、541 条定理、311 个 `#[test]`（全仓 312 passed）。
- 2026-12-18（工程加固续六）：本轮未发现新的运行时漏洞，围绕数值与状态边界补强模型、测试与 fuzz：新增 `Yue.AdpcmState`（21 条，IMA 步长表界/增量界/`i16` 饱和/任意 nibble 序列保持）、`Yue.GraphTopo`（23 条，拓扑序/可达无环/最长路径/汇点总延迟）、`Yue.ResampleFir`（21 条，257 抽头点积 `i128` 界/削波 `i32` 界/常值增益/分块与 flush 调度），`Yue.Time` 扩至 26 条（任意拍/分拍反推 `{bar, bar+1}` 与边界充要条件）；新增 `BigU` 大整数时间对拍、IMA 穷举/随机参考对拍、随机图 DFS/最长路 oracle、FIR 极值与运行中输出数测试；新增状态化 `frame_codec` fuzz 目标并扩展 graph/resample/phys 目标，语料扩至 10 目标 58 个文件；共 30 模块、614 条定理、321 个 `#[test]`（全仓 322 passed）。

- 2026-12-18（工程加固续四）：Lean 新增 `Yue.LossyDecode`（41 条，YLA1 解码容器错误→序号→IMA 载荷长度短路优先级、`ceil(sampleCount/2)` 载荷边界与成功前置条件），`lossy_decode.rs` 用多错叠加包与合法容器/载荷组合锁定优先级；`manifest` fuzz 目标加入 `ManifestSignature::parse`；共 24 模块、461 条定理、305 个 `#[test]`。

- 2026-12-18：`yue-phys::parse_events` 对事件 JSONL 无行长度/条数上限，256 MiB 输入可放大成大量事件对象；新增 `MAX_EVENT_LINE_BYTES = 64 KiB` 与 `MAX_EVENTS = 1_000_000` 及对应错误 `EventLineTooLong`/`TooManyEvents`。`render_impulses` 的 `vec![0i64; len]` 与 `collect` 改为 `try_reserve_exact`，失败返回 `PhysError::OutOfMemory`。
- 2026-12-18：`yue-graph::Executor::process_block` 在检查 `out` 容量和源样本范围之前就改写 `starts`/`lens`，违反“可预检错误返回前不修改状态”；改为所有预检通过后再提交块范围并加断言测试。
- 2026-12-18：`Manifest::to_text` / `ManifestSignature::to_text` 对程序化构造的换行/空白/控制字符名与非法 `key_id` 没有校验，可生成额外行注入；新增 `try_to_text`（`ManifestError::BadLine` / `SignatureError::BadKeyId`），`to_text` 非法时返回空串；`sign`/`verify` 改为拒绝/不验证无法安全序列化的清单（`SignatureError::BadManifest`）。
- 2026-12-18：`yue-voice::Pool` 每次 `start` 永久保留所有 Stopped/Virtual 语音且 `next_id += 1` 到 `u32::MAX` 会溢出 panic；新增 `MAX_RETAINED_VOICES = 4096`，超限时淘汰最旧 Stopped（没有则最旧 Virtual）；id 分配在 `u32::MAX` 后回绕到 1 并跳过仍在使用的 id；加保留上限与回绕回归测试（Lean 模型仍未建模该淘汰/回绕实现细节）。
- 2026-12-18：`yue-mix::mix`/`mix_slice` 不校验路数/增益/样本且直接按任意 `len` 分配，`mix(&[], usize::MAX)` 可触发容量溢出 panic，非法输入还可能让 `i64` 累加溢出；新增 `MAX_MIX_SAMPLES = 16_777_216`、`try_mix`/`try_mix_slice`（校验路数/唯一 id/范围与长度，分配失败返回 `MixError::AllocationFailed`），`mix`/`mix_slice` 失败时返回空串向量不 panic。
- 2026-12-18：`yue-fft::fft`/`ifft` 的 `vec!`/`collect` 分配失败会 abort，`next_pow_two` 在极端长度下溢出；改用 `checked_next_power_of_two`、`try_reserve_exact` 与新增 `FftError::AllocationFailed`，卷积长度溢出/分配失败返回空向量。
- 2026-12-18：`yue-codec::write_wav` 直接 `fs::write` 在 I/O 中途失败可能留下半截目标文件；改为同目录临时文件写完 + `rename` 替换（失败清理临时文件）。`read_wav` 拒绝零采样率文件（`Unsupported`）。
- 2026-12-18：`HttpRemote::read_head` 状态码与 `Content-Length` 使用宽松 `parse` 会接受 `+200`/`+5`/`-5`，头部只过滤 Unicode Cc 控制字符未过滤 bidi 格式字符；现状态码要求恰好 3 位 ASCII 数字、`Content-Length` 仅非空 ASCII 数字，并拒绝 U+200B–200F / U+2028–202E / U+2060–2069 / U+FEFF。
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

只有最新 tag 受支持；0.x 不做 backport。CI 在 Ubuntu/macOS/Windows 上跑测试，并新增 Ubuntu nightly ASan 解析器冒烟、`cargo-fuzz` 四目标构建与带提交语料的每目标 15 秒短时运行；fuzz 仍非长时间持续运行，属持续加固项（见 `docs/results/NEGATIVE.md`）。

## 安全相关设计约束

1. 除 `yue-abi` 为 C 导出使用 `#![deny(unsafe_code)]` 且仅允许两个导出函数上的 `#[unsafe(no_mangle)]` 属性外，所有 crate `#![forbid(unsafe_code)]`；`yue-abi` 无任何 `unsafe` 块或函数，仓库治理脚本强制检查。
2. 解析器只返回 `Result`，不 `panic`、不 `unwrap` 外部输入。
3. 所有长度/索引转换用 `checked_*` 或显式范围检查。
4. 混音热路径不分配（M2 目标；M0 的 `Vec` API 标注离线）。
5. 内容哈希用 SHA-256；不使用 MD5/SHA-1。
