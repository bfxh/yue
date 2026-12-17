# 本地内容寻址存储（Local CAS）规范 v0

`yue-bank::LocalStore` 是 `yue` 的第一方本地后端。它只存字节，不理解音频格式；
对象身份是字节的 SHA-256。本布局目前是 **v0（实验性）**，尚未纳入跨版本兼容承诺；
一旦冻结，任何布局改动都需要 ADR。

## 目录布局

```
<root>/
├── objects/
│   └── <ab>/                 # 哈希前 2 位小写十六进制
│       └── <其余 62 位>       # 不可再分，不带扩展名
└── tmp/                      # 写入暂存；正常返回后不留文件
```

- 哈希是 64 位小写十六进制（SHA-256，32 字节）。
- `objects/` 下只允许 `xx/<62 位>` 两层结构；其他条目（文件、符号链接、大写十六进制、
  长度不对的目录名/文件名）在 `verify_all` 中报 `StoreError::InvalidObjectName`。
- `contains` / `get` / `put` 只接受对象文件本身是普通文件：符号链接、目录、设备等非普通
  文件返回 `StoreError::NotRegularFile(path)`，不跟随链接读取或覆盖目标。
- `objects/`、`objects/<xx>/` 与 `tmp/` 必须是真实目录：`open`、`contains`/`get`/`put`、
  临时文件创建与 `verify_all` 都会用 `symlink_metadata` 检查，遇到目录符号链接或非目录条目
  返回 `StoreError::NotDirectory(path)`，避免把读写引到 CAS 根目录外。
- 空字节是合法对象，哈希为
  `e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855`。

## 写入语义（`put`）

1. 计算 `hash = SHA-256(bytes)`。
2. 目标已存在：读回并重新哈希。
   - 一致：去重成功，返回 `hash`；
   - 不一致：返回 `StoreError::Corrupt { expected, actual }`，**不覆盖、不修补**已有文件。
3. 目标不存在：写入 `tmp/<hash>.<pid>.<counter>.tmp`，`sync_all` 后原子改名为目标对象。
   失败时尽量删除暂存文件；若此时目标已被并发写入者放好且校验通过，则视为成功。
4. 同一内容重复写入只保留一个对象。

**不承诺**：目录 `fsync`、跨主机/网络文件系统一致性、崩溃后 `tmp/` 自动清理、并发压力下的
性能指标。进程崩溃遗留的暂存文件不影响 `verify_all`（它只扫描 `objects/`），但目前不会自动删除。

## 读取与校验

- `get(hash)`：读取对象并重新计算 SHA-256；不信任文件名。缺文件返回 `NotFound(hash)`，
  字节不符返回 `Corrupt { expected: hash, actual }`。
- `verify_object(hash)`：流式读取文件并重算 SHA-256，返回字节数，不把整个对象读入内存。
- `verify_manifest(manifest)`：对清单每条 Cue 调用 `verify_object`（流式校验），再核对 `Cue::bytes`；
  哈希错报 `Corrupt`，缺失报 `NotFound`，字节数不符报 `SizeMismatch`。
- `verify_all()`：扫描 `objects/`，校验每一个对象，按哈希升序返回 `StoredObject { hash, bytes }`。

`put` 的“已存在则校验”和 `get` 的重新哈希让损坏对象在读取时就暴露；但这是**完整性**，
不是**真实性**：只有拿到可信的期望哈希时才有意义。清单的真实性由分离式 HMAC-SHA256 签名提供
（见 `docs/specs/AUTH.md`）；它使用对称密钥，不提供公钥可验证性或防重放。

## 并发与错误模型

- 单进程多线程、以及同机进程间对同一内容的并发写入，依赖“完整暂存 + 原子改名”；
  不保证并发 `verify_all` 与 `put` 之间的目录快照一致。
- 除 `StoreError` 中的 `NotFound` / `Corrupt` / `SizeMismatch` / `InvalidObjectName` /
  `NotRegularFile` / `NotDirectory` 外，文件系统错误统一包在 `StoreError::Io`。
- 没有锁、没有引用计数、没有垃圾回收；删除对象只能直接操作文件系统（当前不提供 API）。

## 与其他组件的边界

- 清单文本格式（`cue <name> <hash> <bytes>`）由 `Manifest::parse` / `to_text` 负责，
  本地 CAS 不改动该格式。`Manifest::parse` 限制单行 ≤ `MAX_MANIFEST_LINE_BYTES = 4096`
  字节、Cue 总数 ≤ `MAX_MANIFEST_CUES = 100_000`，并拒绝 Cue 名中的控制字符（均返回
  `ManifestError::BadLine(行号)`）。`Manifest::try_to_text` 对程序化构造的清单执行同样的
  安全序列化校验（空名、空白、控制字符、超长行、超 Cue 数返回 `BadLine`），`to_text` 在
  校验失败时返回空串以避免注入；`ManifestSignature::try_to_text` 校验 `key_id`，非法时
  `to_text` 返回空串，签名/验证拒绝不可安全序列化的清单（`SignatureError::BadManifest`）。
- 仓库不存放素材本体；本地 CAS 根目录是运行时数据，不属于仓库。
- 客户端命令：`yue store put <root> <file>`、`get <root> <hash> <out>`、
  `check <root>`、`verify <root> <manifest>`。
- 远端对象存储（`ObjectBackend` 抽象、`RemoteStore` 校验推拉、纯 HTTP/1.1 `HttpRemote` 与
  `yue remote` 命令）见 `docs/specs/REMOTE.md`；远端只是按同一内容哈希存取字节，不改变本地布局。

## 与形式化模型的关系

`proofs/Yue/Bank.lean` 只把存储建模为键 → 字节列表的映射，证明：

- 写入缺失键后可查回；
- 写入已存在键不覆盖旧值；
- 写入不影响其他键；
- 重复写入幂等；
- 每次写入最多增加一个条目；
- 无重复键不变量在写入后保持。

该模型**没有**覆盖 SHA-256、目录布局、`tmp` 文件、原子改名、`fsync`、并发、IO 错误，
也没有对 Rust 实现做精化证明。详见 `docs/proofs/THEOREMS.md`。
