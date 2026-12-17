# 远端对象存储（Remote CAS）规范 v0

`yue-bank::remote` 给本地 CAS 提供一个**传输无关**的远端对象存储层，并附带一个只依赖
Rust 标准库的 HTTP/1.1 后端 `HttpRemote`。对象身份仍然是字节的 SHA-256；远端只是按
哈希键存取不可变字节的桶，不理解音频、不管理清单、不存储素材进仓库。

本规范是 **v0（实验性）**：路径布局与 HTTP 契约尚未冻结。

## 分层

```
yue-bank::remote
├── ObjectBackend      # 传输抽象：get / contains / put
├── RemoteStore<B>     # 完整性校验、清单级推拉、去重统计
└── HttpRemote         # 纯 std 的 HTTP/1.1 明文后端
```

- `ObjectBackend` 只搬字节，不在传输层验证哈希；`RemoteStore` 在拉取后重新计算
  SHA-256，只把校验通过的字节写入本地 CAS。
- 云厂商 SDK 适配器、共享目录适配器或测试内存后端都可以实现 `ObjectBackend`，
  不需要改 `RemoteStore` 与清单语义。

## 对象布局与 HTTP 契约

对象键为 64 位小写十六进制 SHA-256。HTTP 路径固定为：

```
<prefix>/objects/<哈希前 2 位>/<其余 62 位>
```

`prefix` 为空串或 `/bucket` 这样的规范路径（无尾斜杠）；`HttpRemote::new(address, prefix)`
会校验地址与前缀，拒绝控制字符、空白、`..` 段等非法输入。

请求（每个请求一条短连接，`Connection: close`）：

| 动作 | 方法 | 成功响应 | 说明 |
| --- | --- | --- | --- |
| 取对象 | `GET` | `200` + 字节体 | `404` 表示不存在；必须带 `Content-Length` |
| 探测存在 | `HEAD` | `200` | `404` 表示不存在；不读取响应体 |
| 上传 | `PUT` | `200` / `201` / `204` | 带 `Content-Length` 与 `Content-Type: application/octet-stream` |

请求头包含 `Host`、`User-Agent: yue-bank/0.1`、`Accept: application/octet-stream`；
配置令牌后附带 `Authorization: Bearer <token>`。令牌非空且只能包含可见 ASCII。

响应解析只接受 `HTTP/1.0`/`HTTP/1.1` 状态行与带冒号的头部；头部总长上限 64 KiB；状态行与每个
头部行拒绝 Unicode 控制字符（含 ESC、C0/C1、DEL、制表符与裸 CR/LF）以及 bidi/格式字符
（U+200B–U+200F、U+2028–U+202E、U+2060–U+2069、U+FEFF），错误文本不回显原始转义序列；
状态码必须是恰好 3 位 ASCII 数字，`Content-Length` 只接受非空 ASCII 数字串（拒绝 `+5`/`-5`/
尾随字符等宽松解析）；重复且冲突的 `Content-Length`、非 UTF-8 头部、未知版本、缺少
`Content-Length` 的 `200 GET` 均报 `RemoteError::Protocol`。**不支持** `Transfer-Encoding: chunked`、重定向、压缩编码或
`multipart`。非预期状态码报 `RemoteError::Backend`（含方法、路径、状态码与原因短语）。

默认连接/读写超时为 10 秒；默认单个响应体上限 64 MiB；两者可分别用
`with_timeout`、`with_max_body_bytes` 调整。零超时不会传给标准库的
`TcpStream::connect_timeout`（该调用会 panic），而是在连接/请求前返回
`RemoteError::Config`。声明长度超限时在分配前直接拒绝（`RemoteError::TooLarge`）。

## 推拉语义

- `push_object(local, hash)`：
  1. `local.get(hash)` 读取并重新校验本地对象（缺失/损坏直接失败，不上传）；
  2. `backend.contains(hash)` 为真则跳过，不覆盖远端（`contains`/`HEAD` 不验证内容；
     要确认远端字节正确，使用 `verify_remote_manifest`）；
  3. 否则 `backend.put(hash, bytes)`；`HttpRemote::put` 会再核对一次哈希。
- `pull_object(local, hash)`：
  1. 本地已有对象时先 `local.verify_object(hash)`，通过即跳过网络（`AlreadyLocal`）；
  2. 否则 `backend.get(hash)`；缺失报 `NotFound`；
  3. 重新计算 SHA-256，不一致报 `Corrupt`，**不写入本地**；
  4. 一致才 `local.put(bytes)`，返回 `Downloaded { bytes }`。
- `push_manifest` / `pull_manifest`：
  - 按哈希去重后逐对象处理，返回 `TransferReport { objects, transferred, skipped, bytes }`；
  - `push_manifest` 传输前先 `local.verify_manifest`，本地清单不完整则一个对象都不传；
  - `pull_manifest` 结束后再次 `local.verify_manifest`，核对每条 Cue 的哈希、存在性与字节数。
- `verify_remote_manifest`：逐唯一对象 `GET` 并校验哈希，再核对每条 Cue 的字节数，
  返回唯一对象字节总数；不写本地。

## 错误模型

`RemoteError` 区分：

- `Local(StoreError)`：本地 CAS 失败；
- `Io(io::Error)`：TCP/读写失败；
- `NotFound([u8; 32])`：远端缺少所需对象；
- `Corrupt { expected, actual }`：收到字节的哈希不等于请求哈希（或 `HttpRemote::put` 收到错误字节）；
- `SizeMismatch { hash, expected, actual }`：对象字节数与清单记录不一致；
- `Backend(String)`：非成功 HTTP 状态码或后端拒绝；
- `Protocol(String)`：响应格式错误或使用了未实现特性；
- `Config(String)`：地址、前缀、令牌非法；
- `TooLarge { limit, actual }`：响应体超过上限。

## 安全边界与不做的事

- **明文 HTTP**：不提供 TLS、证书校验、代理、HTTP/2 或连接池。只应用于本机回环、
  可信内网，或由本地 TLS 终结代理转发的场景；不要把 Bearer 令牌直接暴露在不可信网络。
- **没有云厂商签名**：Bearer 令牌只是简单头；不支持 AWS SigV4、重试、断点续传、
  分片上传、并发传输或带宽控制。
- **完整性 ≠ 真实性**：远端校验保证“拿到的字节匹配期望哈希”；期望哈希/清单的真实性
  仍由 `docs/specs/AUTH.md` 的清单签名或调用方信任根决定。`HttpRemote` 没有建模
  DNS 劫持、TLS 缺失或被篡改的服务器；服务器可以拒绝服务，但任何损坏字节都会被
  拒绝写入本地。
- **不覆盖既有对象**：`RemoteStore::push_object` 在 `contains` 为真时跳过；`HttpRemote`
  的 `PUT` 允许服务端用 `409` 拒绝覆盖不同内容（客户端报 `Backend` 错误）。
- **不保证**服务端的原子性、持久化、访问控制、配额或并发一致性；这些是后端部署责任。
- 不托管素材、不解析音频素材格式、不改变清单文本格式。

## 命令行

`yue remote` 只接受 `http://host[:port][/prefix]`（`https://` 明确拒绝，因为未实现 TLS）：

```bash
# YUE_REMOTE_TOKEN 可选，作为 Bearer 令牌
yue remote push <root> <url> <manifest>
yue remote pull <root> <url> <manifest>
yue remote check <url> <manifest>
```

输出：`push`/`pull` 打印
`ok objects=<n> transferred=<n> skipped=<n> bytes=<n>`；`check` 打印
`ok cues=<n> bytes=<n>`。错误写 stderr 并返回退出码 1；参数不足返回 2。

## 与形式化模型的关系

`proofs/Yue/Remote.lean` 在 `Yue.Bank` 的键值存储模型上定义 `casPull`（按哈希列表从远端
查值并写入本地，`casPut` 不覆盖已有键），证明：

- `casLookup_put_preserve_some`：对任意键写入不会破坏其他已存在键的绑定；
- `casLookup_pull_some`：拉取不会覆盖本地已有对象；
- `casLookup_pull_none_mem`：本地缺失且远端有对象、哈希在清单中时，拉取后能查回该对象；
- `casLookup_pull_present`：远端有清单中的对象时，拉取后本地一定存在该键。

模型**没有**覆盖 HTTP 报文解析、TCP 超时、SHA-256 计算与碰撞、响应体上限、令牌校验、
文件系统原子性、并发或 Rust 实现精化。详见 `docs/proofs/THEOREMS.md`。

## 测试覆盖

`yue-bank` 单元测试用本地回环 mock HTTP 服务器覆盖：带令牌的清单推拉往返与去重统计、
重复推拉跳过、损坏/缺失远端对象拒绝写入本地、远端清单字节数与哈希校验、本地损坏对象
拒绝上传、HTTP 401/409/超限/非法配置、本地/远端已存在时跳过网络、`put` 错误字节拒绝与冲突上传。
`yue-cli` 端到端测试用真实 `yue` 进程与 stub HTTP 服务器覆盖 `push`/`check`/`pull`/二次
`pull` 跳过与远端篡改检测，以及非法 URL/缺失清单错误。