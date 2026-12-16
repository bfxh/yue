# 清单签名规范 v0（HMAC-SHA256）

`yue-bank` 提供分离式清单签名：对 [`Manifest::to_text`] 的规范文本计算 HMAC-SHA256，
输出一个独立的三行文本文件。它解决的是**真实性**的一部分：持有共享密钥的一方能确认
清单没有被改动；它不替代内容寻址的完整性校验（对象读回仍然重新计算 SHA-256）。

## 密码学原语

- SHA-256：流式 `Sha256`（`new` / `update` / `finalize`），内部固定缓冲、不分配。
  一次性 `sha256(data)` 等价于一次 `update` 后 `finalize`；分块方式不影响摘要。
- HMAC-SHA256（RFC 2104）：`hmac_sha256(key, message)`；密钥超过 64 字节先做 SHA-256，
  否则右侧补零到 64 字节；ipad `0x36`、opad `0x5c`；计算过程零堆分配。
- 校验：`verify_hmac_sha256(key, message, tag)` 对固定 32 字节逐字节异或累加后判断是否全零，
  不因首个不同字节提前返回。这是**尽力而为的常数时间比较**；编译器/CPU 是否保持恒定耗时
  不在形式化保证内。
- 测试向量：SHA-256 用 NIST 三组向量（外加流式分块对拍）；HMAC-SHA256 用 RFC 4231
  用例 1、2、3、4、6、7（含超过块大小的密钥）。

## 被签名的消息

```
message = "yue.manifest.v1\n" || key_id || "\n" || Manifest::to_text()
```

- 域分隔前缀 `MANIFEST_SIG_DOMAIN` 避免同一密钥在其他协议中的 HMAC 被拿来做清单签名。
- `key_id` 被纳入 MAC，因此改动签名文件里的 `key-id` 行会使验证失败（密钥相同也不通过）。
- `Manifest::to_text()` 是规范形式：`# yue bank v1\n` 头加每条 `cue <name> <64位hex> <bytes>\n`。
  因此清单文件的注释、空行与多余空白不在 MAC 覆盖内（解析后规范文本相同则签名仍有效）；
  任何 Cue 的名字、哈希或字节数变化都会使验证失败。

## 签名文本格式

```
yue-manifest-signature-v1
key-id <key_id>
tag <64位小写十六进制>
```

- 第一行必须是精确的 `yue-manifest-signature-v1`；未知版本拒绝。
- `key_id`：1..=64 字节，只允许 ASCII 字母数字与 `.` `_` `-` `:` `/`；非秘密，仅用于选择验证密钥。
- `tag`：32 字节 HMAC，十六进制 64 位；通过 `parse_hex` 解析。
- 只允许这三行，截断或末尾多余行都返回 `SignatureError`。

## API

```rust
use yue_bank::{Manifest, ManifestSignature};

let manifest = Manifest::parse(text)?;
let sig = ManifestSignature::sign("release-2026", key_bytes, &manifest)?;
let text = sig.to_text();
let parsed = ManifestSignature::parse(&text)?;
assert!(parsed.verify(key_bytes, &manifest));
```

- `ManifestSignature::sign`：空密钥返回 `SignatureError::EmptyKey`；非法 key id 返回
  `SignatureError::BadKeyId`。
- `ManifestSignature::verify`：任何不匹配（含空密钥、非法 key id、标签不等）一律返回 `false`。
- `ManifestSignature::parse`：解析失败返回 `SignatureError`（`BadHeader` / `MissingLine` /
  `BadKeyIdLine` / `BadKeyId` / `BadTag` / `ExtraLine`）。

## CLI

```bash
yue sign <manifest> <key-id> <key-file> <sig-out>
yue verify-signature <manifest> <sig-file> <key-file>
```

- `sign` 读取清单并规范解析后写签名文件，成功打印 `signed key-id=<id> tag=<hex>`。
- `verify-signature` 成功打印 `ok key-id=<id> cues=<n>`；失败返回退出码 1。
- 密钥从文件读取原始字节（不按十六进制解码），空文件视为非法。

## 安全边界（必须读）

- **对称密钥**：签名与验证都需要同一密钥。持有密钥的任何一方都能生成有效签名，
  因此不提供公钥可验证性、不可否认性或密钥轮换协议；密钥分发/保管/撤销不在本库范围。
- **算法安全性未形式化**：Lean 没有证明 SHA-256 的抗碰撞性、HMAC 的 PRF/不可伪造性，
  也没有证明 Rust 字节实现与 FIPS 180-4 / RFC 2104 的逐位等价；只由标准测试向量与
  流式/分块对拍覆盖。
- **常数时间未形式化**：Lean 只证明比较模型的返回值语义（相等当且仅当序列相等），
  不证明执行时间与输入无关。
- **不防重放/回滚**：签名文件不含时间戳、序列号或版本链；旧清单+旧签名重放不在防护范围。
- **不覆盖密钥管理**：不提供密钥派生、加密存储、硬件密钥或证书链。

## 与形式化模型的关系

`proofs/Yue/Auth.lean` 把固定字节序列的常数时间比较建模为整数累加器 `ctEqAux`：
相等位置不累加、不等位置加一、长度不一致在尾部加一；证明累加器为 0 当且仅当两个序列相等，
并证明 `verifyTag` 返回 `true` 当且仅当标签与期望相等。它**不**建模 HMAC 本身、
SHA-256 压缩函数或任何计算时间。详见 `docs/proofs/THEOREMS.md`。
