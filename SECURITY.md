# 安全与威胁模型

## 范围

`yue` 处理的是**不可信输入**：外部 WAV、清单文件、未来的物理事件 JSONL。它不处理网络、鉴权、加密（除了 SHA-256 内容哈希），也不执行第三方代码。

## 资产

- 进程内存安全（Rust，`forbid(unsafe_code)`）。
- 整数/缓冲区边界（解析器、重采样、混音）。
- 内容哈希的碰撞抵抗（SHA-256）。
- 可用性（恶意文件导致 OOM/panic 也是缺陷）。

## 威胁

| 威胁 | 入口 | 缓解 |
| --- | --- | --- |
| 畸形 WAV（越界 chunk、超大帧数、头部溢出） | `read_wav` / `write_wav` | 严格边界检查，chunk 结束偏移与长度计算用 `checked_add`；`write_wav` 校验声道数/采样率并用 checked 算术限制 RIFF/u32 长度与 `byte_rate`（`Unsupported`/`TooLarge`），错误返回 `CodecError`，不 panic、不写部分文件。整文件读入内存，M0 未设大小上限（已知缺口） |
| 清单注入（重复 hash、坏行、非十六进制、非 ASCII 边界） | `Manifest::parse` | 逐行校验 64 hex，`parse_hex` 按字节解析而非 UTF-8 字符串切片，非 ASCII 输入安全返回 `None`；未知关键字/坏行返回 `BadLine`/`BadHash`；不 panic。M0 未设行长上限（已知缺口） |
| 资源耗尽（巨大 `len` 传给混音、超大 WAV） | `mix(contribs, len)` / `read_wav` | 调用方负责 `len` 合理性；M2 执行器加最大块长；M0 的 WAV 读取无大小上限 |
| 整数溢出 | Q31/gain/混音 | `i64` 中间值 + 出口 clamp；`saturating_add`；测试覆盖极值 |
| SHA-256 实现错误 | `yue-bank` | NIST 三组向量 + 空串/长串测试 |
| 供应链 | Cargo 依赖 | 零运行时依赖；`Cargo.lock` 只含本仓库成员 |
| 恶意物理事件与深层 JSON | C0 manifest / JSONL | 契约要求拒绝 NaN/Inf、越界 frame、重复字段与非单位法线；手写 JSON 解析器限制嵌套深度 `MAX_JSON_DEPTH = 64`，超限返回 `JsonTooDeep`，防止递归栈溢出 |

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
