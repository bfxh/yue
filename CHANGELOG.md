# 变更记录

格式遵循 [Keep a Changelog](https://keepachangelog.com/zh-CN/1.1.0/)，版本号遵循 SemVer（0.x 期间 API 可变，数据契约按语义管理）。

## [Unreleased]

### 新增

- `yue-mix`：`mix_into` / `mix_slice_into`（零堆分配，写入调用方缓冲区）、`MixError`、`MAX_VOICES = 64`。写入前校验严格递增 `id`、路数上限与 Q31 范围，失败时不改动 `out`；固定种子 200 组与 `mix`/`mix_slice` 逐样本对拍。
- Lean：`Yue.Time`（5 条定理）——小节边界样本号模型 `sampleAtBar` 的单调性、严格递增、`barOfSample (sampleAtBar b) = b` 等。
- Lean：`Yue.Rle`（4 条定理）——`spanEq` 剩余不增长与还原性质，列表级 `expand (runs xs) = xs` 往返。
- `yue-mix` 新增 7 个测试（全仓共 108 个 `#[test]`）。

### 变更

- 同步 `docs/specs/MIXING.md`、`docs/specs/TIME.md`、`docs/proofs/THEOREMS.md`、`proofs/README.md`、`README.md`：新接口、35 条定理与未建模边界。
- `mix`/`mix_slice` 仍为离线分配接口；零分配入口已可用，M2 图执行器接线仍在路线图中。

## [0.1.0] - 2026-12-09

M0：可验证的音频底座。

### 新增

- **14 个 crate**：`yue-core`、`yue-pcm`、`yue-time`、`yue-filt`、`yue-fft`、`yue-codec`、`yue-graph`、`yue-mix`、`yue-voice`、`yue-event`、`yue-bank`、`yue-doctor`、`yue-cli`、`yue-conformance`。
- **Q1.30 定点**：`Q31`、饱和加、Q31 增益、i16 映射、`is_no_clip`/`clip`。
- **PCM**：i16 ↔ f32、量化、XorShift32 确定性抖动、三角 dither、μ-law。
- **时间**：有理数速度、小节/拍/分拍 → 样本（ceil 语义）、样本 → 小节。
- **滤波**：Biquad（转置直接 II 型）、稳定三角形判据、RBJ 低通、单极点。
- **FFT**：DFT/IDFT、迭代基 2 FFT、`ifft` 共轭技巧、FFT 卷积与直接卷积对拍。
- **编码**：16-bit PCM WAV 读写、`YRL1` RLE 编码。
- **图**：Kahn 拓扑排序、环检测、到达时刻传播、PDC 补齐、总延迟。
- **混音**：按 `id` 升序、`i64` 累加、出口饱和、分段一致。
- **语音池**：虚拟化、严格低优先级抢占、活动/虚拟计数。
- **事件**：4 状态 × 3 命令穷举转移。
- **内容身份**：自带 SHA-256（NIST 向量通过）、清单解析、去重率。
- **诊断**：三值链路、第一处非 `Active`、原因码、`explain`。
- **CLI**：`hash` / `info` / `render` / `doctor`。
- **Lean 4 证明**：5 个模块、26 个定理（`proofs/`），无 `sorry`、无自定义 `axiom`。
- **测试**：101 个（含 7 个随机化一致性套件、6 个 CLI 端到端用例）。
- **CI/治理**：fmt、clippy、test、doc、Lean、仓库策略检查；CODEOWNERS、PR 模板、ADR。

### 已知缺口

- `mix`/`mix_slice` 返回 `Vec`，是离线 API，不是硬实时接口（M2 改 `mix_into`）。
- 主混音是 Q31，但滤波/FFT 仍是浮点，未定点化。
- Lean 定理只覆盖整数抽象，**没有** f32/Q31 精化证明。
- 与 PHYS-AUDIO 只定义 C0 数据契约，C1 对拍未开始。
- 未做 fuzz/sanitizer；随机化测试是固定种子属性测试。
- 未发布到 crates.io。

### 安全

- 所有 crate `#![forbid(unsafe_code)]`；零运行时第三方依赖。
- WAV/清单解析返回 `Result`，不 panic；SHA-256 用 NIST 向量校验。
