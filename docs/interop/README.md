# 对 PHYS-AUDIO 的 C0 提交材料

本目录存放向 PHYS-AUDIO 仓库提交 **C0 数据契约** issue / PR 的现成材料。当前状态：**C0 issue 已提交到 `bfxh/BSHSQ#325`（物理音频侧即 `vxl-phys-acoustics` / A6 离线音频渲染），文档/测试向量 PR `bfxh/BSHSQ#326` 已合入 `main`（squash `acafcc349d3ee38cd4b00da05088eebb49d6bab2`）；C0 golden 校验已在 BSHSQ checkout 中复跑通过；C1 参考渲染入口已通过 BSHSQ `7ca6734` 合入 `main`，4 个合法 golden 的联合 WAV 对拍逐字节一致、`bad_normal` 双方拒绝。**

## 文件与去向

| 本仓库文件 | 提议在对方仓库的位置 | 说明 |
| --- | --- | --- |
| `docs/interop/yue-c0.md` | `docs/interop/yue-c0.md` | 独立 C0 契约文本，不含 `yue` 内部实现细节 |
| `interop/phys-c0/golden/impulse_unit.jsonl` | `tests/golden/impulse_unit.jsonl` | 单脉冲 golden |
| `interop/phys-c0/golden/impulse_delayed.jsonl` | `tests/golden/impulse_delayed.jsonl` | 延迟 480 帧 |
| `interop/phys-c0/golden/impulse_double.jsonl` | `tests/golden/impulse_double.jsonl` | 同帧两条事件 |
| `interop/phys-c0/golden/impulse_silent.jsonl` | `tests/golden/impulse_silent.jsonl` | 零能量 |
| `interop/phys-c0/golden/impulse_bad_normal.jsonl` | `tests/golden/impulse_bad_normal.jsonl` | 必须拒绝的非单位法线 |
| `interop/phys-c0/validate_c0.py` | `scripts/validate_c0.py`（或 `tests/`） | 最小解析/校验脚本，仅 Python 标准库 |

这些 golden 与 `crates/yue-conformance/tests/golden/phys/*/events.jsonl` 逐字节一致；本仓库的 `yue-phys` 测试验证同一组数据。

## Issue 草稿

标题：`C0 proposal: impulse event JSONL contract for yue interop`

正文：

> `yue`（https://github.com/bfxh/yue）是音频后端底座，不实现物理建模。我们希望消费 PHYS-AUDIO 输出的离散 Impulse 事件，并提出一份只约束数据格式与拒绝规则的 C0 契约（`docs/interop/yue-c0.md`），不改动任何物理代码，也不要求本文仓库引入 Rust 或任何新依赖。
>
> 随附 5 个纯文本 golden 向量与一个仅用 Python 标准库的最小校验脚本（只解析/校验/拒绝，不渲染）。如果方向合适，我们可以开一个只含文档与测试向量的 PR；字段命名或约束有不合适的地方以 PHYS-AUDIO 为准调整。
>
> C0 只要求双方对同一份 JSONL 有一致的接受/拒绝；渲染对拍（C1）是后续独立阶段。

## PR 草稿

标题：`docs: add C0 impulse event contract and golden vectors`

正文要点：

- 只新增 `docs/interop/yue-c0.md`、`tests/golden/impulse_*.jsonl` 与 `scripts/validate_c0.py`，不改动物理实现。
- 契约版本 `v=1`：JSONL 事件（`v/frame/position/normal/energy/material`）+ `manifest.json`（`v/sample_rate/channels/frame_count/source/checksum/delay_samples`）。
- 拒绝规则：未知版本、重复已知字段、帧越界、非有限数、能量越界、非单位法线、帧号降序、校验和不匹配。
- 验证方式：`python3 scripts/validate_c0.py --self-test tests/golden`（4 通过 + `impulse_bad_normal` 拒绝）。
- 字段若需调整（例如能量单位、`channels` 范围），请直接在 PR 讨论；版本号按 `v=2` 升级，不复用 `v=1`。

## 首次提交记录（2026-12-17）

- Issue：https://github.com/bfxh/BSHSQ/issues/325 （标题 `C0 proposal: impulse event JSONL contract for yue interop`）。
- PR：https://github.com/bfxh/BSHSQ/pull/326 （标题 `docs: add C0 impulse event contract and golden vectors`，已 squash 合入 `main`，合并提交 `acafcc349d3ee38cd4b00da05088eebb49d6bab2`）。
- 联合 C0 校验：在干净的 `bfxh/BSHSQ` 检出（`124ab296f20d419d98e0a9d88400e35448b894d1`）中按本目录约定放入 `docs/interop/yue-c0.md`、`tests/golden/impulse_*.jsonl`、`scripts/validate_c0.py`，运行：

  ```text
  python3 scripts/validate_c0.py --self-test tests/golden
  self-test ok impulse_unit: 1 events
  self-test ok impulse_delayed: 1 events
  self-test ok impulse_double: 2 events
  self-test ok impulse_silent: 1 events
  self-test ok impulse_bad_normal: rejected (normal-not-unit:0.0 (line 1))
  self-test passed
  ```

- 逐文件 SHA-256 与 `yue` 仓库内材料一致（`yue-c0.md` `5af50385…`、`validate_c0.py` `7c2ad8b1…`、5 个 golden 见 `interop/phys-c0/golden/`）。
- **C1 WAV 联合对拍（已完成）**：BSHSQ `7ca6734d591cdf0376bc1f5598dee5bd69171e59` 新增 `vxl_phys_acoustics::c0::render_c0_impulses`、`crates/vxl-phys-acoustics/tests/c0_impulse.rs` 与 `scripts/render_c0.py`（复用 `validate_c0.py`，`--self-test tests/golden` 覆盖 4 个通过 golden 与 `bad_normal` 拒绝）。用 yue 的 4 个 golden 目录分别运行 `yue phys render` 与 `render_c0.py`，48 kHz / 48,000 帧 / 96,044 字节 WAV 逐字节一致（`cmp` 通过），`yue phys compare` 均输出 `ok frames=48000 max_abs=0.0 max_rel=0.000000 snr_db=inf`；`bad_normal` 双方均在渲染前拒绝（退出码 1）。该对拍只确认 C0 事件到参考脉冲 WAV 的桥，不代表 BSHSQ A1–A10 物理声学模型输出；64 字节 C ABI 已由 `scripts/check_bshsq_abi.sh` 与 BSHSQ `7ca6734` 的 `vxl-phys-acoustics` 桥接静态库实际链接验证。

## 提交前核对

1. 在对方仓库开 issue，贴 `docs/interop/yue-c0.md` 链接与本目录说明。
2. 按上表复制 6 个文件，确认 `python3 scripts/validate_c0.py --self-test tests/golden` 输出 `self-test passed`。
3. 本地再跑一次 `python3 interop/phys-c0/validate_c0.py --self-test interop/phys-c0/golden` 与本仓库 `cargo test -p yue-conformance --test phys_c1`。
4. 合并后才进入 C1：双方用同一组 golden 运行 `yue phys render` / `yue phys compare` 并记录对拍报告；对拍通过前不把 C1 表述为“双方已对齐”。