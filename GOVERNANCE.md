# 治理

## 角色

- **维护者**：`@bfxh`，拥有最终合并权与发布权。
- **评审者**：至少 1 名维护者；涉及证明的 PR 需要额外 1 名能跑 `lake build` 的评审者。
- **贡献者**：任何人，按 [`CONTRIBUTING.md`](CONTRIBUTING.md) 提 PR。

当前是单人维护项目。**bus factor = 1** 是已知风险；缓解手段是：所有决策写进仓库、CI 可复现、证明可独立编译。不靠口头传承。

## 决策类型

| 类型 | 例子 | 过程 |
| --- | --- | --- |
| 日常改动 | 修 bug、加测试、文档 | PR + 1 名维护者批准 |
| 范围变更 | 新增 crate、引入新能力 | 先改 `docs/positioning/SCOPE.md`，再 PR；需要 ADR |
| 协议变更 | 原因码、Q31 布局、C ABI、清单格式 | ADR + 版本号 + 兼容性说明 |
| 破坏性变更 | 删除/重命名公开 API | ADR + CHANGELOG 的 `BREAKING` 段 + 至少一个 minor 版本的弃用期 |
| 证明策略 | 新增 `axiom`、放宽 `sorry` | **不允许**；只能改模型或删定理并说明 |

ADR 存放于 `docs/governance/adr/`，编号 `0001-...`，状态 `proposed/accepted/superseded`。模板见 `docs/governance/adr/0000-template.md`。

## 兼容性承诺

- **0.x**：Rust API 可变；数据契约（Q31、原因码、清单、C ABI）一旦发布，按语义版本管理。
- **1.0 之后**：Rust API 遵循 SemVer；数据契约只在 major 版本变更。
- 弃用：先标记 `#[deprecated]`，保留至少一个 minor 版本，CHANGELOG 写替代方案。
- 原因码字符串**永不复用**；删除的码标记为 `reserved`，不重新分配语义。

## 发布

1. 更新 `CHANGELOG.md`（Keep a Changelog 风格）。
2. 跑 `make check` + `cd proofs && lake build`。
3. 打 tag `vX.Y.Z`；GitHub Release 附变更摘要与已知缺口。
4. 不发布到 crates.io，直到 1.0；当前只通过 git tag 分发。

## 证明的治理

- 定理是**资产**：删除定理需要在 PR 里说明为什么它不再成立。
- 不允许为了让 CI 通过而把定理改成 `True`、加 `axiom`、或删掉 `autoImplicit := false`。
- 模型改了（例如 `clip` 从 if 链改成 `min/max`），必须同步改定理与 `THEOREMS.md`。
- 评审者要能独立复现 `lake build`；不能只信 CI 徽章。

## 冲突处理

- 技术分歧：先写 ADR，列选项、代价、可逆性；维护者裁决。
- 与 PHYS-AUDIO 的分歧：以对方接口为准改适配层；不改对方模型（见 `docs/integration/PHYS-AUDIO.md`）。
- 安全问题：按 [`SECURITY.md`](SECURITY.md) 私密报告，不在 issue 里公开细节。

## 不做的治理表演

- 不设"委员会"、不设无实权的角色。
- 不要求 CLA；贡献即按双许可发布。
- 不追求 contributor 数量；追求每个 PR 可复核。
