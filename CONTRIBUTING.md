# 贡献指南

## 先读

- [`docs/positioning/SCOPE.md`](docs/positioning/SCOPE.md)：收什么、不收什么。
- [`docs/proofs/THEOREMS.md`](docs/proofs/THEOREMS.md)：哪些证了、哪些没证。
- [`AGENTS.md`](AGENTS.md)：自动化代理的硬规则（人类同样适用）。

## 环境

- Rust 1.101+（`rust-toolchain.toml` 固定 stable + rustfmt + clippy）。
- Lean 4.37.1（`proofs/lean-toolchain`，用 `elan` 自动安装）。
- Python 3.11+（`scripts/check_repo.py` 用 `tomllib`，无第三方包）。

## 本地检查（提交前必须全绿）

```bash
# 1. 格式
cargo fmt --all --check

# 2. lint（workspace 统一 lints，禁止 unsafe）
cargo clippy --workspace --all-targets -- -D warnings

# 3. 测试（含随机化一致性与 CLI 端到端）
cargo test --workspace

# 4. 文档
RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps

# 5. 仓库治理
python3 scripts/check_repo.py

# 6. 证明
cd proofs && lake build
```

或者：

```bash
make check
```

## 改动类型与要求

| 改动 | 必须附带 |
| --- | --- |
| 新的整数/离散不变量 | Rust 测试 + Lean 定理（或写明为何不可证） |
| 新的浮点/DSP 算法 | 与参考实现或直接公式的对拍测试，容差写清 |
| 新的公开 API | `missing_docs` 通过；CHANGELOG 条目 |
| 新的原因码 | `docs/specs/TERMINOLOGY.md` + `reason_codes_are_stable` 测试 |
| 新的 crate | workspace 成员 + 本表 + README crate 表 + `check_repo.py` 白名单 |
| 性能改动 | 改前/改后测量数据，不许只写"更快" |

## 测试规范

- 单元测试放 `src/lib.rs` 的 `#[cfg(test)] mod tests`；跨 crate 的放 `crates/yue-conformance/tests/`。
- 随机化测试必须**固定种子**（`XorShift32::new(seed)`），失败可复现。
- 不允许 `#[ignore]` 掩盖失败；需要外部素材的测试用环境变量开关，CI 跳过。
- 断言要带上下文：`assert_eq!(x, y, "state={s:?} cmd={c:?}")`。

## 证明规范

- 禁止 `sorry`、禁止 `axiom`。
- 定理必须 `lake build` 通过；CI 会 grep。
- 新定理要在 `docs/proofs/THEOREMS.md` 登记，写清模型与实现的差异。
- 不要把"测试通过"说成"已证明"。

## 代码风格

- `#![forbid(unsafe_code)]` 所有 crate；热路径禁 `dyn`（见 SCOPE）。
- 错误类型用 `enum` + `Display`，不用 `anyhow`/`thiserror`（零依赖）。
- 公开项写 doc comment；`missing_docs` 是 warning，CI 的 `-D warnings` 会拦。
- 不引入运行时第三方 crate；dev-dependency 需在 PR 里说明理由。

## 提交与 PR

- 提交信息：`<area>: <imperative summary>`，例如 `mix: fix slice boundary`、`proofs: add busSum bound`。
- 一个 PR 只做一件事；格式化/重命名单独提。
- PR 模板会要求勾选：SCOPE、测试、证明、无素材、无 unsafe、CHANGELOG。
- 首次贡献者请在 PR 里说明使用场景；维护者会在 7 天内给第一次答复。

## 评审关注点

1. 是否越过 SCOPE（模型/前端/素材/第三方依赖）。
2. 实时路径是否引入分配、锁、`dyn`、浮点累加。
3. 测试是否真的能失败（避免同义反复断言）。
4. 证明是否与实现混淆（模型 ≠ 实现）。
5. 文档是否把"计划"写成"已完成"。

## 许可

贡献即同意以 Apache-2.0 OR MIT 双许可发布。
