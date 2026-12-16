# 给自动化代理的仓库规则

本文件对人类贡献者同样有效。违反其中任何一条，PR 应被拒绝，而不是"下次注意"。

## 开工前必读

1. [`docs/positioning/SCOPE.md`](docs/positioning/SCOPE.md)：收什么、不收什么。
2. [`docs/proofs/THEOREMS.md`](docs/proofs/THEOREMS.md)：证了什么、没证什么。
3. [`GOVERNANCE.md`](GOVERNANCE.md)：决策与兼容承诺。

不要凭"常见音频库都这么做"来加功能；先看 SCOPE。

## 硬规则

1. **不加素材**：任何 `.wav/.flac/.mp3/.ogg/.opus/.aiff/.mid/.mp4/.png/.jpg` 都不进仓库，测试运行时生成。
2. **不加运行时依赖**：`[dependencies]` 保持空；dev-dependency 需要 ADR。
3. **不加 `unsafe`**：所有 crate `#![forbid(unsafe_code)]`。
4. **热路径不加 `dyn`/锁/隐式分配**：`yue-core`/`yue-mix`/`yue-graph`/`yue-voice`/`yue-event`/`yue-filt`/`yue-fft`/`yue-resample` 的 `src/` 不出现 `dyn`。
5. **不把计划写成已完成**：README/CHANGELOG 里 "M2 将…" 不能写成 "已实现"。
6. **不用 `sorry`/`axiom`**：证明必须 `lake build` 通过。
7. **不把测试通过说成证明**：模型 ≠ 实现，见 `THEOREMS.md`。
8. **不静默改协议**：原因码、Q31 布局、C ABI、清单格式的改动需要 ADR + 版本号。
9. **不提交生成物**：`target/`、`.lake/`、`*.wav`、临时文件都不进 git。
10. **不重写历史**：已 push 的提交不做 force-push，除非维护者明确要求。

## 提交前检查

```bash
make check
cd proofs && lake build
```

`make check` 包含 fmt、clippy、test、doc、`scripts/check_repo.py`。任何一项红都不能提交。

## 改动模式

- 加整数不变量 → 同时加 Rust 测试 + Lean 定理（或写明不可证的理由）。
- 加浮点算法 → 加对拍测试，写清容差与参考。
- 加 API → 写 doc comment，过 `missing_docs`，更新 CHANGELOG。
- 加 crate → 更新 README crate 表、`check_repo.py` 白名单、`Cargo.toml` members。
- 改证明 → 同步改 `THEOREMS.md` 与 `proofs/README.md` 的坑列表（如果踩了新坑）。

## 输出格式（给代理）

汇报时按这个顺序，不要形容词堆砌：

1. 改了什么（文件 + 行为）。
2. 怎么验证的（命令 + 结果）。
3. 没做什么/已知缺口。
4. 下一步建议（最多 3 条）。

禁止：把"我打算"写成"已完成"；把 CI 未跑的徽章贴成绿色；引用不存在的测试结果。
