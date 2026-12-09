## 改了什么

<!-- 一句话说明行为变化，不要贴 diff。 -->

## 为什么

<!-- 关联 issue / 动机。 -->

## 验证

- [ ] `cargo fmt --all --check`
- [ ] `cargo clippy --workspace --all-targets -- -D warnings`
- [ ] `cargo test --workspace`
- [ ] `RUSTDOCFLAGS="-D warnings" cargo doc --workspace --no-deps`
- [ ] `python3 scripts/check_repo.py`
- [ ] `cd proofs && lake build`（改了证明/不变量时）

## 边界

- [ ] 没有越过 `docs/positioning/SCOPE.md`
- [ ] 没有提交音频/图片/二进制素材
- [ ] 没有新增运行时第三方依赖
- [ ] 没有 `unsafe` / 热路径 `dyn` / 热路径分配
- [ ] 没有把"计划"写成"已完成"
- [ ] 新不变量有对应测试 + Lean 定理（或说明为何不可证）

## 已知缺口

<!-- 没做什么、没测什么。 -->
