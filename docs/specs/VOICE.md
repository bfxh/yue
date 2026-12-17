# 语音池规范（VOICE）

本文规定 `yue-voice` 的离散状态与不变量：活跃上限、严格更低优先级抢占、虚拟化、
`active_ids_into` 零分配查询，以及 Lean 模型 `Yue/Voice.lean` 的证明边界。

## 1. 模型

- `VoiceState`：`Active`（正在渲染）、`Virtual`（不渲染但保留位置）、`Stopped`。
- `Voice { id: u32, priority: u8, state: VoiceState, frames: u64 }`：`priority` 越大越重要，
  `id` 由 `Pool` 单调分配（`next_id` 从 1 开始）。
- `Pool { max_active, voices, next_id }`：`Pool::new(max_active)` 把 0 钳到 1。
  Rust 实现额外限制非活跃保留量：总语音数超过 `max_active + MAX_RETAINED_VOICES`
  （`MAX_RETAINED_VOICES = 4096`）时，在 `start` 前淘汰最旧的 `Stopped`（没有则最旧
  `Virtual`）语音；`next_id` 到达 `u32::MAX` 后从 1 回绕并跳过仍在使用的 id。

## 2. 操作语义

- `start(priority, frames)`：
  1. 若 `active() < max_active`：追加一条 `Active` 语音，返回 `Started(id)`。
  2. 否则，在 `Active` 且 `priority < 新 priority` 的语音中选 `(priority, id)` 字典序最小者；
     找到则把 victim 标为 `Stopped`，追加新的 `Active` 语音，返回 `Stolen { id, victim }`。
  3. 否则追加一条 `Virtual` 语音，返回 `Virtualized(id)`（同优先级与更高优先级都不会被抢占）。
- `stop(id)`：把命中的语音标为 `Stopped`；未命中返回 `false`。
- `revive(id)`：仅当有空位且目标为 `Virtual` 时改回 `Active` 并返回 `true`。
- `active_ids()`：分配一个 `Vec<u32>`，返回活跃 id 升序列表（离线/控制路径）。
- `active_ids_into(out)`：零堆分配版本，按存储顺序（未发生 32 位 id 回绕时即升序）
  写入活跃 id；先检查容量，不足时返回 `Err(needed)` 且不修改 `out`。

## 3. 不变量

1. 任意成功操作后 `active() ≤ max_active`。
2. 已有语音 id 唯一，且都小于 `next_id`（在 `next_id` 不发生 32 位回绕的前提下）。
3. 抢占只发生在池满且存在严格更低优先级活跃语音时；victim 是 `(priority, id)` 最小者。
4. 被抢占的 victim 在新状态中为 `Stopped`；新语音为 `Active`，活跃数保持 `max_active`。
5. 池满且不存在更低优先级时，新语音一定被虚拟化，不改变已有语音状态。
6. `active_ids_into` 失败时不写 `out`；成功写入数量等于 `active()`。

## 4. Lean 模型 `Yue/Voice.lean`

模型把 `pool.voices` 抽象为 `List Voice`，用 `activeCount`（逐项 `Active` 计 1）表示活跃数，
用 `List.Nodup (vs.map Voice.id)` 表示 id 唯一、`∀ v ∈ vs, v.id < nextId` 表示 id 新鲜；
`pickVictim`、`start`、`stop`、`revive` 按与 Rust 相同的分支与键比较递归定义
（`hasVoiceBool`/`hasVirtualBool` 判定目标是否存在或为虚拟语音）。`active_ids_into` 用 `activeIds`（按存储顺序列出活跃 id）、`writeActiveAux`（把活跃 id 写入缓冲区前缀、保留尾部）与 `activeIdsInto`（先检查容量，失败返回 `Except.error activeCount`）建模。共 92 条定理（含保留上限淘汰顺序模型 `dropFirstState`/`dropOldestRetained`：先 `Stopped` 后 `Virtual`，活跃数不变、保留数减一、存在性与不误删）：

- 计数与标记：`activeCount_append_active`、`activeCount_append_virtual`、
  `activeCount_markStopped_le`、`activeCount_markStopped_of_mem_active`；
- id 与标记辅助：`bool_eq_false_of_not_true`、`markStoppedVoice_id`、`markStopped_ids`、
  `idsUnique_markStopped`、`markStopped_eq_self`；
- 抢占选择：`eligibleBool_eq_true_iff`、`keyLeBool_eq_true_iff`、`keyLe_trans`、`keyLe_total`、
  `pickVictim_mem`、`pickVictim_eligible`、`pickVictim_none_all`、
  `pickVictim_eq_none_of_no_eligible`、`pickVictim_min`；
- `start` 语义：`start_started_of_slot`、`start_active_le`、`start_stolen_victim`、
  `start_virtualized_no_lower`、`start_full_no_lower_virtualizes`；
- `start` 的 id 不变量：`idsFresh_snoc`、`idsUnique_append_fresh`、`idsFresh_markStopped`、
  `start_idsUnique`、`start_idsFresh`、`start_invariants`；
- `stop` 语义：`hasVoiceBool_eq_true_iff`、`stop_fst_eq_true_iff`、
  `markStopped_mem_state_of_id`、`hasVoiceBool_markStopped`、`stop_voices_of_hit`、
  `stop_hit_marks_stopped`、`stop_activeCount_le`、`stop_activeCount_of_active_hit`；
- `stop` 的幂等与不变量：`markStoppedVoice_idem`、`markStopped_idem`、`stop_idempotent_voices`、
  `stop_idsUnique`、`stop_idsFresh`、`stop_invariants`；
- `revive` 映射与计数：`hasVirtualBool_eq_true_iff`、`hasVirtualBool_markStopped_false`、
  `reviveVoice_id`、`reviveVoice_stopped`、`revive_ids`、`idsUnique_revive`、`idsFresh_revive`、
  `voiceActive_reviveVoice_le`、`voiceActive_reviveVoice_le_succ`、`activeCount_revive_le`、
  `activeCount_revive_eq_add`、`activeCount_revive_le_succ`；
- `revive` 语义：`revive_voices_of_hit`、`revive_fst_eq_true_iff`、
  `revive_marks_active_of_mem`、`revive_activeCount_le`、`revive_activeCount_of_virtual_hit`、
  `revive_idsUnique`、`revive_idsFresh`、`revive_full`、`revive_no_virtual`、
  `revive_after_stop`、`revive_invariants`；
- `active_ids_into` 写入模型：`activeCount_eq_length_activeIds`（活跃数等于按存储顺序列出的活跃 id 长度）、`writeActiveAux_none_iff`（缓冲区长度小于活跃数时失败）、`writeActiveAux_spec`（成功时写入数等于活跃数、缓冲区长度不变、前缀恰为 `activeIds`、尾部不变）、`writeActiveAux_some_of_ge`（容量足够必定成功）、`activeIdsInto_short_error` 与 `activeIdsInto_error_iff`（容量不足时返回 `Except.error activeCount`，且错误当且仅当容量不足）、`activeIdsInto_ok_of_ge` 与 `activeIdsInto_ok_spec`（成功结果的前缀/尾部/长度规格）、`activeIdsInto_ok_exists_iff`（存在成功结果当且仅当容量足够）、`activeIdsInto_zero`（无活跃语音时对任意缓冲区成功写入 0 且原样保留）。
- 保留上限与回绕抽象模型：`activeCount_dropFirstRetained`（删除第一条非活跃语音不改变活跃计数）、`retainedCount_dropFirstRetained`（保留计数恰减一）、`dropFirstRetained_exists`（存在保留语音时必可淘汰）、`scanUnused_some_not_mem`（扫描结果未被占用）、`scanUnused_some_head`（空闲候选直接命中）、`scanUnused_step`（占用候选前进到下一候选）。这些定理仍不建模 Rust `Vec` 的实际淘汰顺序、`u32` 回绕边界或 `next_id` 更新细节。

关键结论：`stop` 命中后目标被标为 `Stopped`，未命中则池不变；`revive` 只有在池未满且目标为
`Virtual` 时成功并恰使活跃数加一，保持 id/priority/frames；已 `Stopped` 的语音不会再被
`revive` 复活；`start`/`stop`/`revive` 均保持容量上限、id 唯一与 id 新鲜（`revive` 的容量
保持需要 id 唯一）；`active_ids_into` 在容量不足时返回错误且没有任何输出缓冲区，容量足够时
恰好改写前 `activeCount` 个位置为按存储顺序的活跃 id，其余尾部与长度保持不变。

**没有证明**：`Vec` 分配/容量与 Rust `u8`/`u32`/`u64` 溢出、`next_id` 的 32 位回绕与
`MAX_RETAINED_VOICES` 淘汰策略（Rust 侧已分别用跳过冲突 id 与淘汰最旧非活跃语音加固，
并加回归测试）、原地可变切片写入与 Rust 实现精化（Lean `activeIdsInto` 是纯函数返回新列表，不建模 `&mut [u32]`
的别名/原地修改或 panic 边界）、线程安全、渲染行为、优先级调度公平性或音频听感；Rust 实现与
Lean 模型之间没有精化证明。

## 5. 测试覆盖

- `crates/yue-voice/src/lib.rs` 单测（11 个，含 `pool_bounds_retained_voices_and_handles_id_wrap` 验证保留上限淘汰与 `u32` id 回绕）：`active_ids_into` 与 `active_ids` 一致性、容量不足不改缓冲、只改写前缀并保留尾部哨兵、恰好容量与全停止后空缓冲区 `Ok(0)`；以及
  `stop`/`revive` 状态、容量、幂等和重复停止边界。
- `crates/yue-conformance/tests/voice_event.rs`（5 个）：100 组 × 500 次随机操作检查活跃上限、
  抢占只在严格更低优先级且 victim 为 `(priority, id)` 最小者、虚拟化时无低优先级可抢占、
  `active_ids_into` 与 `active_ids` 一致及容量不足不改写；60 组 × 300 次随机操作检查
  `active_ids_into` 只改写前 `active()` 个位置、尾部哨兵不变，且 `0`/`needed/2`/`needed-1`
  短缓冲均返回 `Err(needed)` 且不修改任何元素；另 100 组 × 500 次随机操作以
  `BTreeMap` 预言机逐次核对 `start`/`stop`/`revive` 返回值、状态、活跃/虚拟计数、
  priority/frames 与活跃 id；另有事件状态机随机不变量。
