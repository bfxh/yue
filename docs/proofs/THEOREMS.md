# 定理清单与边界

`proofs/` 是独立 Lean 4 工程（核心库，不依赖 Mathlib），`lake build` 通过，无 `sorry`、无自定义 `axiom`。当前 **52 个模块、1101 个定理**。

## 逐条清单

### `Yue/Basic.lean`（7 条）

| 定理 | 内容 |
| --- | --- |
| `one_pos` | `0 < ONE` |
| `absLe_add` | 若 `absLe a A`、`absLe b B`，则 `absLe (a+b) (A+B)` |
| `absLe_add3` | 三路有界相加，界为三者之和 |
| `clip_neg_one` | `clip (-ONE) = -ONE` |
| `clip_one` | `clip ONE = ONE` |
| `clip_bounds` | 对任意 `x`，`absLe (clip x) ONE` |
| `clip_idem` | `clip (clip x) = clip x` |

`absLe x b` 定义为 `-b ≤ x ∧ x ≤ b`。`clip` 是整数硬削波：

```
x < -ONE → -ONE
x >  ONE →  ONE
否则      → x
```

### `Yue/Fixed.lean`（11 条）

模型：在 `Yue.Mix.satAdd a b = clip (a + b)` 之上补 `Q31` 整数运算模型。
`gainQ a g = clip ((a * g + HALF) / ONE)`，其中 `HALF = 2^29`、`ONE = 2^30`，`Int` 的 `/`
向下取整，对应 Rust `Q31::gain` 的 `(a * g + (1 << 29)) >> 30` 与出口 `clamp`。

| 定理 | 内容 |
| --- | --- |
| `clip_eq_self_of_absLe` | 值域内（`absLe x ONE`）的数经过 `clip` 不变 |
| `satAdd_zero_of_absLe` | 值域内的样本加零等于自身 |
| `satAdd_eq_one_of_ge` | `ONE ≤ a + b` 时 `satAdd a b = ONE`（上满幅饱和） |
| `satAdd_eq_neg_one_of_le` | `a + b ≤ -ONE` 时 `satAdd a b = -ONE`（下满幅饱和） |
| `satAdd_max_max` | `satAdd ONE ONE = ONE` |
| `satAdd_min_min` | `satAdd (-ONE) (-ONE) = -ONE` |
| `satAdd_min_max` | `satAdd (-ONE) ONE = 0` |
| `satAdd_not_assoc` | 饱和加不满足结合律：`(ONE + ONE) + (-ONE) = 0 ≠ ONE = ONE + (ONE + (-ONE))` |
| `gainQ_bounds` | 增益输出恒在 `[-ONE, ONE]` |
| `gainQ_zero_gain` | 乘以零增益得到静音 |
| `gainQ_one` | 值域内的样本乘以正满幅（单位增益）保持原样本 |

该模块只覆盖 `Int` 上的整数运算语义；不建模 Rust `i32::saturating_add` 的溢出路径、
`i64` 乘积溢出、`f32` 转换（`round`/`NaN`）或 `i16` 移位映射，也没有对 Rust 函数的精化证明。

### `Yue/Acc.lean`（37 条）

模型：在 `Yue.Fixed` 的 `gainQ` 之上补实际 `mix` 的 `i64` 累加器安全模型、出口输出界与 `mix_into` 的纯函数校验/写入模型。`rawGain` 商为 `(a * g + HALF) / ONE`；`sumQ` 按列表顺序相加；`Contrib` 用 `(id : Nat, gain : Int, samples : List Int)` 建模一条贡献；`MixError` 对应四类校验错误；`validateFrom`/`validateM` 按 Rust `validate` 的逐条 `id → gain → samples` 短路并先查路数上限；`gainTermAt`/`mixAccAt`/`mixOutAt` 建模逐槽增益项、未钳位累加与出口一次 `clip`；`writeSlots`/`mixIntoModel` 建模校验失败不改写、成功时输出长度保持并逐槽写入。

| 定理 | 内容 |
| --- | --- |
| `absLe_mono` | `absLe x B` 且 `B ≤ C` 时 `absLe x C` |
| `absLe_mul` | `absLe a A`、`absLe b B`、`0 ≤ A` 时 `absLe (a * b) (A * B)` |
| `rawGain_bounds` | 合法输入范围内 `(a * g + HALF) / ONE` 落在 `[-ONE, ONE]` |
| `gainQ_eq_raw` | 合法输入范围内 `gainQ a g = (a * g + HALF) / ONE`（对应 Rust 算术右移） |
| `sumQ_bounds` | 任意个 `[-ONE, ONE]` 贡献之和的绝对值不超过 `长度 * ONE` |
| `sumQ_fits_64` | 长度不超过 64 时，`sumQ` 的绝对值不超过 `64 * ONE` |
| `mix_i64_headroom` | `-2^63 < -(64 * ONE)` 且 `64 * ONE < 2^63`（`64 * ONE = 2^36`） |
| `sumQ_in_i64` | 长度不超过 64 且每项有界时，`sumQ` 严格落在 `i64` 范围内 |
| `absLeB_true_iff` | `absLeB x b = true ↔ absLe x b` |
| `samplesOk_true_iff` | `samplesOk xs = true ↔ ∀ x ∈ xs, absLe x ONE` |
| `prevOk_true_iff` | `prevOk prev id = true` 对应 `none` 无约束或 `some p` 时 `p < id` |
| `idsOkFrom_cons_iff` | `idsOkFrom prev (c :: rest)` 等价于 `prevOk prev c.id = true` 且其余严格递增 |
| `gainsOk_cons_iff` | `gainsOk (c :: rest)` 拆成 `absLe c.gain ONE` 与尾部条件 |
| `allSamplesOk_cons_iff` | `allSamplesOk (c :: rest)` 拆成表头样本合法与尾部条件 |
| `validateFrom_cons_none` | 表头三项检查全过时，`validateFrom` 只剩尾部的递归结果 |
| `validateFrom_ids_error` | 表头 `id` 不严格递增时返回 `IdsNotStrictlyIncreasing` |
| `validateFrom_gain_error` | 表头 `id` 合法而增益越界时返回 `GainOutOfRange` |
| `validateFrom_sample_error` | 表头 `id`/增益合法而样本越界时返回 `SampleOutOfRange` |
| `validateFrom_none_iff` | `validateFrom prev cs = none` 当且仅当 id 严格、增益合法、样本合法 |
| `validateM_none_iff` | `validateM cs = none` 当且仅当路数 ≤ 64 且 id/增益/样本全部合法 |
| `validateM_too_many` | `cs.length > MAX_VOICES` 时返回 `TooManyVoices`（优先于其他错误） |
| `gainTermAt_bounds` | 合法增益与样本前提下，单路在任一槽位的增益项落在 `[-ONE, ONE]` |
| `mixAccAt_fits_64` | 合法输入且路数 ≤ 64 时，任一槽位未钳位累加值绝对值 ≤ `64 * ONE` |
| `mixAccAt_in_i64` | 同上前提下，任一槽位未钳位累加值严格落在 `i64` 范围内 |
| `mixOutAt_bounds` | 出口一次钳位后的混音样本恒在 `[-ONE, ONE]` |
| `writeSlots_length` | 逐槽写入结果的长度恰为写入槽数 |
| `writeSlots_bounds` | 逐槽写入结果每个元素都在 `[-ONE, ONE]` |
| `writeSlots_get?` | 第 `i` 个槽位写入的正是第 `t+i` 个出口样本 |
| `mixIntoModel_error_of_validate` | 校验返回某错误时，写入模型精确返回该错误且不产生输出缓冲 |
| `mixIntoModel_error_iff` | 写入模型返回 `.error e` 当且仅当 `validateM cs = some e` |
| `mixIntoModel_ok_iff` | 存在成功输出当且仅当 `validateM cs = none` |
| `mixIntoModel_ok_length` | 成功时输出长度等于输入缓冲区长度 |
| `mixIntoModel_ok_bounds` | 成功时输出每个元素落在 `[-ONE, ONE]` |
| `mixIntoModel_ok_get` | 成功时第 `t` 个槽位等于 `mixOutAt cs t` |
| `tryMixModel_none_of_too_large` | `len > maxMixSamples = 16_777_216` 时 `tryMixModel` 返回 `none` |
| `tryMixModel_ok_length` | `tryMixModel` 成功时 `len ≤ maxMixSamples` 且输出长度等于 `len` |
| `tryMixModel_ok_bounds` | `tryMixModel` 成功输出每个元素落在 `[-ONE, ONE]` |

该模块只覆盖整数与列表模型；不建模 Rust `i64` 溢出语义、`Vec`/切片/`usize`/`u32` 宽度与回绕、排序分配、原地别名、`mix_into` 的逐位实现精化或浮点转换。

### `Yue/Mix.lean`（6 条）

| 定理 | 内容 |
| --- | --- |
| `mix_two_bounds` | 两路 `[-ONE, ONE]` 样本之和在 `[-2*ONE, 2*ONE]` |
| `mix_three_bounds` | 三路之和在 `[-3*ONE, 3*ONE]` |
| `satAdd_bounds` | `satAdd a b = clip (a+b)` 的输出恒在 `[-ONE, ONE]` |
| `satAdd_comm` | `satAdd` 可交换 |
| `zero_bounds` | `absLe 0 ONE` |
| `busSum_bounds` | 任意长度列表经 `satAdd` 折叠后仍在 `[-ONE, ONE]` |

### `Yue/State.lean`（5 条）

| 定理 | 内容 |
| --- | --- |
| `only_start_enters_playing` | `step s c = Playing → c = Start ∨ s = Playing` |
| `stop_never_enters_playing` | 对任意 `s`，`step s Stop ≠ Playing` |
| `stop_from_playing` | `step Playing Stop = Stopping` |
| `tick_settles` | `step Stopping Tick = Stopped` |
| `tick_keeps_playing` | `step Playing Tick = Playing` |

转移表穷举 4 状态 × 3 命令，共 12 种组合；定理由 `cases` 逐项检查，不是抽样。

### `Yue/Doctor.lean`（5 条）

| 定理 | 内容 |
| --- | --- |
| `diagnose_nil` | 空链诊断为 `silent "<empty>" malformed` |
| `diagnoseAux_all_active` | 全 `Active`（含空链）扫描为 `audible` |
| `diagnose_all_active` | 非空且全 `Active` → `audible` |
| `diagnose_singleton_active` | 单跳 `Active` → `audible` |
| `diagnose_head_inactive` | 链首 `Inactive` → `silent name intentional`，不再往后扫 |

### `Yue/Pack.lean`（7 条）

| 定理 | 内容 |
| --- | --- |
| `five_trits_fit_one_byte` | `3^5 ≤ 256` |
| `unpack5_exact` | `n < 243 → unpack5 n = n` |
| `unpack5_range` | `n < 243 → unpack5 n < 243` |
| `param_states_fit_14_bits` | `12 * 8 * 32 * 5 ≤ 2^14` |
| `packParam_range` | `p < 12`、`o < 8`、`v < 32`、`a < 5` 时 `packParam p o v a < 15360` |
| `unpackParam_packParam` | 同上前提下，四个解包函数（`unpackPitch/Octave/Velocity/Articulation`）从 `packParam` 精确还原字段 |
| `unpackParam_bounds` | `n < 15360` 时解出的字段分别 `< 12 / < 8 / < 32 / < 5` |

### `Yue/Bank.lean`（6 条）

模型：`casLookup : Nat → List (Nat × List Nat) → Option (List Nat)` 按键取第一个值；
`casPut` 在键缺失时把 `(h, b)` 放到表头，键已存在时保持原表不变（不覆盖）。
`CasUnique` 表示表中没有重复键。

| 定理 | 内容 |
| --- | --- |
| `casLookup_put_none` | 键缺失时，写入后能查回写入的字节 |
| `casLookup_put_some` | 键已存在时，再写入不会覆盖旧字节 |
| `casLookup_put_ne` | 写入键 `h` 不影响另一个键 `h' ≠ h` 的查找结果 |
| `casPut_idempotent` | 重复写入同一个键值对是幂等的 |
| `casPut_length_le` | 每次写入最多让存储多出一个条目 |
| `casPut_unique` | 写入保持"无重复键"不变量 |

### `Yue/Remote.lean`（4 条）

模型：`casPull remote hs local` 沿哈希列表 `hs` 在 `remote` 中 `casLookup`，命中则对
`local` 执行 `casPut`（不覆盖已有键）；清单中重复哈希由 `casPut` 的幂等性吸收。

| 定理 | 内容 |
| --- | --- |
| `casLookup_put_preserve_some` | 若 `casLookup h s = some b`，则对任意键 `x` 写入后仍有 `casLookup h (casPut x b' s) = some b` |
| `casLookup_pull_some` | 本地已有对象 `h` 时，按任意哈希列表拉取后仍查回原值（不覆盖） |
| `casLookup_pull_none_mem` | 本地缺失 `h`、`h` 在清单中且远端有 `h → b` 时，拉取后本地查回 `b` |
| `casLookup_pull_present` | 只要 `h` 在清单中且远端有 `h → b`，拉取后本地查回 `h`（原有则保留，否则写入 `b`） |

该模块只覆盖键值拉取语义；不建模 HTTP 报文、超时、SHA-256 校验、并发或 Rust 实现。

### `Yue/Auth.lean`（4 条）

模型：`ctEqAux acc xs ys` 是常数时间标签比较的失配累加器（相等不累加、不等加一、长度不一致加一）；
`verifyTag tag expected = (ctEqAux 0 tag expected == 0)`。

| 定理 | 内容 |
| --- | --- |
| `ctEqAux_eq_zero_imp` | `ctEqAux acc xs ys = 0 → acc = 0 ∧ xs = ys` |
| `ctEqAux_zero_iff` | `ctEqAux 0 xs ys = 0 ↔ xs = ys`（返回零当且仅当两序列相等） |
| `verifyTag_iff` | `verifyTag tag expected = true ↔ tag = expected` |
| `ctEqAux_self_zero` | 每个序列与自身比较的累加器为 0 |

该模块只覆盖比较函数的返回值语义；不建模 SHA-256、HMAC、常数时间执行或密钥管理。

### `Yue/Graph.lean`（10 条）

模型：`maxAB a b` 是自然数较大者，`maxList` 是到达时刻列表最大值；`ceilDiv n d = (n+d-1)/d`，`samplesBefore n d t = ceilDiv (t*n) d`，`blockLen n d t len = samplesBefore n d (t+len) - samplesBefore n d t`。

| 定理 | 内容 |
| --- | --- |
| `le_maxAB_left` | `a ≤ maxAB a b` |
| `le_maxAB_right` | `b ≤ maxAB a b` |
| `maxList_singleton` | `maxList [x] = x` |
| `le_maxList` | `x ∈ xs → x ≤ maxList xs` |
| `padList_aligns` | PDC 补齐：`x ∈ xs → x + (maxList xs - x) = maxList xs`（补齐后恰好等于最大到达时刻） |
| `padList_le_max` | 补齐量不超过最大到达时刻 |
| `samplesBefore_zero` | `0 < d → samplesBefore n d 0 = 0` |
| `samplesBefore_mono` | `0 < d → t1 ≤ t2 → samplesBefore n d t1 ≤ samplesBefore n d t2` |
| `blockLen_zero` | `blockLen n d t 0 = 0` |
| `blockLen_add` | `0 < d → blockLen n d t a + blockLen n d (t+a) b = blockLen n d t (a+b)`（分块望远镜恒等式） |

### `Yue/GraphTopo.lean`（23 条）

模型：`arrival lat inputs i` 按 ranked 节点序计算每个节点的最长到达时间，`pathLat` 表示从源到节点的路径权值，`padFor` 为对齐到最大到达时间的补量，`TopoOrder` 表示按节点序每条非源输入都来自更小下标，`ReachNontrivial` 表示非平凡可达关系。

| 定理 | 内容 |
| --- | --- |
| `maxAB_le` / `le_inputMax` / `inputMax_le` / `inputMax_attained` / `inputMax_congr` | 输入最大值是上界且能取得、函数逐点相等时不变 |
| `ranked_valid` / `arrival_eq` | ranked 图上按定义计算的到达时间一致 |
| `pathLat_le_arrival` / `arrival_attained` | 任意路径权值不超过到达时间，且最长路径权值能取得 |
| `padFor_aligns` / `padFor_le_max` | `padFor` 对齐到最大到达时间且补量不超过最大值 |
| `idxOf_range` / `range_is_topo` | 下标列表 `range n` 构成拓扑序 |
| `ranked_reach_lt` / `ranked_no_cycle` / `topo_reach_lt` / `topo_no_cycle` | 按拓扑序可达节点下标严格增大，因此无环 |
| `mem_sinkList` / `maxList_attained` | 汇点列表刻画及最大值可取得 |
| `sink_le_totalLatency` / `totalLatency_attained` | 汇点到达时间不超过总延迟且总延迟能取得 |
| `ranked_highest_is_sink` / `ranked_totalLatency_attained` | 最高下标节点是汇点，ranked 图总延迟由汇点取得 |

该模块只覆盖拓扑序/可达/最长路径/汇点总延迟的 `Nat` 模型；不建模 Rust 执行器内存状态、跨速率重采样逐样本精化或资源预算。

### `Yue/GraphFir.lean`（16 条）

模型：`graphFirPush taps hist x` 把当前样本 `x` 放在历史最前，与 Q31 抽头做点积并经 `firOut`（加 `HALF` 右移 30 后削波）输出；新历史为 `(x :: hist).take hist.length`（Rust 用定长环形缓冲实现同一逻辑顺序）。`graphFirRun` 按输入流线程化历史并收集输出。

| 定理 | 内容 |
| --- | --- |
| `allBounded_mono` | 有界列表把界从 `B` 放宽到 `C`（`B ≤ C`） |
| `graphFirRun_nil` / `graphFirRun_cons` | 空输入不改变历史；单步递归展开式 |
| `graphFirPush_state_length` | 每次推入后历史长度保持不变 |
| `graphFirPush_dot_natAbs_le` | 历史长度 +1 = 抽头数、抽头 ≤257、样本/历史/抽头有界时，点积绝对值 ≤ `firMaxAbs` |
| `graphFirPush_dot_fits_i128` | 同上前提下点积落在 `i128` 范围 |
| `graphFirPush_sum_fits_i128` | 加上四舍五入偏移 `HALF` 后仍落在 `i128` 范围 |
| `graphFirPush_out_absLe` / `graphFirPush_out_fits_i32` | 单步输出恒在 `[-ONE, ONE]` 与 `i32` 范围 |
| `graphFirPush_one_tap` | 单抽头 `[ONE]` 对 `[-ONE, ONE]` 输入是恒等滤波，历史保持为空 |
| `take_cons_replicate` | `take n (x :: replicate n x) = replicate n x` |
| `graphFirPush_dc_fixed` | 历史全为 `x`、抽头和为 `ONE` 时，推入 `x` 输出 `x` 且历史不变（直流不动点） |
| `graphFirRun_outputs_length` | 处理 `xs` 的输出个数等于 `xs.length` |
| `graphFirRun_state_length` | 处理任意输入流后历史长度保持不变 |
| `graphFirRun_outputs_bounded` | 流式处理产生的每个输出都在 `[-ONE, ONE]` |
| `graphFirRun_append` | 分块可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终历史再处理 `ys` |

该模块只覆盖 `Fir` 节点的整数流式模型；不建模 Rust 环形缓冲下标实现、编译器/硬件逐位精化、抽头设计频响或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphBiquad.lean`（27 条）

模型：`biquadY b0 s1 x`、`biquadS1 b1 a1 s2 x y`、`biquadS2 b2 a2 x y` 把三处 Q60 累加器经 `biquadShiftClip`（加 `HALF` 右移 30 后 `clip` 到 `[-ONE, ONE]`）输出；`biquadPush` 对应 Rust `biquad_step`（输入系数、状态 `(s1, s2)` 与样本，返回 `(y, (s1', s2'))`），`biquadRun` 按输入流线程化状态并收集输出。系数界 `biquadCoefMax = 2 * ONE`。

| 定理 | 内容 |
| --- | --- |
| `biquadShiftClip_bounds` | 任意累加器经右移与削波后落在 `[-ONE, ONE]` |
| `biquadShiftClip_fits_i32` | 削波结果落在 `i32` 范围 `[-2^31, 2^31-1]` |
| `biquadShiftClip_zero` | 零累加器输出 0 |
| `absLe_refl_one` / `absLe_mul_biquad_coef` / `absLe_state_mul_one` | `ONE` 自界；系数在 `±2·ONE`、样本在 `±ONE` 时乘积绝对值 ≤ `2·ONE^2`；状态乘 `ONE` 的界为 `ONE^2` |
| `biquadYAcc_absLe` | 合法系数/状态/样本下输出累加器 `b0*x + s1*ONE` 绝对值 ≤ `3·ONE^2` |
| `biquadS1Acc_absLe` | `b1*x - a1*y + s2*ONE` 绝对值 ≤ `5·ONE^2` |
| `biquadS2Acc_absLe` | `b2*x - a2*y` 绝对值 ≤ `4·ONE^2` |
| `biquadAcc_add_half_fits_i64` | 任意 `|acc| ≤ 5·ONE^2` 的累加器加上 `HALF` 后仍在 `i64` 范围（`5·2^60 + 2^29 < 2^63`，因此更不会溢出 `i128`） |
| `biquadY_bounds` / `biquadS1_bounds` / `biquadS2_bounds` | 单步输出与两个新状态经削波恒在 `[-ONE, ONE]` |
| `biquadPush_out_absLe` / `biquadPush_state_absLe` | `biquadPush` 的输出与两个新状态恒在 `[-ONE, ONE]`（无需系数或初态假设） |
| `biquad_shift_self` | `biquadShiftClip (ONE * x) = x`（`|x| ≤ ONE`） |
| `biquadPush_identity` | 系数 `(ONE,0,0,0,0)` 从零状态对合法样本是恒等直通，状态保持零 |
| `biquadPush_gain` | 仅 `b0` 非零时从零状态的首样本等于 `biquadShiftClip (b0*x)`，状态回到零 |
| `biquadPush_silence` | 任意系数下零输入与零状态保持静音与零状态 |
| `biquadRun_nil` / `biquadRun_cons` | 空输入不改变状态；单步递归展开式 |
| `biquadRun_outputs_length` | 处理 `xs` 的输出个数等于 `xs.length` |
| `biquadRun_outputs_bounded` | 处理任意输入流产生的每个输出都在 `[-ONE, ONE]` |
| `biquadRun_state_absLe` | 初态两分量在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]` |
| `biquadRun_append` | 分块可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys` |
| `biquadRun_identity` | 输入都在 `[-ONE, ONE]` 时单位系数流式处理是恒等直通且状态保持零 |
| `biquadRun_silence` | 任意系数下长为 `n` 的零输入流从零状态得到全零输出与零状态 |

该模块只覆盖 `Biquad` 节点的整数流式模型；不建模系数极点稳定性判据、频率响应、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphOnePole.lean`（24 条）

模型：`onePoleStep k x y = clip ((k*x + (ONE - k)*y + HALF) / ONE)` 对应 Rust `onepole_step`（一阶低通/指数平滑，`k ∈ [0, ONE]`）；`onePolePush` 返回 `(输出, 新状态)`（状态取新输出），`onePoleRun` 按输入流线程化状态并收集输出。

| 定理 | 内容 |
| --- | --- |
| `onePoleStep_bounds` / `onePoleStep_fits_i32` | 每步输出（削波后）恒在 `[-ONE, ONE]` 与 `i32` 范围，无需系数或初态假设 |
| `onePoleAcc_absLe` | `0 ≤ k ≤ ONE`、`x`/`y` 在 `[-ONE, ONE]` 时凸组合累加器 `k*x + (ONE-k)*y` 的绝对值 ≤ `ONE²` |
| `onePoleAcc_add_half_fits_i64` | 任意 `|acc| ≤ ONE²` 加 `HALF` 后仍在 `i64` 范围（`2^60 + 2^29 < 2^63`） |
| `onePolePush_out_absLe` / `onePolePush_state_absLe` | `onePolePush` 的输出与新状态恒在 `[-ONE, ONE]`（任意系数与初态） |
| `one_mul_add_half_div` | `(ONE * a + HALF) / ONE = a`（`Int` 向下取整整除） |
| `onePoleStep_one` / `onePolePush_identity` | `k = ONE` 时对值域内样本是恒等直通（输出与新状态都是 `x`，与旧状态无关） |
| `onePoleStep_zero` / `onePolePush_zero` | `k = 0` 时在值域内保持上一输出（输出与新状态都是 `y`，与输入无关） |
| `onePolePush_silence` | 任意系数下零输入与零状态保持静音与零状态 |
| `onePoleStep_fixed` / `onePolePush_fixed` | 值域内 `x = y` 是不动点（输出与状态保持 `c`，对任意系数 `k` 成立） |
| `onePoleRun_nil` / `onePoleRun_cons` | 空输入不改变状态；单步递归展开式 |
| `onePoleRun_outputs_length` | 处理 `xs` 的输出个数等于 `xs.length` |
| `onePoleRun_outputs_bounded` | 处理任意输入流产生的每个输出都在 `[-ONE, ONE]` |
| `onePoleRun_state_bounded` | 初态在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]` |
| `onePoleRun_append` | 分块可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys` |
| `onePoleRun_identity` | 输入都在 `[-ONE, ONE]` 时 `k = ONE` 流式输出恒等于输入（任意初态） |
| `onePoleRun_zero` | 旧状态在 `[-ONE, ONE]` 时 `k = 0` 对任意输入流保持该状态并输出常值 |
| `onePoleRun_silence` | 任意系数下长为 `n` 的零输入流从零状态得到全零输出与零状态 |
| `onePoleRun_const` | 常值 `c`（值域内）从状态 `c` 出发，任意长的常值流输出与状态都不变 |

该模块只覆盖 `OnePole` 节点的整数流式模型；不建模时间常数/频率响应、系数与截止频率的换算、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphMul.lean`（25 条）

模型：`mulStep a b = clip ((a * b + HALF) / ONE)` 对应 Rust `mul_step`（双输入 Q31 乘法 / VCA / 环形调制）；`mulRun as bs` 按下标配对两路输入流逐样本应用 `mulStep`（两路任一先耗尽即停止）。

| 定理 | 内容 |
| --- | --- |
| `mulStep_bounds` / `mulStep_fits_i32` | 每步输出（削波后）恒在 `[-ONE, ONE]` 与 `i32` 范围，无需输入值域假设 |
| `mulAcc_le_sq` | `a`/`b` 在 `[-ONE, ONE]` 时乘积 `a*b ≤ ONE²`（按符号分类的上界部分） |
| `mulAcc_absLe` | `a`/`b` 在 `[-ONE, ONE]` 时乘积的绝对值 ≤ `ONE²`（下界由 `-a` 的上界得到） |
| `mulAcc_add_half_fits_i64` | 任意 `|acc| ≤ ONE²` 加 `HALF` 后仍在 `i64` 范围（`2^60 + 2^29 < 2^63`） |
| `mul_one_add_half_div` | `(a * ONE + HALF) / ONE = a`（`Int` 向下取整整除） |
| `mulStep_comm` | 交换律：`mulStep a b = mulStep b a` |
| `mulStep_one_left` / `mulStep_one_right` | 任一侧乘 `ONE` 在值域内是恒等（输入或输出侧为 `ONE` 时返回另一侧样本） |
| `mulStep_zero_left` / `mulStep_zero_right` | 任一侧乘 `0` 得到静音 |
| `mulStep_neg_both` | 两边同时取负结果不变：`mulStep (-a) (-b) = mulStep a b` |
| `mulStep_max_max` / `mulStep_max_min` / `mulStep_min_min` | 满幅边界值精确结果：`ONE*ONE = ONE`、`ONE*(-ONE) = -ONE`、`(-ONE)*(-ONE) = ONE` |
| `mulStep_half_half` | `HALF * HALF = ONE / 4`（`2^28`，四舍五入偏移不改变商） |
| `mulRun_nil_left` / `mulRun_nil_right` / `mulRun_cons` | 任一输入为空不产生输出；双输入非空时的递归展开式 |
| `mulRun_length_of_length_eq` | 两路输入等长时，配对输出个数等于输入个数 |
| `mulRun_outputs_bounded` | 任意两路输入流经配对后的所有输出样本都在 `[-ONE, ONE]`（无需输入值域假设） |
| `mulRun_append` | 首块等长时可拼接：`mulRun (as ++ as') (bs ++ bs') = mulRun as bs ++ mulRun as' bs'` |
| `mulRun_comm` | 交换两路输入流不改变输出：`mulRun as bs = mulRun bs as` |
| `mulRun_one_right` | 右路为等长全 `ONE` 且左路样本在 `[-ONE, ONE]` 时，输出等于左路输入 |
| `mulRun_zero_right` | 右路为等长全 `0` 时，输出为等长全零（与左路无关） |

该模块只覆盖 `Mul` 节点的整数配对模型；不建模两路输入长度不等的图级调度（Rust 执行器对同一目的块的每条输入边都提供同样 `len` 个样本）、Rust 逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphSlew.lean`（23 条）

模型：`slewStep step x y = clip (slewRaw step x y)`，其中 `slewRaw` 在 `x - y > step` 时取 `y + step`、`x - y < -step` 时取 `y - step`、否则取 `x`，对应 Rust `slew_step`（单输入压摆率限制，`step ∈ [0, 2·ONE]`）；`slewPush` 返回 `(输出, 新状态)`（状态取新输出），`slewRun` 按输入流线程化状态并收集输出。

| 定理 | 内容 |
| --- | --- |
| `slewStep_bounds` / `slewStep_fits_i32` | 每步输出（削波后）恒在 `[-ONE, ONE]` 与 `i32` 范围，无需步长或输入值域假设 |
| `slewRaw_absLe` | `step ≥ 0`、`x`/`y` 在 `[-ONE, ONE]` 时未削波分支值已在 `[-ONE, ONE]`（介于 `y` 与 `x` 之间） |
| `slewStep_eq_raw` | 值域内且 `step ≥ 0` 时削波不改变结果：`slewStep = slewRaw` |
| `slewStep_zero` | `step = 0` 时在值域内保持上一输出 `y`（与输入无关） |
| `slewStep_max` | `step ≥ 2·ONE` 时在值域内是恒等直通 `y' = x`（与旧状态无关） |
| `slewStep_fixed` | 值域内 `x = y` 是不动点（`step ≥ 0`） |
| `slewStep_silence` | 零输入与零状态保持静音（`step ≥ 0`） |
| `slewStep_step_bound` | 单步变化量受限制：`-step ≤ y' - y ≤ step`（值域内） |
| `slewStep_between_le` / `slewStep_between_ge` | `x ≤ y` 时 `x ≤ y' ≤ y`；`y ≤ x` 时 `y ≤ y' ≤ x`（输出介于旧状态与输入之间） |
| `slewPush_out_absLe` / `slewPush_state_absLe` | `slewPush` 的输出与新状态恒在 `[-ONE, ONE]`（任意步长与初态） |
| `slewRun_nil` / `slewRun_cons` | 空输入不改变状态；单步递归展开式 |
| `slewRun_outputs_length` | 处理 `xs` 的输出个数等于 `xs.length` |
| `slewRun_outputs_bounded` | 处理任意输入流产生的每个输出都在 `[-ONE, ONE]` |
| `slewRun_state_bounded` | 初态在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]` |
| `slewRun_append` | 分块可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys` |
| `slewRun_zero_step` | 输入都在 `[-ONE, ONE]` 时，`step = 0` 对任意输入流保持旧状态并输出常值 |
| `slewRun_identity_max` | 输入都在 `[-ONE, ONE]` 时，`step ≥ 2·ONE` 流式输出恒等于输入（任意合法初态） |
| `slewRun_silence` | 任意 `step ≥ 0` 下，长为 `n` 的零输入流从零状态得到全零输出与零状态 |
| `slewRun_const` | 常值 `c`（值域内）从状态 `c` 出发，任意长的常值流输出与状态都不变（`step ≥ 0`） |

该模块只覆盖 `Slew` 节点的整数流式模型；不建模 `step` 取负或超界时的 Rust 拒绝路径、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphDcBlock.lean`（26 条）

模型：`dcRaw r x x1 y1 = (x - x1) * ONE + r * y1`，`dcStep r x x1 y1 = clip ((dcRaw r x x1 y1 + HALF) / ONE)`，对应 Rust `dcblock_step`（单输入隔直高通，`r ∈ [0, ONE]`）；`dcPush r (x1, y1) x` 返回 `(输出, (x, 输出))`，`dcRun` 按输入流线程化 `(x1, y1)` 状态并收集输出。

| 定理 | 内容 |
| --- | --- |
| `dcStep_bounds` / `dcStep_fits_i32` | 每步输出（削波后）恒在 `[-ONE, ONE]` 与 `i32` 范围，无需系数或初态假设 |
| `dcAcc_absLe` | `0 ≤ r ≤ ONE`、`x`/`x1`/`y1` 在 `[-ONE, ONE]` 时累加器绝对值不超过 `3·ONE²` |
| `dcAcc_add_half_fits_i64` | 任意 `|acc| ≤ 3·ONE²` 的累加器加 `HALF` 后仍落在 `i64` 范围（`3·2^60 + 2^29 < 2^63`） |
| `dcPush_out_absLe` / `dcPush_state_y_absLe` | `dcPush` 的输出与新状态的 `y` 分量恒在 `[-ONE, ONE]`（任意系数与初态） |
| `dcPush_silence` | 零输入与零状态保持静音（任意系数） |
| `dcStep_zero_state` | 零初态下首样本直通：`dcStep r x 0 0 = clip x` |
| `dcStep_identity_one` / `dcPush_identity` | `r = ONE` 且 `y1 = x1` 时在值域内 `dcStep` 输出 `x`，`dcPush` 得到 `(x, (x, x))` |
| `dcStep_zero_coef` | `r = 0` 时是饱和一阶差分：`dcStep 0 x x1 y1 = clip (x - x1)` |
| `dcRun_nil` / `dcRun_cons` | 空输入不改变状态；单步递归展开式 |
| `dcRun_outputs_length` | 处理 `xs` 的输出个数等于 `xs.length` |
| `dcRun_cons_zero` | 零初态首样本直通：第一个输出等于输入，其后状态为 `(x, x)` |
| `dcRun_outputs_bounded` | 处理任意输入流产生的每个输出都在 `[-ONE, ONE]` |
| `dcRun_state_y_bounded` | 初态 `y1` 在 `[-ONE, ONE]` 时，处理任意输入流后的最终 `y` 状态仍在 `[-ONE, ONE]` |
| `dcRun_state_bounded` | 初态 `(x1, y1)` 与输入都在 `[-ONE, ONE]` 时，最终状态两个分量都在 `[-ONE, ONE]` |
| `dcRun_append` | 分块可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys` |
| `dcRun_identity_aux` / `dcRun_identity` | `r = ONE`：初态满足 `y1 = x1`（零初态特例）时，值域内输入流输出恒等于输入 |
| `dcRun_silence` | 任意系数与步长下，长为 `n` 的零输入流从零状态得到全零输出与零状态 |
| `dcPush_zero_coef_equal` | `r = 0` 时连续两个相同输入输出 0、新状态 `(x1, 0)`（任意旧状态） |
| `dcRun_zero_coef_steady` / `dcRun_zero_coef_from_c` | `r = 0` 时状态 `(c, 0)` 在常值流 `c` 下是稳态，状态 `(c, c)` 经一个常值样本进入 `(c, 0)` |
| `dcRun_zero_coef_const` | `r = 0` 时常值输入从零初态出发：首样本直通为 `c`，其后全为 0 |

该模块只覆盖 `DcBlock` 节点的整数流式模型；不建模 `r` 越界时的 Rust 拒绝路径、编译器/硬件逐位精化、任意 `0 ≤ r < ONE` 的频响/收敛速度或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphClamp.lean`（26 条）

模型：`clampLimit l x = if x > l then l else if x < -l then -l else x`，对应 Rust `clamp_step`（单输入硬限幅，`l ∈ [0, ONE]`）；`clampRun` 对输入流逐样本应用并收集输出（节点无状态，对应跨块连续调用 `process_block`）。

| 定理 | 内容 |
| --- | --- |
| `clampLimit_bounds` | `0 ≤ l` 时输出恒在 `[-l, l]`（对任意输入 `x`，无需值域假设） |
| `clampLimit_absLe_one` / `clampLimit_fits_i32` | `0 ≤ l ≤ ONE` 时输出恒在 `[-ONE, ONE]` 与 `i32` 范围（任意输入） |
| `clampLimit_eq_self` | 值域内（`|x| ≤ l`）直通：`clampLimit l x = x` |
| `clampLimit_ge` | `l ≤ x` 时输出上限 `l` |
| `clampLimit_le_neg` | `x ≤ -l` 时输出下限 `-l` |
| `clampLimit_zero_input` | `l ≥ 0` 时零输入保持 0 |
| `clampLimit_zero_limit` | `l = 0` 时任意输入恒输出 0（恒静音） |
| `clampLimit_one` / `clampLimit_id_one` | `l = ONE` 时退化为 `clip x`（对任意 `x`）；值域内恒等直通 |
| `clampLimit_idem` | 幂等：`clampLimit l (clampLimit l x) = clampLimit l x`（`l ≥ 0`） |
| `clampLimit_symm` | 关于 0 对称：`clampLimit l (-x) = -clampLimit l x`（`l ≥ 0`） |
| `clampLimit_monotone` | 关于输入单调不降：`x ≤ y → clampLimit l x ≤ clampLimit l y`（`l ≥ 0`） |
| `clampLimit_nonneg` / `clampLimit_nonpos` | 非负输入输出非负、非正输入输出非正（`l ≥ 0`） |
| `clampRun_nil` / `clampRun_cons` | 空输入不产生输出；单步展开式 |
| `clampRun_outputs_length` | 输出个数等于输入个数 |
| `clampRun_outputs_bounded` | 合法限幅值下任意输出都在 `[-ONE, ONE]` |
| `clampRun_append` | 逐块可拼接：`clampRun l (xs ++ ys) = clampRun l xs ++ clampRun l ys` |
| `clampRun_idem` | 流式幂等：对已限幅的流再次限幅结果不变（`l ≥ 0`） |
| `clampRun_identity_one` | `l = ONE` 时值域内输入流输出恒等于输入 |
| `clampRun_zero_limit` | `l = 0` 时任意输入流输出全 0（长度不变） |
| `clampRun_zero_input` | `l ≥ 0` 时零输入流保持零输出 |
| `clampRun_ge_limit` / `clampRun_le_neg_limit` | 输入全 ≥ `l` 时输出全为 `l`；输入全 ≤ `-l` 时输出全为 `-l`（`l ≥ 0`） |

该模块只覆盖 `Clamp` 节点的整数模型；不建模 `l` 越界时的 Rust 拒绝路径、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphAbs.lean`（23 条）

模型：`absVal x = if x < 0 then -x else x`，对应 Rust `abs_step`（单输入全波整流）；`absRun` 对输入流逐样本应用并收集输出（节点无状态，对应跨块连续调用 `process_block`）。

| 定理 | 内容 |
| --- | --- |
| `absVal_nonneg` | 输出恒非负：`0 ≤ absVal x` |
| `absVal_bounds` / `absVal_fits_i32` | 值域内输入（`absLe x ONE`）时输出在 `[0, ONE]` 且在 `i32` 范围 |
| `absVal_zero` | 零输入保持 0：`absVal 0 = 0` |
| `absVal_of_nonneg` / `absVal_of_nonpos` | 非负输入直通；非正输入取 `-x` |
| `absVal_neg` | 关于 0 对称：`absVal (-x) = absVal x` |
| `absVal_idem` | 幂等：`absVal (absVal x) = absVal x` |
| `absVal_ge_self` / `absVal_ge_neg` | `x ≤ absVal x` 且 `-x ≤ absVal x` |
| `absVal_absLe_iff` | 全波整流不改变是否落在值域内：`absLe (absVal x) ONE ↔ absLe x ONE` |
| `absVal_mono_nonneg` | 非负区间单调不降：`0 ≤ x ≤ y → absVal x ≤ absVal y` |
| `absRun_nil` / `absRun_cons` | 空输入不产生输出；单步展开式 |
| `absRun_outputs_length` | 输出个数等于输入个数 |
| `absRun_outputs_nonneg` | 任意输入流的所有输出恒非负 |
| `absRun_outputs_bounded` | 值域内输入流的所有输出都在 `[-ONE, ONE]` |
| `absRun_append` | 逐块可拼接：`absRun (xs ++ ys) = absRun xs ++ absRun ys` |
| `absRun_idem` | 流式幂等：对已整流的流再次整流结果不变 |
| `absRun_symm` | 对称性：逐样本取负后的输入流输出不变 |
| `absRun_zero` | 零输入流保持零输出 |
| `absRun_of_nonneg` | 非负输入流恒等直通 |
| `absRun_const` | 常值输入流输出常值 `absVal c` |

该模块只覆盖 `Abs` 节点的整数模型；不建模编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphBias.lean`（25 条）

模型：`biasAdd b x = satAdd x b = clip (x + b)`，对应 Rust `bias_step`（单输入直流偏置，`b ∈ [-ONE, ONE]`）；`biasRun` 对输入流逐样本应用并收集输出（节点无状态，对应跨块连续调用 `process_block`）。

| 定理 | 内容 |
| --- | --- |
| `biasAdd_bounds` / `biasAdd_fits_i32` | 对任意偏置与输入输出恒在 `[-ONE, ONE]` 与 `i32` 范围 |
| `biasAdd_zero_bias` | `b = 0` 时值域内直通：`biasAdd 0 x = x` |
| `biasAdd_zero_input` | 零输入输出偏置本身：`biasAdd b 0 = b`（`|b| ≤ ONE`） |
| `biasAdd_eq_sum_of_absLe` | 和不越出值域时等于普通加法：`biasAdd b x = x + b` |
| `biasAdd_eq_one_of_ge` / `biasAdd_eq_neg_one_of_le` | 和达到上满幅饱和到 `ONE`；达到下满幅饱和到 `-ONE` |
| `biasAdd_one_one` / `biasAdd_neg_one_neg_one` | 两个正满幅相加仍为正满幅；两个负满幅相加仍为负满幅 |
| `biasAdd_one_neg_one` / `biasAdd_neg_one_one` | 偏置 `ONE` 把输入 `-ONE` 推到 0；偏置 `-ONE` 把输入 `ONE` 推到 0 |
| `biasAdd_comm_offset` | 偏置与样本可交换：`biasAdd b x = biasAdd x b` |
| `clip_monotone` | 硬削波单调不降：`x ≤ y → clip x ≤ clip y` |
| `biasAdd_mono_x` / `biasAdd_mono_b` | 对样本、对偏置分别单调不降 |
| `biasAdd_one_saturates_nonneg` / `biasAdd_neg_one_saturates_nonpos` | 偏置 `ONE` 把非负输入推到 `ONE`；偏置 `-ONE` 把非正输入推到 `-ONE` |
| `biasRun_nil` / `biasRun_cons` | 空输入不产生输出；单步展开式 |
| `biasRun_outputs_length` | 输出个数等于输入个数 |
| `biasRun_outputs_bounded` | 任意偏置与输入流的所有输出都在 `[-ONE, ONE]` |
| `biasRun_append` | 逐块可拼接：`biasRun b (xs ++ ys) = biasRun b xs ++ biasRun b ys` |
| `biasRun_zero_bias` | `b = 0` 时值域内输入流输出恒等于输入 |
| `biasRun_zero_input` | 零输入流输出长度相同的全 `b` 流（`|b| ≤ ONE`） |
| `biasRun_const` | 常值输入流输出常值 `biasAdd b c` |

该模块只覆盖 `Bias` 节点的整数模型；不建模 `b` 越界时的 Rust 拒绝路径、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphConst.lean`（14 条）

模型：`constRun c : Nat → List Int` 递归生成 `n` 个 `c` 的常量输出流（`0` 为空，`n+1` 为 `c :: constRun c n`），对应 Rust `Op::Const` 分支跨块输出同一常量（节点无状态、零输入、不占外部 `sources` 槽位）。

| 定理 | 内容 |
| --- | --- |
| `constRun_zero` / `constRun_succ` | 零长度为空流；单步展开为 `c :: constRun c n` |
| `constRun_length` | 输出个数等于请求长度 |
| `constRun_all_eq` | 输出流中所有样本都等于 `c` |
| `constRun_eq_replicate` | 常值流等于 `n` 个 `c` 的重复列表 |
| `constRun_bounds` / `constRun_fits_i32` | `|c| ≤ ONE` 时所有输出在 `[-ONE, ONE]` 与 `i32` 范围 |
| `constRun_append` | 逐块可拼接：`constRun c (m + n) = constRun c m ++ constRun c n` |
| `constRun_zero_value` / `constRun_one` / `constRun_neg_one` | `c = 0`/`ONE`/`-ONE` 时输出全 `0`/`ONE`/`-ONE` 的重复列表 |
| `constRun_map` | 逐样本映射 `f` 得到 `constRun (f c) n` |
| `constRun_one_sample` | 长度 1 的常值流是 `[c]` |
| `constRun_nonempty` | 请求长度为正时常值流非空 |

该模块只覆盖 `Const` 节点的整数输出流模型；不建模 `value` 越界时的 Rust 拒绝路径、外部 `sources` 槽位计数、延迟线、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphMinMax.lean`（42 条）

模型：`minVal a b = if a ≤ b then a else b`、`maxVal a b = if a ≤ b then b else a`，对应 Rust `Op::Min`/`Op::Max` 双输入选择分支的 `x.min(y)`/`x.max(y)`；`minRun`/`maxRun` 对两路输入流逐样本配对应用并收集输出（任一输入流耗尽即停止），对应跨块连续调用 `process_block`。

| 定理 | 内容 |
| --- | --- |
| `minVal_le_left` / `minVal_le_right` | `minVal a b` 不大于左输入、不大于右输入 |
| `minVal_eq_left` | `a ≤ b → minVal a b = a` |
| `minVal_eq_right` | `b ≤ a → minVal a b = b` |
| `minVal_comm` / `minVal_idem` | 取小可交换、幂等 |
| `le_minVal` | `x ≤ a → x ≤ b → x ≤ minVal a b` |
| `minVal_assoc` | 取小结合律 |
| `minVal_bounds` / `minVal_fits_i32` | 两输入在 `[-ONE, ONE]` 时取小输出在 `[-ONE, ONE]` 与 `i32` 范围 |
| `minVal_min_one` / `minVal_min_neg_one` | 值域内 `min(x, ONE) = x`、`min(x, -ONE) = -ONE` |
| `maxVal_ge_left` / `maxVal_ge_right` | `maxVal a b` 不小于左输入、不小于右输入 |
| `maxVal_eq_left` | `b ≤ a → maxVal a b = a` |
| `maxVal_eq_right` | `a ≤ b → maxVal a b = b` |
| `maxVal_comm` / `maxVal_idem` | 取大可交换、幂等 |
| `maxVal_le` | `a ≤ x → b ≤ x → maxVal a b ≤ x` |
| `maxVal_assoc` | 取大结合律 |
| `maxVal_bounds` / `maxVal_fits_i32` | 两输入在 `[-ONE, ONE]` 时取大输出在 `[-ONE, ONE]` 与 `i32` 范围 |
| `maxVal_max_neg_one` / `maxVal_max_one` | 值域内 `max(x, -ONE) = x`、`max(x, ONE) = ONE` |
| `minVal_maxVal` / `maxVal_minVal` | 格吸收律 `minVal a (maxVal a b) = a` 与 `maxVal a (minVal a b) = a` |
| `minRun_nil_left` / `minRun_nil_right` / `minRun_cons` | 空流侧输出为空；两路均非空时单步展开为 `minVal a b :: minRun as bs` |
| `minRun_comm` / `minRun_idem` | 交换两路输入流结果不变；对同一输入流重复取小结果不变 |
| `minRun_length` | 等长输入流配对取小后输出个数等于输入个数 |
| `minRun_bounded` | 两路输入流逐样本在 `[-ONE, ONE]` 内时取小流任意输出有界 |
| `minRun_append` | 等长前缀逐块可拼接：`minRun (xs ++ xs2) (ys ++ ys2) = minRun xs ys ++ minRun xs2 ys2` |
| `maxRun_nil_left` / `maxRun_nil_right` / `maxRun_cons` | 空流侧输出为空；两路均非空时单步展开为 `maxVal a b :: maxRun as bs` |
| `maxRun_comm` / `maxRun_idem` | 交换两路输入流结果不变；对同一输入流重复取大结果不变 |
| `maxRun_length` | 等长输入流配对取大后输出个数等于输入个数 |
| `maxRun_bounded` | 两路输入流逐样本在 `[-ONE, ONE]` 内时取大流任意输出有界 |
| `maxRun_append` | 等长前缀逐块可拼接：`maxRun (xs ++ xs2) (ys ++ ys2) = maxRun xs ys ++ maxRun xs2 ys2` |

该模块只覆盖 `Min`/`Max` 节点的整数选择模型；不建模输入路数不是 2 时的 Rust 拒绝路径、延迟线、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/GraphSquare.lean`（23 条）

模型：`squareStep x = clip ((x * x + HALF) / ONE)`，对应 Rust `Op::Square` 单输入平方分支的 `sat_shift_q30(i128::from(x) * i128::from(x))`；`squareRun` 把 `squareStep` 逐样本映射到输入流，对应无状态节点跨块连续调用 `process_block`。

| 定理 | 内容 |
| --- | --- |
| `square_nonneg` / `squareAcc_nonneg` | 任意整数平方非负；平方加 `HALF` 非负 |
| `squareStep_bounds` / `squareStep_nonneg` / `squareStep_le_one` | 输出恒在 `[-ONE, ONE]`、恒非负、不超过 `ONE` |
| `squareStep_fits_i32` | 输出落在 `i32` 范围内 |
| `squareStep_zero` / `squareStep_one` / `squareStep_neg_one` / `squareStep_half` | `0 → 0`、`ONE → ONE`、`-ONE → ONE`、`HALF → ONE/4` |
| `squareStep_neg` | 关于 0 对称：`squareStep (-x) = squareStep x` |
| `squareAcc_le_sq` / `squareAcc_absLe` | 值域内输入的平方不超过 `ONE²`，绝对值不超过 `ONE²` |
| `squareAcc_add_half_fits_i64` | 值域内输入平方加 `HALF` 仍落在 `i64` 范围 |
| `squareRun_nil` / `squareRun_cons` / `squareRun_single` | 空流、单步展开与单样本流 |
| `squareRun_length` | 输出个数等于输入个数 |
| `squareRun_bounded` / `squareRun_nonneg` | 任意输出在 `[-ONE, ONE]` 且恒非负 |
| `squareRun_append` | 逐块可拼接：`squareRun (xs ++ ys) = squareRun xs ++ squareRun ys` |
| `squareRun_neg` / `squareRun_replicate_zero` | 输入流逐样本取负输出不变；全零流映射为全零流 |

该模块只覆盖 `Square` 节点的整数平方模型；不建模输入路数不是 1 时的 Rust 拒绝路径、延迟线、编译器/硬件逐位精化或 PDC 拓扑传播（后者见 `Yue.Graph`/`Yue.GraphTopo`）。

### `Yue/Resample.lean`（12 条）

模型：`phaseAt up down n = (n * down) % up`，`centerAt up down n = (n * down) / up`，
`outCount up down len = ceilDivR (len * up) down`（`ceilDivR n d = (n + d - 1) / d`），
`latencyOut up down half = ceilDivR (half * up) down`。

| 定理 | 内容 |
| --- | --- |
| `ceilDivR_add_ge` | `0 < d → ceilDivR (a+b) d ≤ ceilDivR a d + ceilDivR b d`（向上取整除法的次可加性） |
| `phaseAt_lt` | `0 < up → phaseAt up down n < up` |
| `phaseAt_zero` | `phaseAt up down 0 = 0` |
| `centerAt_zero` | `centerAt up down 0 = 0` |
| `center_phase_decompose` | `centerAt up down n * up + phaseAt up down n = n * down` |
| `centerAt_mono` | `n1 ≤ n2 → centerAt up down n1 ≤ centerAt up down n2` |
| `phaseAt_period` | `phaseAt up down (n + up) = phaseAt up down n`（相位周期为 `up`） |
| `centerAt_period` | `0 < up → centerAt up down (n + up) = centerAt up down n + down`（每 `up` 个输出中心前进 `down`） |
| `outCount_zero` | `0 < down → outCount up down 0 = 0` |
| `outCount_mono` | `0 < down → len1 ≤ len2 → outCount up down len1 ≤ outCount up down len2` |
| `outCount_down_one` | `outCount up 1 len = len * up` |
| `outCount_latency_gap` | `0 < down → half ≤ len → outCount up down len ≤ outCount up down (len - half) + latencyOut up down half`（图侧 FIR 边延迟取整的输出充足性代数） |

### `Yue/ResampleFir.lean`（21 条）

模型：`ONE = 2^30`，`firMaxAbs` 是 257 抽头 Q31 点积的绝对值上界，`firOut` 将累加值加四舍五入偏移后右移并削波到 `[-ONE, ONE]`；`readyCount up down half len = outCount up down (len - half)` 表示已输入 `len` 样本时可中心对齐产出的输出数。

| 定理 | 内容 |
| --- | --- |
| `firMaxAbs_lt_i128` / `firMaxAbs_add_half_le` | 257 抽头极值界与加四舍五入偏移后仍严格落在 `i128` 范围 |
| `int_natAbs_le_of_absLe` / `absLe_of_int_natAbs_le` | 绝对值界与 `natAbs` 界互相转换 |
| `dot_natAbs_le` / `firAcc_bounded` | 点积与任意 257 项 FIR 累加的绝对值不超过 `firMaxAbs` |
| `firAcc_fits_i128` / `firAcc_add_half_fits_i128` | 累加值及加偏移后的整数均可用 `i128` 表示 |
| `firOut_bounds` / `firOut_fits_i32` | 削波输出在 `[-ONE, ONE]` 且落在 `i32` 范围 |
| `dot_replicate` / `mul_one_add_half_div` / `firOut_dc_gain` | 归一化系数（和 `ONE`）对常值合法输入输出恒等 |
| `add_lt_iff_lt_sub` / `lt_ceilDivR_iff` | 中心可用性与取整不等式的基础引理 |
| `centerAvailable_iff_lt_readyCount` / `readyCount_mono` | 中心可取当且仅当输出序号小于 `readyCount`，且 `readyCount` 对长度单调 |
| `readyCount_after_flush` / `flush_reaches_outCount` | flush 后 `readyCount = outCount`，追加 flush 可使所有输出可产出 |
| `chunkOutput_add` / `process_chunk_preserves_state` | 分块输出数可加，处理分块只推进输入数并保持下一输出序号一致 |

该模块不建模 Blackman 窗 sinc 系数生成、浮点频响/混叠/群延迟、环形缓冲索引或 Rust 逐位实现。

### `Yue/CertCover.lean`（23 条）

模型：频带量化分母 `bandScale = 4096`、半采样率网格端点 `bandHalf = 2048`；`gridCeil num den = (num * bandScale + (den - 1)) / den` 对应 Rust `cert::quantize_pass_ceil`，`gridFloor num den = (num * bandScale) / den` 对应 `quantize_stop_floor`；`ratLe aNum aDen bNum bDen` 用交叉相乘 `aNum * bDen ≤ bNum * aDen` 建模精确有理比较。`CertBoundsModel` 与 `CoverReq` 分别对应证书界与请求规格（复误差、阻带可选）。

| 定理 | 内容 |
| --- | --- |
| `ratLe_refl` / `ratLe_trans` | 交叉相乘有理比较自反与传递（传递要求中间分母为正） |
| `gridCeil_mul_ge` / `gridCeil_covers` | 向上量化满足 `num * bandScale ≤ gridCeil * den`，即请求通带不超过证书端点 `gridCeil/bandScale` |
| `gridCeil_minimal` | `num * bandScale ≤ bound * den → gridCeil num den ≤ bound`（`ceil` 是最小覆盖网格索引） |
| `gridCeil_le_half` | `2 * num ≤ den → gridCeil num den ≤ bandHalf`（通带不超过半采样率） |
| `gridFloor_mul_le` / `gridFloor_covers` | 向下量化满足 `gridFloor * den ≤ num * bandScale`，即证书阻带端点不高于请求阻带下界 |
| `gridFloor_maximal` | `bound * den ≤ num * bandScale → bound ≤ gridFloor num den`（`floor` 是最大不越过请求的网格索引） |
| `gridFloor_le_half` | `2 * num ≤ den → gridFloor num den ≤ bandHalf` |
| `gridFloor_le_gridCeil` | 同一请求的向下量化端点不超过向上量化端点 |
| `gridCeil_mono` / `gridFloor_mono` | 两个量化函数关于有理大小单调不减（分母为正） |
| `grid_exact_369` | 网格点 `369/4096` 上下量化都保持 `369` |
| `gridCeil_example_18_100` / `gridFloor_example_35_100` | `18/100` 向上量化为 `738/4096`；`35/100` 向下量化为 `1433/4096`（与 Rust 测试用例一致） |
| `grid_half_exact` / `gridFloor_zero` | `1/2` 精确量化到 `bandHalf`；零请求向下量化为 0 |
| `passCovered_of_gridCeil` / `stopbandCovered_of_gridFloor` | 若证书端点为量化值且分母为 `bandScale`，则通带/阻带覆盖谓词成立 |
| `covers_iff_components` | `covers` 等价于五项检查（通带覆盖、纹波、复误差、阻带覆盖、阻带幅度）的合取，对应 Rust `SpecCheck::all_ok` |
| `passCovered_weaken` / `stopbandAmpOk_weaken` | 覆盖/幅度检查可经有理传递性向更弱请求（更低通带或更宽容差）弱化 |

该模块只建模频带量化方向与精确有理比较；不建模 Rust 浮点输入转网格时的位模式、`u32` 溢出、整表整数证书谓词（后者见独立研究工程）。证书生成器仍为 Rust 实现，Rust 到 Lean 的逐位精化未形式化。

### `Yue/CertQuantize.lean`（21 条）

模型：`validBand num den` 表示 `0 < den ∧ 0 < num ∧ 2*num ≤ den`（精确正有理数 `num/den` 且不超过 `1/2`）；四个函数直接复用 `CertCover` 的 `gridCeil`/`gridFloor`/`bandScale`/`bandHalf`。`passCeilLoop num den fuel n` 在 `n < 2048 ∧ n*den < num*bandScale` 时把 `n` 加一并消耗燃料；`stopFloorLoop num den fuel n` 在 `0 < n ∧ num*bandScale < n*den` 时把 `n` 减一。`quantizePass` 用 `gridFloor` 并检查 `1 ≤ n < 2048`；`quantizePassCeil` 用 `gridCeil`、运行 `bandHalf` 步 `passCeilLoop` 并检查 `0 < n < 2048`；`quantizeStopFloor` 用 `gridFloor`、运行 `stopFloorLoop` 并检查 `0 < n < 2048`；`quantizeStop` 取 `min gridCeil bandHalf` 并检查 `0 < n < 2048`。

| 定理 | 内容 |
| --- | --- |
| `passCeilLoop_fixed` / `stopFloorLoop_fixed` | 在 `gridCeil`/`gridFloor` 上修正循环的继续条件均为假，任意燃料下循环不改变值 |
| `gridCeil_pos` | 合法输入下 `gridCeil` 严格为正 |
| `quantizePass_eq_none_of_not_valid` | 非法输入（`¬ validBand`）返回 `none` |
| `quantizePass_eq_some_iff` / `quantizePass_eq_none_iff` | 合法输入下 `some n ↔ n = gridFloor ∧ 1 ≤ n < 2048`；`none` 为否定 |
| `quantizePass_sound` | 返回 `some n` 时 `n*den ≤ num*bandScale`，即向下量化不越过请求 |
| `quantizePassCeil_eq_some_iff` / `quantizePassCeil_eq_none_iff` | 合法输入下 `some n ↔ n = gridCeil ∧ n < 2048`；否则 `none` |
| `quantizePassCeil_covers` | 返回 `some n` 时 `num*bandScale ≤ n*den`，即向上量化覆盖请求 |
| `quantizeStopFloor_eq_some_iff` / `quantizeStopFloor_eq_none_iff` | 合法输入下 `some n ↔ n = gridFloor ∧ 1 ≤ n < 2048`；否则 `none` |
| `quantizeStopFloor_sound` | 返回 `some n` 时 `n*den ≤ num*bandScale` |
| `quantizeStop_eq_some_iff` / `quantizeStop_eq_none_iff` | 合法输入下 `some n ↔ n = gridCeil ∧ n < 2048`；否则 `none` |
| `quantizeStop_covers` | 返回 `some n` 时 `num*bandScale ≤ n*den` |
| `quantizePass_example_18_100` / `quantizePassCeil_example_18_100` | `18/100` 向下/向上分别得到 `737`/`738` |
| `quantizeStopFloor_example_35_100` / `quantizeStop_example_35_100` | `35/100` 向下/向上分别得到 `1433`/`1434` |
| `quantize_half_boundary` | `1/2` 量化为 `2048`，四个函数均返回 `none` |

该模块建模的是精确有理数上的量化方向、`[1, 2047]` 接受条件与修正循环；不建模 Rust 输入 `f64` 的位模式、`passband * 4096.0` 的舍入、`floor`/`ceil` 的浮点结果、`is_finite`、`as u64` 转换、`f64::from(u32)` 或 `u32` 溢出，也不做 Rust 源码逐位抽取。

### `Yue/CertSuggest.lean`（20 条）

模型：固定二进网格 `1/2^exp` 上的向上取整。`upDiv a b = (a + (b - 1)) / b`（`b > 0`），`dyadicCeil num den exp = upDiv (num * 2^exp) den`，`dyadicCovers num den exp k : Prop := num * 2^exp ≤ k * den` 对应 `Rational::upper_f64` / `SuggestedTolerances` 的数学核心；`BoundModel`、`SuggestBounds`、`SuggestedDyadic` 建模纹波/复误差/可选阻带界与建议结果。

| 定理 | 内容 |
| --- | --- |
| `upDiv_mul_ge` / `upDiv_minimal` | 向上整除的覆盖下界 `a ≤ upDiv a b * b` 与最小性（`b > 0`） |
| `dyadicCeil_mul_ge` / `dyadicCeil_covers` | `den > 0` 时二进向上取整覆盖原有理界（交叉相乘形式） |
| `dyadicCeil_minimal` / `dyadicCeil_self_covers` | 任何覆盖同一有理界的网格分子不小于 `dyadicCeil`；取它本身时满足覆盖谓词 |
| `dyadicCeil_zero` / `dyadicCeil_den_one` / `dyadicCeil_exp_zero` | 零界取整为 0；分母 1 无舍入；`exp=0` 退化为整数向上取整 |
| `dyadicCeil_mono_num` | 分子单调不降（分母为正） |
| `dyadicCeil_example_third` / `_half` / `_zero` / `_third_eight` | 具体计算：`1/3 → 2/4`、`1/2 → 2/4`、`0/5 → 0/8`、`1/3 → 3/8` |
| `suggest_ripple_covers` / `suggest_complex_covers` / `suggest_stop_covers` | 建议容差的纹波、复误差与阻带项分别覆盖原证书界（阻带为存在性形式） |
| `suggest_all_cover` / `suggest_ripple_minimal` | 三项合并覆盖谓词；纹波建议分子最小性 |
| `suggest_exists_and_sound` | 正分母证书界总能得到覆盖且最小的二进建议存在性汇总 |

该模块只建模固定二进分数网格上的向上取整与最小性；不建模 IEEE-754 浮点解析/舍入到最近偶、次正规数、`f64::next_up` 位级实现或 Rust 逐位精化（见 README 未证列表）。

### `Yue/F64Upper.lean`（26 条）

模型：非负有限 binary64 位模式表示为 11 位指数域与 52 位尾数域（符号位固定 0），`packed exp frac = exp * 2^52 + frac` 对应 `f64::to_bits()` 去掉符号位后的 63 位；`WellFormed` 限制 `exp ≤ 2046`、`frac ≤ 2^52 - 1`。`scaled` 把位模式解码为精确值乘以 `2^1074` 的整数（`exp = 0` 为次正规数 `frac`，否则 `(frac + 2^52) * 2^(exp - 1)`）；`nextUp` 在尾数未满时尾数加一、满时指数加一尾数归零；`Covers num den b` 即交叉相乘 `num * 2^1074 ≤ b.scaled * den`；`upperStep` 对应 `upper_f64` 的决策：覆盖则保持近似位模式，否则上移一个相邻位模式。

| 定理 | 内容 |
| --- | --- |
| `nextUp_of_lt` / `nextUp_of_ge` | 尾数未满/全满两种 `nextUp` 位域结果 |
| `packed_nextUp` / `packed_injective` | 合法输入打包位模式恰加一；合法位模式由打包值唯一确定 |
| `scaled_zero` / `scaled_smallest_subnormal` / `scaled_one` / `scaled_half` | 0、最小次正规、1.0、0.5 的精确缩放解码示例 |
| `nextUp_wellFormed` / `scaled_nextUp_gt` | `nextUp` 在下一指数仍有限时保持合法；`scaled` 严格增大（含最大有限值上移到指数 2047 的扩展值） |
| `covers_mono_scaled` | 覆盖关系对更大幅值的位模式单调 |
| `covers_half_bits` / `upperStep_half_exact` | `1/2` 的位模式精确覆盖 `1/2`，且 `upperStep` 原文保留 |
| `upperStep_eq_self` / `upperStep_eq_next` / `upperStep_cases` | 两个分支的精确化简与输出二选一 |
| `upperStep_packed_le` / `upperStep_result_packed_bounds` / `upperStep_advances_on_fail` | 输出打包位模式只可能不变或恰加一；未覆盖时必进位 |
| `upperStep_covers` / `upperStep_of_fail_covers` / `upperStep_preserves_cover` | 近似值或后继至少一个覆盖时输出必覆盖；失败且后继覆盖时输出后继 |
| `upperStep_self_minimal` / `upperStep_next_minimal` / `upperStep_minimal` | 两个分支的最小覆盖性：严格前驱全部不覆盖时，输出覆盖且没有任何更小合法位模式覆盖 |
| `upperStep_is_least_cover` | 汇总：输出覆盖、最小、且打包位模式至多 `guess + 1` |

该模块只建模位域解码、精确有理比较、`nextUp` 位递增与最小覆盖选择。`Rational::value()` 的 IEEE-754 round-to-nearest-even 除法规格、`IsRNE` 正确性与 `upperStep` 的最小覆盖端到端链路见 `Yue/F64Round.lean`；`f64::to_bits()` 位布局的 Rust 逐位实现、`le_f64` 的 `u128` 溢出分支与真实硬件除法指令本身仍是接口前提。

### `Yue/F64Round.lean`（45 条）

模型：`u32` 范围（`1 ≤ num,den ≤ 2^32-1`）的精确商在 `[2^-32, 2^32]` 内，按 binary64 正规数区间建模：`floorK num den = Nat.log2 ((num * 2^32) / den)` 给出缩放指数 `K ∈ [0,63]`，`normNumerator num den = num * 2^(84 - K)` 满足 `den * 2^52 ≤ A < den * 2^53`；`roundSig A den` 对商 `q = A/den` 与余数 `r = A%den` 做最近舍入、平局取偶（`2r<den` 取 `q`，`den<2r` 取 `q+1`，相等时取偶），`ofSig K R` 组装 `{exp := K+991, frac := R-2^52}`（`R=2^53` 进位为 `{exp:=K+992, frac:=0}`）；`rneDivBits num den = ofSig (floorK num den) (roundSig (normNumerator num den) den)` 是规格模型。`IsNearest`/`IsTieEven`/`IsRNE` 用缩放整数距离与尾数奇偶定义 RNE 语义。

| 定理 | 内容 |
| --- | --- |
| `floorK_bounds` / `normNumerator_bounds` | `den*2^K ≤ num*2^32 < den*2^(K+1)`、`K≤63`，且归一化分子落在 `[den*2^52, den*2^53)` |
| `roundSig_bounds` / `roundSig_eq_div_rem_le` / `roundSig_eq_succ_rem_ge` / `roundSig_tie_cases` | 舍入结果在 `[2^52,2^53]` 且为 `q` 或 `q+1`；两分支对应的余数不等式；平局时按奇偶选 `q`/`q+1` |
| `ofSig_scaled` / `ofSig_nextUp` / `ofSig_wellFormed` / `ofSig_succ_packed` | `ofSig K R` 的缩放值为 `R*2^(K+990)`，后继为 `ofSig K (R+1)`（含进位），打包位模式加一，合法范围 |
| `normNumerator_mul_pow` / `rneDivBits_scaled` / `rneDivBits_wellFormed` | 精确缩放恒等式 `A*2^(K+990)=num*2^1074`；`rneDivBits` 的缩放值、合法性与打包值 |
| `rneDivBits_covers_iff` / `ofSig_covers_iff` / `rneDivBits_cover_or_next` | 覆盖关系化为 `A ≤ R*den`；`rneDivBits` 或其 `nextUp` 必覆盖精确商 |
| `rneDivBits_prev_no_cover` | 任何合法且打包值严格更小的位模式都不覆盖 `num/den` |
| `rneDivBits_isNearest` / `rneDivBits_isTieEven` / `rneDivBits_isRNE` | `rneDivBits` 是全部合法 binary64 中距离最近者，且平局取偶，满足 `IsRNE` |
| `rneDivBits_upperStep_least_cover` | 接 `upperStep_minimal`：`upperStep num den (rneDivBits num den)` 覆盖 `num/den` 且是所有合法位模式中的最小覆盖者 |
| `absDiff_*` / `AP_*` / `qdenP_*` / `succ_qdenP_*` / `mul_pow_le_iff` | 距离、乘积重排与最小覆盖算术辅助引理 |

该模块建模 IEEE-754 RNE 除法规格与 `upper_f64` 的端到端决策，不执行或抽取真实硬件 `f64` 除法指令；Rust `f64::from(u32)`、`to_bits`、`next_up` 的逐位实现仍是 Rust 到 Lean 的接口前提（`Rational::value()` 在 u32 分子分母下无次正规/溢出，与 `rneDivBits` 对应）。`cmp_nonneg_f64` 的整数比较算法另由 `Yue/F64Cmp.lean` 建模并证明等于精确交叉相乘比较；Rust 侧 `cmp_nonneg_f64` 已修复 `0` 对次正规数误走溢出分支返回 `Greater` 的真实 bug（现返回 `Less`），并新增 `rational_bit_level_boundaries_match_exact_cross_multiplication` 宿主位级边界测试覆盖 `0`、最小次正规、`1/u32::MAX`、`u32::MAX` 与相邻浮点方向；该测试与接口假设核对本身不是 Rust 源码到 Lean 的逐位精化。

### `Yue/F64Cmp.lean`（6 条）

模型：在 `Yue.F64Upper.F64Bits` 上逐分支复刻 `Rational::cmp_nonneg_f64` 的整数比较算法。`leadingZeros128 x` 返回 128 位无符号数的前导零计数，`checkedMul128 a b` 对应 `u128::checked_mul`（乘积小于 `2^128` 时返回 `some (a*b)`，否则 `none`）；`cmpNonnegF64 num den b` 覆盖零值快路径、次正规数（`shift = 1074`）、正常数正指数分支（`1075 ≤ exp`，先 `checkedMul128 den mantissa`，溢出或移位过大快捷返回 `Less`）和负指数分支（`shift = 1075 - exp`，零分子快捷返回 `Less`，移位过大或前导零不足快捷返回 `Greater`）；`exactCmp num den b := compare (num * 2^1074) (b.scaled * den)` 是精确交叉相乘比较。

| 定理 | 内容 |
| --- | --- |
| `compare_mul_pos` | 正整数乘子保持 `Nat.compare` 结果 |
| `mul_lt_two_pow` / `checkedMul128_eq_some` | 两侧分别小于 `2^m`/`2^n` 的乘积小于 `2^(m+n)`；乘积小于 `2^128` 时 `checkedMul128` 返回 `some (a*b)` |
| `pow128_le_of_leadingZeros_lt` / `pow128_le_of_shift_ge` | 前导零计数小于移位量或移位量至少 128 时，移位结果至少为 `2^128` |
| `cmpNonnegF64_eq_exact` | 在 `num,den ≤ 2^32-1`、`den ≥ 1`、`b.WellFormed` 前提下，逐分支整数模型等于精确交叉相乘比较 |

该模块建模的是 Rust 整数算法的 `Nat`/`Ordering` 位级代数模型，不建模 `f64::to_bits()` 位提取、真实硬件 `f64` 指令或编译器溢出检查；`phases_can_meet_spec` 的完整整数实现、以及 Rust 源码到 Lean 的自动抽取仍是接口前提。

### 独立研究：多相 FIR 解析界（不计入主工程条数）

[研究工程](../../research/resample-error-bound/) 固定 Lean / Mathlib v4.36.0，未接入主工程或 CI。符号及待证目标见 [SPEC](../../research/resample-error-bound/SPEC.md)。下表的“已证”仅指实数、复数与整数模型；浮点对拍不构成数值证书。

| 里程碑 | 已证 | 带假设或未证 |
| --- | --- | --- |
| [M1](../../research/resample-error-bound/Fir/M1.lean) | [零相位](../../research/resample-error-bound/Fir/ZeroPhase.lean) `sine_tail` / `rect_formula` / `zero_phase_rate`：边缘外显式 `O(1/(2K+1))`；`continuous_proto`、`response_deriv`、`cell_bound`、`sinc_truncation`：`2K+1` 项矩形截断，单元误差 `E=‖H(v)−b‖+r‖D(v)‖+r²Σ|h|x²` | 闭式要求 `a=0,0<β≤1`。单元法要求 `a∈[0,1)`，`(K+1)r≤1`。未认证具体网格的浮点取值。 |
| [M2](../../research/resample-error-bound/Fir/M2.lean) | `window_bounds`、`window_deriv`、`slope_bound`（含 ±1），`translation`、`shifted_bound`、`blackman_band`、`phase_slope`、`slope_cell` | 相位斜率界要求复误差 < 1；不是常群延迟证明。 |
| [M3](../../research/resample-error-bound/Fir/M3.lean) | `schedule`、`period`、`tone_factor`、`tone_bound`、`alias_stop`、`sideband_bound`、`band_bound`：去载波后每个归一化 DFT 分量也受相位最大值约束 | 正比率、线性稳态单音；全带要给出单元覆盖。有限多频点及边界见后文；不外推到连续谱。 |
| [M4](../../research/resample-error-bound/Fir/M4.lean) | `sin23_error`（实数多项式），`quant_error`、`shift_error`、`dc_loss`、`table_error`、`quantized_band`、`output_error`、`generated_output`、`scheduled_band`、`tone_output_error` | `LocalErrors` 分列原型、窗与乘积误差。最近偶数模型中的合法行无夹取，尚未逐位精化到 Rust。 |
| [逐操作误差](../../research/resample-error-bound/Fir/PrototypeError.lean) | `loop_exact`、`loop_roundoff`、`sinPiF_error`、`window_budget`、`argument_gap`、`concrete_errors`、`concrete_raw`、`concrete_output`：单个原始系数误差 ≤ `1/2500000`；输出误差 ≤ DC 偏差 + 中心夹取损失 + `1/4800` | `Arithmetic` 三项基础条件；合法的相位、比率、抽头数与样本。未形式化具体平台的正确舍入。 |
| [固定表证书](../../research/resample-error-bound/Fir/Halfband.lean) | `checks_sound`、`mirror_response`、`halfband_checks`、`halfband_pass`、`halfband_stop`、`halfband_mass`、`halfband_output`：65 个整数的连续带内复增益误差和带外幅度分别 ≤ `1/3000` | 固定 `48→24 kHz`，绝对频率 0–9 和 15–24 kHz。与 Rust 表逐项对拍，不是跨平台精化。 |
| [多相功率判据](../../research/resample-error-bound/Fir/Power.lean) | `autocorrelation`、`power_sound`、`row_derivative`、`pass_power`、`row_pass`：非对称整数抽头的全带平方模和导数界 | 仿射余弦区间须覆盖目标带，逐相位检查长度、DC 及残差。 |
| [任意连续频带证书](../../research/resample-error-bound/Fir/Certificate.lean) | `passOKG` / `stopOKG`、`pass_power_general`、`row_pass_general`、`row_stop_general`、`certificate_pass_rows`、`certificate_stop_rows`、`pass_cover_from_ratio`、`stop_cover_from_ratio`、`cos_lower_le_quarter`、`cos_lower_ge_quarter`、`cos_upper_le_quarter`、`cos_upper_ge_quarter`、`cos_lower_le_quarter_tight`（四阶通带下界）、`row_symmetric_real`、`symmetric_complex_bound`、`row_pass_symmetric`、`certificate_pass_rows_symmetric`、`symmetric_complex_bound_of_ripple`：任意 `b,r,d` 仿射余弦覆盖、整表连续通带/阻带界、`up=1` 对称行的实响应复误差界与无斜率纹波复误差界 | 通用整数判据由 Rust 独立实现并在有限样例对拍；Rust 到 Lean 的逐位精化未形式化。对称行复误差结论只对 `up=1` 且系数关于中心对称的整表成立。 |
| [一般行紧复误差界](../../research/resample-error-bound/Fir/ComplexBound.lean) | `norm_sub_one_le_of_norm_arg`、`row_pass_complex_tight`、`certificate_pass_rows_tight`：模纹波与相位分离的复几何界；任意 `u>0`（含 `u>1` 非对称行）的对数导数相位界与 `min(err, √(δ²+(1+δ)(M·A)²))` 整表通带复误差界 | 相位界依赖 `WithinPass` 的 `err<1`、覆盖区间与对数导数；不替代 Rust 到 Lean 的逐位精化，也不处理非覆盖频点。 |
| [有理覆盖扫描](../../research/resample-error-bound/Fir/RatioCover.lean) | `bestRatioAbove_sound`、`passPickRatio_cover`、`stopPickRatio_cover`：Rust `best_ratio_above` 的精确整数扫描返回 `2≤d≤maxDen`、`0<r<d`、`num*d≤den*r`；`pass_cover` / `stop_cover` 四分支有理公式经 `bestRatioAbove` 生成的 `(b,r,d)` 满足 `pass_cover_from_ratio` / `stop_cover_from_ratio` 并覆盖相应频带；`certificate_pass_rows_ratio` / `certificate_stop_rows_ratio` 将扫描三元组接到整表连续通带/阻带证书 | 只证 Lean 模型中的精确整数公式与覆盖结论；未抽取 Rust 源码或证明 `u128` 溢出、`f64` 量化与逐位精化。 |
| [频带量化有理模型](../../research/resample-error-bound/Fir/RatioQuantize.lean) | `quantizePassCeil_eq_some_iff`、`quantizeStopFloor_eq_some_iff`、`quantizePassCeil_sound`、`quantizeStopFloor_sound`、`certificate_pass_rows_at_rated_band`、`certificate_stop_rows_at_rated_band` 等：`gridCeil`/`gridFloor` 精确整数网格，`passCeilLoop`/`stopFloorLoop` 修正循环不动点，通带向上/阻带向下覆盖，以及从有理请求频带到整表 `WithinPass`/阻带幅度界的端到端证书 | 输入 `f64` 抽象为精确正有理数，未建模 `f64` 乘法/`floor`/`ceil`/`is_finite`/转换舍入；不是 Rust 位级精化。 |
| [斜率误差界整数模型](../../research/resample-error-bound/Fir/RatioSlope.lean) | `ceilDiv_le_iff`、`errorBoundNum_eq_some_iff`、`errorBoundNum_some_iff_fromErr_le`、`minimumSlope_eq_fromErrNum`、`errorBoundNum_some_iff_minimumSlope_le`、`errorBoundNum_sound`、`minimumSlope_le_four`、`certificate_pass_rows_at_rated_band_error_bound`、`certificate_pass_rows_at_rated_band_minimum_slope`：`error_bound_num` 的精确整数刻画、正 `pass_n` 下 `minimum_slope` 化简为 `from_err` 及成功等价性、由误差分子导出 `2πn/S ≤ slope·(e/10^9)`、`pass_n<2048` 时 `minimumSlope≤4`，以及去掉独立 `hA`/`he` 假设的整表通带证书 | `errorBoundNum` 只用自然数精确运算，未建模 `u64`/`u128` 溢出、`f64` 容差转换为有理数、`required_slope` 二分或 `slopeOKB` 单调性；结论仍是 Lean 模型定理。 |
| [斜率阈值二分搜索](../../research/resample-error-bound/Fir/RatioSearch.lean) | `searchMinAux_spec`、`searchMin_leastOK`、`slopeOKB_eq_true`、`errorBoundNum_antitone`、`errorBoundNum_none_of_lt_minimumSlope`、`slopeOKB_below_minimumSlope_false`、`slopeOKB_mono`、`requiredSlopeModel_leastOK`、`requiredSlopeRustModel_leastOK`、`certificate_pass_rows_at_rated_band_required_slope`：带燃料二分搜索正确性、`slopeOKB` 向上封闭、`required_slope` 返回最小可行阈值，以及由该阈值得到的整表通带证书 | 未建模 `u64`/`u128` 溢出、`f64` 容差转有理数、`required_ripple_den`/`required_stop_den` 或 Rust 源码逐位精化。 |
| [纹波/阻带阈值二分](../../research/resample-error-bound/Fir/RatioThreshold.lean) | `rippleOKB_eq_true`、`stopOKB_eq_true`、`rippleOKB_zero_false`、`stopOKB_zero_false`、`RippleOK_mono_up`、`StopOK_mono_up`、`rippleOKB_mono`、`stopOKB_mono`、`requiredRippleDenModel_leastOK`、`requiredStopDenModel_leastOK`、`requiredRippleRustModel_leastOK`、`requiredStopRustModel_leastOK`、`certificate_pass_rows_at_rated_band_required_ripple`、`certificate_stop_rows_at_rated_band_required_stop`、`minimumSlope_le_maxGainDenNat`：`required_ripple_den` / `required_stop_den` 的带燃料二分最小阈值模型、端到端整表通带/阻带证书，以及合法通带量化下 `minimum_slope` 不超过 `MAX_GAIN_DEN` | 未建模 `f64` 容差转有理数、`u64`/`u128` 溢出、`Ld = 0` 或 Rust 源码逐位精化；`required_ripple_den` 中的 `(2*r-1)` 使用自然数截断减法。 |
| [binary64 位级比较模型](../../research/resample-error-bound/Fir/F64Cmp.lean) | `cmpNonnegF64_eq_exact`、`leF64_eq_true_iff`：在非负有限位模式 `F64Bits` 上逐分支建模 `Rational::cmp_nonneg_f64` 的零值、次正规、正负指数、`u128` 溢出与前导零快捷分支，证明与精确交叉相乘比较等价；`leF64` 仅拒绝 `Greater` | 不执行真实 `to_bits` 指令；符号位固定为 0、有限非负位模式与 `u32` 范围分子分母为输入前提，仍不证明 Rust 源码逐位精化。 |
| [f64 容差阈值模型](../../research/resample-error-bound/Fir/RatioFloatThreshold.lean) | `rippleOKBF64_eq_true_iff`、`stopOKBF64_eq_true_iff`、`slopeOKBF64_eq_true_iff`、`slopeOKBF64_eq_slopeOKB`、`requiredRippleDenF64Model_leastOK`、`requiredStopDenF64Model_leastOK`、`requiredSlopeF64Model_leastOK`、`certificate_pass_rows_at_rated_band_required_ripple_f64`、`certificate_stop_rows_at_rated_band_required_stop_f64`、`certificate_pass_rows_at_rated_band_required_slope_f64`：把位模式容差直接接入三个 `required_*` 搜索谓词与最小阈值模型，并给出整表通带/阻带端到端证书 | 将 f64 位模式精确值写作 `b.scaled / 2^1074`，不建模 `to_bits`/硬件指令；`required_*` 中的搜索循环仍是带燃料模型，未建模 `u64`/`u128` 数值溢出或 Rust 源码逐位精化。 |
| `phases_can_meet_spec` 剪枝模型 | `lake build Fir.RatioPrune` | 研究工程 Lean 证明 | 完整建模 `phases_can_meet_spec` 对 `half_len` 的剪枝路径：`PruneSpec`/`symmetricRow`/`phasePruneOK`/`pruneRowsOK`/`pruneStopSelect`/`phasesCanMeetSpecModel` 与 `PruneFeasible`，证明 `phasesCanMeetSpecModel_true_of_feasible`（可行证书必过剪枝）与 `phasesCanMeetSpecModel_false_imp_not_feasible`（剪枝否定排除所有可行证书） |
| 驱动到剪枝桥接 | `lake build Fir.RatioPruneBridge` | 研究工程 Lean 证明 | `pruneFeasible_of_rowsEstimate_some`：顶层 `certifyWithModeRowsEstimate` 成功且输出 `ripple`/`slope`/`stopQ` 满足请求 binary64 容差时构造 `PruneFeasible`；`phasesCanMeetSpecModel_true_of_rowsEstimate_some`：该成功设计必通过 `phases_can_meet_spec` 剪枝；同时将剪枝模型和 `PruneFeasible` 的 `stop_b` 修正为 `r-d` |
| `covers_spec` 布尔镜像与剪枝闭包 | `lake build Fir.RatioCovers` | 研究工程 Lean 证明 | `SpecCheckModel`/`specCheckOK` 镜像 `check_spec` 五项比较；`specCheckModel_allOk_eq_true_iff` 分量刻画；`pruneFeasible_of_specCheck` / `phasesCanMeetSpecModel_true_of_specCheck` 由覆盖检查推出可行与通过剪枝；`specCheckModel_passbandCovered_eq_true` / `specCheckModel_stopbandCovered_eq_true` 由量化方向自动填充频带覆盖 |
| `min_verified_half_len` 扫描循环 | `lake build Fir.RatioHalfSearch` | 研究工程 Lean 证明 | 建模 `1..=128` 带燃料扫描循环 `halfSearchModel` / `minVerifiedHalfModel`；`halfSearchModel_some_iff` / `minVerifiedHalfModel_some_spec` 返回首个同时通过剪枝与验证的候选，`halfSearchModel_none_iff` 精确刻画无候选分支，`minVerifiedHalfModel_eq_unpruned_of_sound` 证明剪枝可靠时与无剪枝扫描一致，并具体实例化到 `phasesCanMeetSpecModel` |
| `min_verified_half_len` 具体验收闭环 | `lake build Fir.RatioMinHalf` | 研究工程 Lean 证明 | `specAcceptModel` 把逐候选验收具体化为顶层行驱动成功且 `specCheckOK` 五项全过；`specAcceptModel_true_imp_phasesCanMeetSpec` 证明验收必过剪枝；`minVerifiedHalfSpecModel_some_spec` / `minVerifiedHalfSpecModel_none_iff` 刻画具体扫描的首个接受候选与无候选分支；`minVerifiedHalfSpecModel_eq_unpruned` 证明剪枝不改变最小验证半长 |
| [可行参数最大化搜索](../../research/resample-error-bound/Fir/RatioMaximize.lean) | `upLoopAux_spec`、`downLoopAux_spec`、`binLoopAux_spec`、`maximizeFeasible_some_spec`、`maximizeFeasible_none_iff`：`maximize_feasible` 的带燃料上升探针、下降探针与区间二分模型，向上/向下封闭谓词下返回可行域最大参数与 `none` 分支等价 | 以带燃料模型建模 Rust 泛型循环；初值估计、准备期系数谓词与 `certify_with_mode` 高层控制流分别由 `RatioEstimate`、`RatioPreparedPower`、`RatioCertify` 补齐；仍不证明 Rust 源码逐位精化。 |
| [准备期系数谓词](../../research/resample-error-bound/Fir/RatioPreparedPower.lean) | `preparePower_ok_eq_powerOK`、`preparePassPhase_eq_some_iff`、`preparePassPhase_passOKG`、`prepareStopPhase_stopOKG`、`certificate_pass_rows_at_rated_band_prepared`、`certificate_stop_rows_at_rated_band_prepared`：`PreparedPower::prepare`/`ok` 与 `prepare_pass_phase`/`prepare_stop_phase` 的精确整数模型，缓存谓词与 `powerOK` 的等价，以及不含抽象 `hok` 的整表通带/阻带证书 | 只建模 Lean 整数运算，不抽取 Rust 源码或证明 `i64`/`i128`/`BigInt` 实现逐位精化。 |
| [`certify_with_mode` 控制流](../../research/resample-error-bound/Fir/RatioCertify.lean) | `certifyWithModeCore_spec`、`certifyWithModeCore_none_iff`、`certifyWithModeCore_certificate`：按 `maximizeFeasible okRipple`、`maximizeFeasible okSlope`、`errorBoundNum`、可选 `maximizeFeasible okq` 建模高层控制流，返回可行且最大的纹波/斜率与可选阻带阈值，`none` 当且仅当纹波、斜率、误差分子或可选阻带搜索在对应下界处失败，并组装整表通带 `WithinPass` 与阻带幅度界 | 谓词 `okRipple`/`okSlope`/`okStop` 以抽象函数传入，由准备期谓词与 `RatioThreshold`/`RatioSearch` 模型实例化；定量化/相位准备仍在参数中给出，未形式化 Rust 源码逐位精化。 |
| [具体行谓词与端到端实例化](../../research/resample-error-bound/Fir/RatioRows.lean) | `passRippleRowsOK_down`、`passSlopeRowsOK_down`、`stopQRowsOK_down`、`passRippleRowsOK_phase`、`passSlopeRowsOK_phase`、`stopQRowsOK_phase`、`certifyWithModeRows_spec`、`certifyWithModeRows_certificate`、`certifyWithModeRows_none_iff`：逐行 `passRippleRowsOK`/`passSlopeRowsOK`/`stopQRowsOK` 谓词、正数域向下封闭、逐相 prepared 检查与 DC/长度不变量抽取，从系数行直接到整表通带 `WithinPass` 与阻带幅度界的端到端证书，以及返回 `none` 时四段析取失败条件的精确刻画 | 谓词在正数域向下封闭，0 不在最大化搜索域内；Rust `i64`/`i128`/`BigInt` 逐位精化仍未形式化。 |
| [`certify_with_mode` 顶层驱动](../../research/resample-error-bound/Fir/RatioDriver.lean) | `certifyWithModeRowsEstimate_certificate`、`certifyWithModeRowsEstimate_none_iff`：组合 `estimateBand` 初值估计、`minimumSlope`、三个 `maximizeFeasible` 搜索与具体行谓词，证明顶层驱动成功即输出整表通带/阻带连续证书，并在量化频带输入下完整刻画返回 `none` 的失败分支 | `estimateBand` 沿用理想实数网格模型；不建模 `f64` 舍入与 Rust 源码逐位精化。 |
| [初值估计模型](../../research/resample-error-bound/Fir/RatioEstimate.lean) | `estimateBand_gain_nonneg`、`estimateBand_deriv_nonneg`、`initialRippleEstimate_bounds`、`initialSlopeEstimate_bounds`、`estimatedPassInitialBounds`、`estimatedStopInitialBounds`：`estimate_band` 理想实数网格扫描与 `initial_ripple`/`initial_slope` 的 clamp 初值公式及区间界 | `estimate_band` 用理想实数三角与响应函数建模，不建模 `f64` 三角函数与舍入；初值只证 clamp 区间，不证估计质量。 |
| [`phases_can_meet_spec` 剪枝模型](../../research/resample-error-bound/Fir/RatioPrune.lean) | `phasesCanMeetSpecModel_true_of_feasible`、`phasesCanMeetSpecModel_false_imp_not_feasible`：按 Rust 分支建模 `up`/`half` 边界保护、`quantizePassCeil`/`passPickRatio`、f64 纹波/斜率/阻带阈值选择、`up=1` 对称行判定、`preparePassPhase`/`prepareStopPhase` 的逐相 `PreparedPower` 检查与全部相位聚合；若存在满足请求容差的可行证书则剪枝返回 `true`，返回 `false` 即排除所有可行证书 | 使用 Lean 侧 `F64Bits`/有理量化/准备期模型的组合，未形式化 Rust 扁平 `i64` 系数切片与 `BigInt` 逐位抽取，也不对 `half_len` 间作单调性假设。 |
| [驱动到剪枝桥接](../../research/resample-error-bound/Fir/RatioPruneBridge.lean) | `pruneFeasible_of_rowsEstimate_some`、`phasesCanMeetSpecModel_true_of_rowsEstimate_some`：从 `certifyWithModeRowsEstimate = some res` 经 `certifyWithModeCore_spec` 抽取可行 `ripple`/`slope`/`stopQ`，结合请求容差与量化/覆盖假设构造 `PruneFeasible` 并推出 `phasesCanMeetSpecModel = true` | 阈值是否满足请求容差作为外部假设传入；仍需 `stopD > 0` 以保证顶层停带谓词向下封闭，未形式化 Rust 扁平系数与 `BigInt` 逐位实现。 |
| [`covers_spec` 布尔镜像与剪枝闭包](../../research/resample-error-bound/Fir/RatioCovers.lean) | `specCheckModel_allOk_eq_true_iff`、`specCheckModel_passbandCovered_eq_true`、`specCheckModel_stopbandCovered_eq_true`、`pruneFeasible_of_specCheck`、`phasesCanMeetSpecModel_true_of_specCheck`：把 `check_spec` 的通带覆盖、纹波、复误差、阻带覆盖与阻带幅度五项比较写成 `specCheckModel`，证明五项全过时顶层驱动成功设计为 `PruneFeasible` 且不被剪枝拒绝，并证明量化方向自动满足两个频带覆盖项 | `SpecCheckModel` 用 `rippleOKBF64`/`slopeOKBF64`/`stopOKBF64` 表示有理界与 f64 容差比较；证书构造仍由顶层模型抽象给出，未做 Rust 扁平系数逐位抽取。 |
| [`min_verified_half_len` 扫描循环](../../research/resample-error-bound/Fir/RatioHalfSearch.lean) | `halfSearchModel_some_iff`、`halfSearchModel_none_iff`、`minVerifiedHalfModel_some_spec`、`halfSearchModel_eq_unpruned_of_sound`、`minVerifiedHalfModel_eq_unpruned_of_sound`、`minVerifiedHalfModel_phasesCanMeetSpecModel_eq_unpruned`：把 `DesignSpec::min_verified_half_len` 的 `half_len in 1..=128` 扫描建模为带燃料递归 `halfSearchModel`；返回候选当且仅当它是窗口中首个同时通过剪枝与验证的索引，`none` 当且仅当窗口内无候选；若剪枝在窗口内对已接受候选可靠，则剪枝扫描与无剪枝扫描返回同一最小 `half_len`，并具体实例化到 `phasesCanMeetSpecModel` | 只建模扫描控制流与剪枝/验证两个布尔谓词；`accept` 谓词和 `rowsOf K` 的具体生成仍由调用方给出，未形式化 Rust 迭代器与 `verify_spec` 内部逐位实现。 |
| [`min_verified_half_len` 具体验收闭环](../../research/resample-error-bound/Fir/RatioMinHalf.lean) | `specAcceptModel_eq_true_iff`、`specAcceptModel_true_imp_phasesCanMeetSpec`、`minVerifiedHalfSpecModel_some_spec`、`minVerifiedHalfSpecModel_none_iff`、`minVerifiedHalfSpecModel_eq_unpruned`：把每次 `verify_spec(self)?.accepted()` 建模为运行 `certifyWithModeRowsEstimate` 并对结果要求 `specCheckOK` 五项全过；证明验收候选必过 `phasesCanMeetSpecModel` 剪枝，具体扫描 `minVerifiedHalfSpecModel` 返回 `1..=128` 中首个有验收见证的 `K` 且更小候选均无见证，返回 `none` 当且仅当窗口内无验收见证，且剪枝扫描与无剪枝扫描结果相同 | 行驱动与 `check_spec` 仍是 Lean 模型；`rowsOf K` 的系数生成、`CoefficientsTooLarge` 分支、Rust 迭代器与扁平系数逐位实现未形式化；`specAcceptModel` 复用带停带的驱动路径，未覆盖无阻带 `stopband: Option` 分支。 |
| [证书完整字段与 `check_spec` 位级比较](../../research/resample-error-bound/Fir/RatioCertStruct.lean) | `checkSpecModel_passbandCovered_eq_true_iff`、`checkSpecModel_rippleOk_eq_true_iff`、`checkSpecModel_complexOk_eq_true_iff`、`checkSpecModel_stopbandCovered_eq_true_iff`、`checkSpecModel_stopbandAmplitudeOk_eq_true_iff`、`checkSpecModel_allOk_eq_true_iff`：`RatBound` / `ContinuousCertificateModel` / `CertifiedStopbandModel` / `DesignSpecModel` 完整字段，`checkSpecModel` 镜像 `check_spec` 五项比较并逐项归约到 `F64Cmp` 的 `leF64` / `geF64` 交叉相乘不等式 | 只证 Lean 位模式模型中的比较等价；`F64Bits` 非负有限域与 `u32` 分子分母作为合法前提，未抽取 Rust 位指令实现。 |
| [无阻带路径与可选阻带驱动](../../research/resample-error-bound/Fir/RatioOptionalStop.lean) | `certifyWithModeRowsEstimateOptional_some_eq`、`certifyWithModeCore_stopQ_none_of_none_ok`、`certifyWithModeCore_stopQ_some_of_some_ok`、`certifyWithModeRowsEstimateOptional_none_stopQ`、`certifyWithModeRowsEstimateOptional_certificate`：`stopband = None` 时跳过阻带量化/估计/准备/最大化并返回 `stopQ = none`，`some` 分支与旧驱动定义相同；成功时给出通带整表 `WithinPass` 与可选阻带幅度界 | `none` 分支直接复用高层控制流与行证书；`some` 分支复用原顶层驱动证书；未新增频率估计或 `f64` 舍入精化。 |
| [系数表生成与 `CoefficientsTooLarge` 跳过](../../research/resample-error-bound/Fir/RatioBuild.lean) | `validateCountModel_eq_some_iff`、`validateCountModel_eq_none_iff`、`coefficientsTooLarge_eq_true_iff`、`coeffCountModel_le_maxCoefficients`、`coefficientsTooLarge_eq_false_of_bounds`、`rowsOfFlat_length`、`rowsOfFlat_rowAt`、`rowsOfFlat_row_length`、`withHalfLenRowsModel_eq_some_of_flat`、`halfSearchWithSkip_eq_of_skip_false`、`minVerifiedHalfFlatModel_eq_minVerifiedHalfSpecModel`、`minVerifiedHalfFlatModel_some_spec`：建模 `validate_count` / `MAX_COEFFICIENTS` 与 `CoefficientsTooLarge` 跳过分支、扁平系数切片与带跳过扫描，证明合法窗口内跳过永不触发且成功候选带首个拒绝见证 | 系数表由 `flatOf K` 抽象提供，未抽取 Rust 迭代器、真实分配器与 `i64`/`BigInt` 逐位实现；`u≤2048` 与 `K≤128` 下跳过分支不可达。 |
| [证书实数语义与端到端声音性](../../research/resample-error-bound/Fir/RatioSpecSound.lean) | `f64Bits_le_valueReal_iff`、`f64Bits_ge_valueReal_iff`、`ratBound_valueReal_le_f64_iff`、`f64Bits_le_valueReal_iff_rat`、`checkSpecModel_allOk_real_bounds`、`certificateOfCore_wellFormed`、`symmetricRow_eq_true_iff`、`rippleBound_self_ok`、`certifyWithModeCore_facts`、`certifyWithModeRowsEstimateOptional_facts`、`certificateOfCore_passband_sound`、`certificateOfCore_stopband_sound`、`certificateOfCore_checkSpec_sound`：把 `check_spec` 位级比较化为 binary64/有理精确值实数不等式，由核心结果界推出证书字段合法，桥接布尔对称行与解析 `SymmetricRow`，并证明驱动成功且 `checkSpecModel` 全过时整表通带纹波/复误差与可选阻带幅度均满足规格的实数值界 | 解析响应定理建立在 Lean 的理想化实数频响 `H`、`WithinPass`、量化频带与 `certifyWithModeRowsEstimateOptional` 控制流模型上；binary64 规格值用 `scaled/2^1074` 表示，未抽取 Rust 迭代器、`f64` 三角函数/估计采样或硬件浮点逐位实现。 |
| [子区间模式与 `certify_with_mode` 模式分派](../../research/resample-error-bound/Fir/RatioSubset.lean) | `gridCeil_le_bandHalf`、`gridFloor_le_bandHalf`、`quantizePassFloor_eq_some_iff`、`quantizeStopCeil_eq_some_iff`、`quantizePassFloor_sound`、`quantizeStopCeil_sound`、`certificateOfCore_quantized_passband_sound`、`certificateOfCore_quantized_stopband_sound`、`certifyWithModeRowsEstimateSubset_none_sound`、`certifyWithModeRowsEstimateSubset_some_sound`、`certifyWithModeRowsEstimateSubset_checkSpec_sound`、`certifyWithModeRowsEstimateMode_requestCovering_none_driver`、`certifyWithModeRowsEstimateMode_requestCovering_some_driver`：建模 `RequestedSubset` 的向下/向上量化、两种覆盖模式分派与估计端点，证明子区间方向、量化频带上的通带/阻带解析声音性、驱动声音性及 `checkSpecModel` 通过后的规格频带声音性，并将覆盖模式归约到已证可选阻带驱动 | 量化输入为精确有理频带 `num/den`，未抽取 Rust `f64` 的 `floor`/`ceil`、`is_finite` 与 `as u64` 位级实现；`certifyWithModeRowsEstimateMode` 的估计端点用精确实数有理值表示，`estimate_band` 内部仍为理想实数网格模型。 |
| [binary64 频带桥接与模式证书端到端声音性](../../research/resample-error-bound/Fir/RatioF64Mode.lean) | `f64BandDen_pos`、`bandPair_valid`、`bandPair_valid_iff`、`f64Bits_valueReal_eq_scaled_div_bandDen`、`f64Band_passCeil_covers`、`f64Band_stopFloor_covers`、`gridCeil_le_of_cover`、`gridFloor_ge_of_lower`、`f64Band_passCeil_least`、`f64Band_stopFloor_greatest`、`certifyWithModeCertificate_requestCovering_facts`、`certificateOfMode_requestCovering_sound`、`certificateOfDesignSpec_f64_requestCovering_sound`、`certificateOfDesignSpec_f64_noStop_sound`：用 `F64Bits.bandPair` 把 `DesignSpecModel` 的 binary64 通带/阻带位模式转成 `(scaled, 2^1074)` 有理频带，证明 `quantizePassCeil` / `quantizeStopFloor` 的实值覆盖与最小/最大网格点，定义返回 `(passN, stopN, res)` 的完整驱动 `certifyWithModeCertificate` 并证明覆盖模式成功事实，将模式分派、`certificateOfCore` 与 `checkSpecModel` 组合为直接以 binary64 频带为输入的整表端到端频响界定理（含无阻带推论） | `F64Bits` 仍是位模式模型而非 Rust `f64` 指令逐位精化，`bandPair` 使用统一分母 `2^1074`；端到端定理以完整驱动成功及 `checkSpecModel` 五项全过为前提，行生成器与 `f64` 乘法/向下取整硬件语义未形式化。 |
| [`design_verified` 标准档位候选与端到端声音性](../../research/resample-error-bound/Fir/RatioDesign.lean) | `qualityHalfModel_order`、`planQualityHalfModel_eq_some`、`qualityCandidatesModel_sorted`、`qualityCandidatesModel_mem_spec`、`qualityCandidatesModel_covers`、`qualityCandidatesModel_bounds`、`searchFirstAccept_none_iff`、`searchFirstAccept_some_min`、`designVerifiedModel_some_accept`、`designVerifiedModel_some_min`、`designVerifiedModel_none_iff`、`designVerifiedModel_some_iff_exists`、`designVerifiedModel_some_range`、`designVerifiedAcceptModel_stopN_le`、`designVerifiedModel_sound`：建模 `DesignSpec::design_verified` 的标准四档半长计算、候选去重有序化、首个验收档位扫描、无解/存在刻画与最小半长；成功返回时直接推出覆盖模式完整驱动见证、证书 `checkSpecModel` 五项全过、阻带网格不越界及整表通带/阻带真实频响界 | 标准档位域限定合法比例 `0 < u ≤ 2048`、`0 < down` 且默认/档位半长不超过 128，故 `CoefficientsTooLarge` 跳过分支在本模块不可达；候选列表依赖 `qualityHalfModel_order` 的单调性而非 Rust `sort_by_key` 的排序实现；`rowsOf` 仍作为抽象行生成器输入，未抽取 Rust `f64` 乘法与硬件舍入。 |
| [`diagnose_verified` 与 `min_verified_half_len` 诊断/扫描闭环](../../research/resample-error-bound/Fir/RatioDesignDiag.lean) | `verifySpecModel_accepted_eq_true_iff`、`attemptOfCandidate_accepted_eq_true_iff`、`diagnoseAttemptsModel_mem_iff`、`diagnoseAttemptsModel_length`、`diagnoseAttemptsModel_length_le_four`、`diagnoseAttemptsModel_sorted`、`diagnoseAttemptsModel_bounds`、`diagnoseAttemptsModel_covers_half`、`diagnoseVerifiedModel_accepted_eq_true_iff`、`diagnoseVerifiedModel_accepted_iff_designVerifiedModel_some`、`diagnoseVerifiedModel_accepted_iff_designVerifiedModel_ne_none`、`diagnoseVerifiedModel_has_accepted_attempt`、`designVerifiedModel_some_imp_diagnose_attempt`、`coverAcceptModel_eq_true_iff`、`minVerifiedHalfCoverModel_some_spec`、`minVerifiedHalfCoverModel_none_iff`、`minVerifiedHalfCoverModel_eq_unpruned_of_sound`、`minVerifiedHalfCoverUnprunedModel_some_spec`、`minVerifiedHalfCoverUnprunedModel_none_iff`、`minVerifiedHalfCoverUnprunedModel_some_le_designVerified_some`、`minVerifiedHalfCoverModel_some_le_designVerified_some`、`minVerifiedHalfCoverModel_some_sound`：建模 `verify_spec` 的证书/检查结果与 `diagnose_verified` 的逐档位诊断列表及 accepted 标志，证明诊断接受与 `design_verified` 存在成功选择等价并给出被接受诊断记录；建模 `min_verified_half_len` 的剪枝后验收扫描与无剪枝扫描，证明首个性、无解刻画、剪枝可靠时二者相等、返回值不大于标准 `design_verified` 半长，并端到端推出完整覆盖驱动与真实频响界 | `minVerifiedHalfCoverModel` 的剪枝谓词使用 `designToPruneSpec` 转换；`minVerifiedHalfCoverModel_eq_unpruned_of_sound` 与 `minVerifiedHalfCoverModel_some_le_designVerified_some` 的可靠性假设已由后续 `Fir/RatioPruneCover.lean` 的 `pruneFeasible_of_designCheck` / `phasesCanMeetSpecModel_true_of_designAccept` 自动推出；`verifySpecModel` 仍使用统一分母 `2^1074` 的位模式模型，未抽取 Rust `f64` 指令。 |
| [剪枝可行性与 `min_verified_half_len` 可靠性闭环](../../research/resample-error-bound/Fir/RatioPruneCover.lean) | `designToPruneSpec_wellFormed`、`designToPruneSpec_validPass`、`pruneFeasible_of_designCheck`、`phasesCanMeetSpecModel_true_of_designAccept`、`minVerifiedHalfCoverModel_eq_unpruned_of_legal`、`minVerifiedHalfCoverModel_none_iff_unpruned_of_legal`、`minVerifiedHalfCoverModel_some_le_designVerified_some_of_legal`、`designVerifiedModel_none_of_minVerifiedHalfCoverModel_none`：证明 `designToPruneSpec` 保持容差合法并转出合法通带；从覆盖模式完整驱动成功与 `checkSpecModel` 五项全过直接构造 `PruneFeasible`，从而让任意覆盖验收候选自动通过 `phasesCanMeetSpecModel`；在合法输入上推出剪枝扫描等于无剪枝扫描、无解刻画等价、标准 `design_verified` 成功时的自定义扫描上界，以及剪枝无解推出标准设计无解，完全去掉 `hsound` 可靠性假设 | 合法输入限制为 `0 < u ≤ 2048`、`0 < K ≤ 128`、每个候选行满足 `(rowsOf K).length = u`、`spec.F64BandValid` 与 `spec.WellFormed`；`F64Bits` 仍为统一分母 `2^1074` 的位模式模型，未抽取 Rust `f64` 乘法/舍入指令、行生成器内部实现或 `f64` 硬件语义。 |
| [扁平系数表与 `min_verified_half_len` 完整扫描](../../research/resample-error-bound/Fir/RatioFlatCover.lean) | `withHalfLenRowsModel_flat_eq_some`、`minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds`、`minVerifiedHalfCoverFlatModel_eq_unpruned_of_legal`、`minVerifiedHalfCoverFlatModel_none_iff`、`minVerifiedHalfCoverFlatModel_some_le_designVerified_some_of_legal`、`designVerifiedModel_none_of_minVerifiedHalfCoverFlatModel_none`、`minVerifiedHalfCoverFlatModel_some_spec`、`minVerifiedHalfCoverFlatModel_some_sound`：证明扁平系数表在 `with_half_len` 分配模型中精确切成 `u` 个相行；定义含 `CoefficientsTooLarge` 跳过、相位剪枝与覆盖验收的 `minVerifiedHalfCoverFlatModel`，证明合法窗口内等于对 `rowsOfFlat` 相行的 `minVerifiedHalfCoverModel`；推出合法输入上剪枝/无剪枝相等、无解刻画、标准 `design_verified` 成功时半长上界、剪枝无解推出标准设计无解、成功候选的跳过标志与首个性，以及从实际扁平行系数行到真实通带/阻带频响界的端到端声音性 | `flatOf` 抽象表示各 `K` 的扁平系数表，定理只要求它在合法窗口内长度为 `coeffCountModel u K`；未抽取 Rust 实际系数生成器、`i64`/`BigInt` 逐位算术、`with_half_len` 分配器或 `f64` 指令，`F64Bits` 仍为统一分母 `2^1074` 的位模式模型。 |
| [Rust 自定义 BigInt 逐肢算术模型](../../research/resample-error-bound/Fir/RatioBigInt.lean) | `bigBase_pos`、`bigBase_gt_one`、`limbVal_append`、`limbVal_digitsOf`、`limbsLtBase_digitsOf`、`limbVal_trimZeros`、`limbsLtBase_trimZeros`、`limbVal_addMagAux`、`limbVal_addMagModel`、`limbsLtBase_addMagAux`、`limbsLtBase_addMagModel`、`limbVal_subMagModel`、`limbVal_mulOne`、`limbsLtBase_mulOne`、`length_addMagModel_left`、`length_addShifted`、`limbVal_addShifted`、`limbVal_replicate_zero`、`limbsLtBase_replicate_zero`、`limbsLtBase_addShifted`、`limbVal_mulMagModel`、`limbsLtBase_mulMagModel`、`bigIntModel_value_zero`、`bigIntModel_value_one`、`bigIntModel_value_fromNat`、`bigIntModel_value_fromInt`、`bigIntModel_value_negated`、`bigIntModel_value_abs`、`bigIntModel_value_mulI64`、`bigIntModel_value_mul`：用小端 base-`2^32` 肢列表建模 Rust `cert.rs` 的 `BigInt`，证明 `digitsOf`/去零保值、`add_mag`/`sub_mag` 进位借位循环的值正确性与 `u32` 肢范围不变式、`mul_i64` 乘进位与 `mul_mag` 偏移累加的值正确性；建立带符号 `BigIntModel` 并证明构造、取反、绝对值、`mul_i64`、`mul` 的值语义 | 有符号 `add`/`sub` 与语义绝对值比较已由 `Fir/RatioBigIntSigned.lean` 建模，`cmp_abs` 的长度 + 逆序字典序迭代器比较与 `cmp_signed`/`le` 已由 `Fir/RatioBigIntCompare.lean` 建模；肢运算以自然数 `div`/`mod 2^32` 表达而非 `u32`/`u64`/`u128` 机器截断，`BigInt::is_zero` 对非规范零肢（全零但非空）的假设也未单独约束；`Vec` 原地实现仍由 `List Nat` 语义模型抽象，Rust 源码当前没有 `to_i64`/`to_i128`/`to_f64` 方法。 |
| [Rust 自定义 BigInt 规范形与有符号加减法](../../research/resample-error-bound/Fir/RatioBigIntSigned.lean) | `limbsCanonical_nil`、`limbsCanonical_single`、`limbsCanonical_cons_cons`、`limbsCanonical_trimZeros`、`limbsCanonical_digitsOf`、`limbVal_lt_pow_base`、`limbVal_ge_pow_pred`、`length_le_of_limbVal_le`、`subMagModel_value_of_le`、`limbsLtBase_negated`、`limbsCanonical_negated`、`bigIntModel_value_add`、`bigIntModel_value_sub`：定义最高端非零的规范形并证明 `trimZeros`/`digitsOf` 产生规范形；证明肢受限规范数的值上下界与长度单调性（绝对值大者肢数不少），由此自动满足 `sub_mag` 长度前提；定义语义绝对值比较 `BigIntModel.cmpAbs` 与有符号 `add`/`sub`，证明同号相加、零特判、异号按绝对值比较相减的值语义 | 有符号加减法要求两操作数的肢列表已规范且每个肢落在 `u32` 内；`cmpAbs` 使用 `limbVal` 数值比较，其与 Rust `cmp_abs` 长度 + 逆序字典序迭代器实现的等价及 `cmp_signed`/`le` 控制流已由 `Fir/RatioBigIntCompare.lean` 证明；加减法输出自动保持规范形与 `u32` 肢范围已由 `Fir/RatioBigIntCanonical.lean` 证明；`Vec` 原地实现由 `List Nat` 语义模型抽象，Rust 源码当前没有 `to_i64`/`to_i128`/`to_f64` 方法。 |
| [Rust 自定义 BigInt 结果规范形与肢范围闭包](../../research/resample-error-bound/Fir/RatioBigIntCanonical.lean) | `limbsCanonical_addMagAux`、`limbsCanonical_addMagModel`、`limbsLtBase_subMagAux`、`limbsLtBase_subMagModel`、`limbsCanonical_subMagModel`、`limbsCanonical_mulMagAcc`、`limbsCanonical_mulMagModel`、`bigIntModel_wellFormed_zero`、`bigIntModel_wellFormed_one`、`bigIntModel_wellFormed_fromNat`、`bigIntModel_wellFormed_fromInt`、`bigIntModel_wellFormed_negated`、`bigIntModel_wellFormed_abs`、`bigIntModel_wellFormed_mulI64`、`bigIntModel_wellFormed_mul`、`bigIntModel_wellFormed_add`、`bigIntModel_wellFormed_sub`：证明 `add_mag` 进位循环在规范输入与 `u32` 肢范围内输出规范，`sub_mag` 借位循环输出肢仍小于 `2^32` 且经 `trimZeros` 规范，`mul_mag` 累加最终去零规范；定义 `BigIntModel.WellFormed` 并证明构造器、取反、绝对值、`mulI64`、`mul`、`add`、`sub` 均保持良构 | 规范形引理仍要求加法输入肢落在 `u32` 内；`WellFormed` 不约束 `neg` 与零肢列表的匹配（零值允许任一符号位，与 Rust 表示一致）；`cmp_abs`/`cmp_signed`/`le` 的迭代器与比较控制流已由 `Fir/RatioBigIntCompare.lean` 建模；Rust 源码当前没有 `to_i64`/`to_i128`/`to_f64` 方法；`Vec` 原地实现仍由 `List Nat` 语义模型抽象。 |
| [Rust 自定义 BigInt 比较与 `le` 控制流](../../research/resample-error-bound/Fir/RatioBigIntCompare.lean) | `cmpLex_cons_cons`、`compare_add_mul_eq`、`cmpLex_reverse_eq_compare_limbVal`、`limbVal_lt_of_length_lt`、`cmpAbsRustModel_eq_compare_limbVal`、`limbVal_pos_of_canonical_nonempty`、`compare_int_natCast`、`compare_int_neg_natCast`、`cmpAbsRustModel_eq_cmpAbs`、`cmpSignedModel_eq_compare_value`、`leModel_eq_true_iff`：定义逆序字典序 `cmpLexModel`、长度 + 逆序迭代器比较 `cmpAbsRustModel`、符号分派与双零特判 `cmpSignedModel`、`!matches!(_, Greater)` 的 `leModel`；证明 `cmp_abs` 与 `limbVal` 数值比较等价且等于 `BigIntModel.cmpAbs`，`cmp_signed` 等于 `compare x.value y.value`，`le` 返回 `true` 当且仅当 `x.value ≤ y.value` | 等价定理要求两操作数 `BigIntModel.WellFormed`（肢范围 + 规范形）；`cmpLexModel` 以 `List.reverse` + 列表字典序建模 `iter().rev().cmp`，不抽取向迭代器与 `Ordering` 枚举的机器表示；`Vec` 原地实现以 `List Nat` 抽象；Rust 源码当前没有 `to_i64`/`to_i128`/`to_f64` 方法。 |
| [Rust 自定义 BigInt 零/正判定与 `cmp_abs` 精确加减法](../../research/resample-error-bound/Fir/RatioBigIntAddRust.lean) | `isZeroModel_eq_true_iff`、`isPositiveModel_eq_true_iff`、`absRustModel_eq_abs`、`addRustModel_wellFormed`、`addRustModel_value`、`subRustModel_wellFormed`、`subRustModel_value`：建模 Rust `is_zero` / `is_positive` / `abs` 与基于 `cmp_abs` 的 `add` / `sub` 控制流；证明零与正判定的整数值刻画、`abs` 与 `BigIntModel.abs` 相等、同号 `add_mag` 与异号 `match cmp_abs` 三路分派的加减法值语义及良构闭包 | 值语义与良构闭包要求输入 `BigIntModel.WellFormed`；`addRustModel` 的异号分支按 `cmpAbsRustModel` 的 `Ordering` 分派，未单独抽取 Rust `Vec` 原地 `push`/`pop` 与 `Ordering` 枚举机器表示。 |
| [Rust 自定义 BigInt 逐肢整数构造](../../research/resample-error-bound/Fir/RatioBigIntFrom.lean) | `fromU64Rust_value`、`fromU64Rust_wellFormed`、`fromI64Rust_value`、`fromI64Rust_wellFormed`、`limbsLtBase_i128Raw`、`limbVal_i128Raw_eq_of_lt`、`limbVal_i128Limbs_eq_of_lt`、`fromI128Rust_wellFormed`、`fromI128Rust_value`：用 `u64Limbs` 与 `i128Raw` / `i128Limbs = trimZeros i128Raw` 建模 Rust `BigInt::from_u64` / `from_i64` / `from_i128` 的逐肢分支与去高零，证明整数值语义、`u32` 肢范围与规范形良构闭包 | `fromI64Rust_wellFormed` 要求 `z.natAbs < 2^64`，`fromI128Rust_value` 要求 `z.natAbs < 2^128`，对应 Rust 源类型范围；仍使用 `List Nat` 抽象而非 `Vec<u32>` 原地存储。 |
| [Rust 自定义 BigInt 系数流水线与谓词](../../research/resample-error-bound/Fir/RatioBigIntPower.lean) | `combineBig_value`、`combineBig_wellFormed`、`timesI64Big_value`、`timesI64Big_wellFormed`、`sweepBig_value`、`sweepBig_wellFormed`、`backwardBig_value`、`backwardBig_wellFormed`、`preparePowerBig_value`、`preparePowerBig_preparePower`、`preparePowerBig_wellFormed`、`okBig_eq_preparedPower_ok`、`preparePowerBig_ok_eq`：建模 `combine` / `times_i64` / `sweep` / `backward` / `PreparedPower::prepare` / `PreparedPower::ok` 的整数系数流水线，证明逐点值语义、良构闭包、`Fir.preparePower` 桥接及 `okBig` 与 `PreparedPower.ok` 等价 | 系数列表以 `List BigIntModel` 抽象而非 Rust `Vec` 原地存储；`okBig` 等价要求输入与 `PreparedPower` 各字段良构。 |
| [Rust 自定义 BigInt 十进制 Display 模型](../../research/resample-error-bound/Fir/RatioBigIntDisplay.lean) | `displayBase_pos`、`displayBase_gt_one`、`bigVal_nil`、`bigVal_cons`、`length_divPassBig`、`divPassBig_spec`、`length_divPassLittle`、`divPassLittle_spec`、`divPassLittle_rem_lt`、`displayParts_nil`、`displayParts_chunks`、`displayParts_bounded`、`decDigits_value`、`decDigits_digitsLt10`、`length_decDigits_le`、`displayBase_eq_ten_pow`、`length_pad9`、`pad9_value`、`pad9_digitsLt10`、`formatChunks_value`、`formatChunks_digitsLt10`、`displayDecimalDigits_value`、`displayDecimalDigits_digitsLt10`、`displayNegPrefix_eq_true_iff`、`displayNegPrefix_eq_true_iff_value_neg`、`displayChars_zero`、`displayString_zero`、`displayDecimalDigits_of_limbs_nil`、`displayChars_of_limbs_nil`、`displayString_of_limbs_nil`：建模 Rust `Display for BigInt` 的 `10^9` 分组长除法与十进制格式化，证明逐肢除法商余关系、分组分解、补零与数值重组、符号位判定和零值输出 | 以 `List Nat` 抽象 `Vec<u32>` 原地修改，输出以字符列表/字符串模型表述；不抽取 `std::fmt::Formatter` 的格式化基础设施与 `u64` 机器截断。 |
| [Rust 自定义 BigInt 自相关滞后与能量模型](../../research/resample-error-bound/Fir/RatioBigIntLags.lean) | `autocorrLagRust_eq_lagSum`、`autocorrLagsRust_eq_range_map`、`lagSum_eq_lags_getD`、`autocorrLagsRust_eq_lags`、`autocorrLagsRust_length`、`energy0Rust_eq_energy0`、`lagsToBigRust_wellFormed`、`lagsToBigRust_value`、`energyToBigRust_wellFormed`、`energyToBigRust_value`、`lagsToBigRust_autocorr_value`、`preparePowerBig_autocorr_preparePower`：建模 `autocorr_lags_i128` 外层 lag 循环与内层点积累加、`energy0_i128` 平方和及 `lags_to_big`；证明循环等于 `lagSum` 结构递推、`autocorrLagsRust = Fir.lags`、`energy0Rust = Fir.energy0`，`i128` 到 `BigIntModel` 的良构与整数值语义，并从行系数经 BigInt 自相关滞后与能量端到端推出 `Fir.preparePower` 结果 | 模型以精确 `Int` 表示 `i128` 数学值，不抽取机器溢出回绕；`lagsToBigRust_value` / `energyToBigRust_value` 及端到端桥接要求各滞后与能量绝对值小于 `(2^32)^4 = 2^128`（`fromI128Rust_value` 的范围前提）；`Vec` 原地分配与迭代器协议未单独抽取。 |
| [Rust `prepare_stop_phase` / `prepare_pass_phase` 源码级入口](../../research/resample-error-bound/Fir/RatioBigIntPhases.lean) | `i128Fits_natAbs_lt_bigBase_pow4`、`i32Fits_toI128`、`i32RowFits_toI128`、`weightedI128_eq_weighted`、`weightedI128_map_i32ToI128`、`preparePowerBig_i128Fits_preparePower`、`preparePowerBig_eq_none_iff`、`preparePowerBig_eq_some_pos`、`prepareStopPhaseRust_eq_none_iff`、`preparePassPhaseRust_eq_none_iff`、`prepareStopPhaseRust_prepareStopPhase`、`preparePassPhaseRust_preparePassPhase`、`prepareStopPhaseRust_stopOKG`、`preparePassPhaseRust_passOKG`：建模 `i32` 行到 `i128`、权重起点与加权行、`prepare_stop_phase` / `prepare_pass_phase` 的 BigInt 流水线及失败分支；证明 `I128Fits` 蕴含 `BigInt::from_i128` 的值范围前提，加权行与 `Fir.weighted` 一致，相位准备结果桥接到 `Fir.prepareStopPhase` / `Fir.preparePassPhase`，并直接推出 `stopOKG` / `passOKG` | 模型以 `List Int` 精确表示 `Vec<i32>` / `Vec<i128>`，`I128Fits` 是各滞后与能量不发生机器 `i128` 溢出的前提（输入横跨 `prepareStopPhaseRust` / `preparePassPhaseRust` 的滞后与能量）；未建模 `i64` 权重运算溢出（`up ≤ 2^32-1`、`half` 与 `phase` 的常规表范围不溢出）及 `Vec` 原地存储。 |
| [`i32` 行与长度界推出 `i128` 无溢出前提](../../research/resample-error-bound/Fir/RatioI128Bounds.lean) | `i128Fits_of_natAbs_lt`、`i32Fits_natAbs_le`、`lagSum_natAbs_le`、`energy0Rust_natAbs_le`、`autocorrLagsRust_natAbs_le`、`autocorr_i128Fits_of_bound`、`energy_i128Fits_of_bound`、`autocorr_i128Fits_of_i32_row`、`energy_i128Fits_of_i32_row`、`weighted_i128Fits_of_i32_row`、`prepareStopPhaseRust_prepareStopPhase_of_i32_row`、`preparePassPhaseRust_preparePassPhase_of_i32_row`、`prepareStopPhaseRust_stopOKG_of_i32_row`、`preparePassPhaseRust_passOKG_of_i32_row`：用 `lagSum` / `energy0Rust` 绝对值上界与长度界推出 `I128AutocorrFits` / `I128EnergyFits`，给出未加权 `i32` 行（长度 ≤257）与加权行（`half ≤128`、`u/phase ≤2^20`）的无溢出前提，并把相位准备与 `stopOKG` / `passOKG` 桥接去掉 `I128Fits` 假设 | 该充分条件仅覆盖给定数值范围（未加权行长度 ≤257；加权行权重界按 `u, phase ≤2^20` 与 `half ≤128`）；超出范围仍可回溯使用通用 `I128Fits` 假设形式；`i64` 权重运算溢出与 `Vec` 原地存储仍未单独建模。 |
| [相位循环失败分支与 DC 和检查循环](../../research/resample-error-bound/Fir/RatioDcLoop.lean) | `i64Fits_of_natAbs_lt`、`i64AddRust_eq_some_of_fits`、`sumIntRust_eq_list_sum`、`i64SumGo_eq_some_of_bound`、`i64SumRust_eq_some_of_bound`、`i64SumRust_eq_some_sum_of_i32_row`、`phaseLoop_eq_none_iff`、`phaseLoopFromZero_eq_none_iff`、`preparePassPhasesRust_eq_none_iff`、`prepareStopPhasesRust_eq_none_iff`、`preparePassPhasesRust_exists_some_iff`、`prepareStopPhasesRust_exists_some_iff`、`dcLoopRust_eq_none_iff`、`dcLoopRust_eq_some_unit_iff`、`dcRowsCheckRust_eq_true_iff`、`dcLoopRust_eq_none_iff_rows`、`dcLoopRust_eq_some_unit_iff_rows`、`certifyRowsStageRust_some_iff`、`certifyRowsStageRust_eq_none_iff`：建模 `i64` 累加器与 DC 和检查循环，证明长度 ≤257 的 `i32` 行不会溢出且结果等于行和，精确刻画相位准备循环失败 `none ↔ d ≤ 0`（`up > 0`）及成功存在条件，并给出 DC 循环、串联控制流与每相行和条件的等价刻画 | 对应 Rust `certify_with_mode` 的 DC 和检查与通带相位准备成功/失败路径；`Vec` 原地存储、`i64` 迭代器协议与后续 `estimate_band` / `maximize_feasible` 的失败分支未在本模块单独建模。 |
| [`certify_with_mode` 逐相准备循环](../../research/resample-error-bound/Fir/RatioPhaseLoop.lean) | `rowsOfFlat_row_i32Fits`、`rowsOfFlat_row_autocorr_i128Fits`、`rowsOfFlat_row_energy_i128Fits`、`rowsOfFlat_row_weighted_i128Fits`、`phaseLoop_spec`、`phaseLoopFromZero_spec`、`phaseLoop_exists_some_of_forall`、`preparePassPhaseRust_exists_some_of_pos`、`prepareStopPhaseRust_exists_some_of_pos`、`preparePassPhasesRust_sound`、`prepareStopPhasesRust_sound`、`preparePassPhasesRust_passRippleRowsOK`、`preparePassPhasesRust_passSlopeRowsOK`、`prepareStopPhasesRust_stopQRowsOK`：定义 `I32FlatFits`、`phaseLoop` / `phaseLoopFromZero`、`preparePassPhaseAt` / `prepareStopPhaseAt`、`preparePassPhasesRust` / `prepareStopPhasesRust`，建模扁平系数表切行与 `for phase in 0..up` 的通带/阻带准备早退循环；证明循环输出的逐相索引与 `Fir.preparePassPhase` / `Fir.prepareStopPhase` 桥接，并由逐相 `ok` 与行长度/DC 和推出已有 `passRippleRowsOK` / `passSlopeRowsOK` / `stopQRowsOK` | 对应 Rust `certify_with_mode` 相位准备循环的成功路径；循环失败分支尚未显式刻画 `none ↔ d ≤ 0`（仅证明 `d > 0` 时相位准备存在成功值）；`Vec` 原地存储与 `i64` 权重溢出仍未单独建模。 |
| [证书谓词具体实例化](../../research/resample-error-bound/Fir/Prune.lean) | `gateH_pos`、`gateH_sq`、`mass_nonneg`、`powerOK_den_mono`、`powerOK_ripple_iff`、`passOKG_eq_tests`、`stopOKG_eq_test`、`passOKG_mono`、`stopOKG_mono`、`passHeadOK_iff`、`passOKG_head`、`stopOKG_imp_powerOK`、`passOKG_imp_powerOK`：`Fir.Certificate` 整数谓词对纹波/斜率/阻带阈值的向下封闭、布尔展开与分量抽取 | 对应主工程 `Yue.CertPrune` 的抽象单调性论证；Rust `phases_can_meet_spec` 的整数循环剪枝已由 `Fir.RatioPrune` 建模；逐位源码抽取与浮点转网格仍未形式化。 |
| [147 相](../../research/resample-error-bound/Fir/Downsample.lean) / [160 相](../../research/resample-error-bound/Fir/Upsample.lean) | `down_all_phases`、`up_all_phases`、`down_scheduled`、`up_scheduled`、`down_folded_stop`：两张默认表的通带纹波 ≤1/3900、1/1100，降采样保护阻带幅度 ≤1/100 | 限定为 48→44.1 kHz 的 0–18、23.625–24 kHz，以及 44.1→48 kHz 的 0–18.375 kHz。与 Rust 的表一致性为数值复核。 |
| [调度与镜像](../../research/resample-error-bound/Fir/Images.lean) | `certify_rate`、`rate_output`、`carrier_bound`、`noncarrier_bound`：每输出、载波及实际非零镜像的界，传播到舍入削波输出 | 频谱为稳态单音的一周期归一化 DFT，非宽带总功率。 |
| [有限 binary64](../../research/resample-error-bound/Fir/Binary64.lean) / [最近偶数](../../research/resample-error-bound/Fir/Even.lean) | `nearest64_arithmetic`、`tie_parity`、`preferred_unique`、`even_arithmetic`、`even_raw`、`even_output`：在所定义的最近偶数实值模型中推出三条运算条件和 M4 具体界 | 未证明机器位级精化、异常与溢出语义；正负零合并。 |
| [中心无夹取](../../research/resample-error-bound/Fir/NoClamp.lean) | `side_split`、`lobe_pair_bound`、`sinc_tail_bound`、`real_center_bound`、`center_margin`：实数调整中心 ≤5/3（绝对值），定点调整中心绝对值 ≤7·2²⁸。`generated_sum`、`generated_dc`、`no_center_loss`：精确归一化且稳态常值恒等 | `LegalRow`、`Arithmetic`；最近偶数模型已推出后者。非首尾稳态才能将整窗视为常值。 |
| [定宽构表与乘加](../../research/resample-error-bound/Fir/Machine.lean) | `machine_even_q`、`machine_table`、`machine_acc_prefix`、`machine_bias`、`machine_output`：缩放、两种中点规则、Int32/Int64 表处理、128 位补码乘加、移位与削波与整数式相等 | K≤128，按模型次序运算；未抽取机器指令。 |
| [调度与环形历史](../../research/resample-error-bound/Fir/Stream.lean) | `ring_window`、`clock_guard`、`drain_exact`、`frames_flush`、`blocks_result`、`next128_exact`、`read64_eq`、`attempts_exact`：任意分块的发出时刻、环形覆盖写、定宽索引与双端补零点积一致 | `StreamOK` 限制含 flush 的计数与总输出在 u64 内；实际分配和调用者缓冲充分性另需保证。 |
| [生成器全流误差](../../research/resample-error-bound/Fir/Pipeline.lean) | `stream_result`、`stream_dc`、`stream_energy`：每项相对同样削波的精确实数中心补偿参考 ≤1/4800，任意输出集合平方误差和 ≤ 项数/4800² | 合法输入；对未补偿实数行另加 DC 偏差。不是理想砖墙的统一 1/4800 界。 |
| [有限谱](../../research/resample-error-bound/Fir/Wideband.lean) / [生成表](../../research/resample-error-bound/Fir/Design.lean) | `wide_down_alias`、`wide_gram`、`wide_grouped_energy`、`wide_orthogonal`、`wide_stream`、`design_rate`、`design_energy`：任意窗线性能量、同旋转分组、频率单元与实际削波输出界 | 有限频点；更紧界需 `WideAligned`，逐音平方和还需组间不同。首尾单列缺样误差。 |

复核：在研究目录执行 `lake build`、`python audit.py`、`python verify.py`、`python bank_source.py --check`。建立独立的 689 条公开定理清单，审计仅允许 Lean 标准的 `propext`、`Quot.sound`、`Classical.choice`。各阶段单独复核命令与假设详见 [README](../../research/resample-error-bound/README.md)。

### `Yue/CertPrune.lean`（15 条）

模型：`RatioLe a b c d := a*d ≤ c*b` 表示 `a/b ≤ c/d`；`RippleOK r Ln Ld` 表示 `1/(2r-1) ≤ Ln/Ld`，`StopOK q Ln Ld` 表示 `1/q ≤ Ln/Ld`；`LeastOK P x` 记录最小阈值（对应 `required_ripple_den`/`required_slope`/`required_stop_den` 的二分搜索输出）；`DownClosed3 P` 表示证书谓词在参数变小时保持成立（抽象对应 `powerOK`/`passOKG`/`stopOKG` 对分母的向下封闭性）。

| 定理 | 内容 |
| --- | --- |
| `RatioLe_refl` / `ripple_bound_mono` / `stop_bound_mono` | 有理交叉相乘反射；`1/(2R-1) ≤ 1/(2r-1)`（`r≤R`）；`1/Q ≤ 1/q`（`q≤Q`） |
| `RippleOK_mono_up` / `StopOK_mono_up` | 阈值界对分母向上封闭：分母越大界越小 |
| `LeastOK.le_of_ok` / `required_ripple_le_certificate` / `required_stop_le_certificate` | 最小阈值不大于任何满足请求界的证书参数 |
| `prune_false_blocks` | 最小阈值上的剪枝谓词为假时，不存在任何参数不小于阈值的证书 |
| `certificate_passes_prune` / `phase_prune_of_ripple_stop_thresholds` | 证书参数满足请求界时在最小阈值上必通过剪枝（合并纹波/阻带阈值） |
| `SymmetricRow` / `least_ripple_max` | `SymmetricRow` 建模 `up=1` 且系数关于中心对称；两个纹波/复误差请求界的最小阈值合并后恰为二者最大值（`LeastOK` 的 `Nat.max`） |
| `no_slope_prune_false_blocks` | 无斜率必要条件的相位谓词 `Q r q` 在合并阈值上为假时，排除所有更大 `r`/`q` 的相位证书参数 |
| `symmetric_phase_prune_sound` / `symmetric_row_phase_prune_sound` | 对称行端到端正确性：合并阈值与阻带阈值上的无斜率相位谓词为假，则不存在同时满足纹波、复误差与阻带请求的证书参数 |

该模块把 `crates/yue-resample/src/cert.rs::phases_can_meet_spec` 的阈值剪枝抽象成整数阈值与向下封闭证书谓词模型；对称行定理对应 Rust 在 `up == 1 && symmetric_row` 分支把复误差请求并入纹波阈值 `r_req = r_req.max(required_ripple_den(limit))` 且不设置斜率必要条件的逻辑；`required_ripple_den`/`required_stop_den` 的二分循环本身由 `Yue/CertSearch.lean` 建模。研究工程 `Fir.Prune` 已对 `Fir.Certificate` 中的 `powerOK`/`passOKG`/`stopOKG` 逐条给出具体单调性、向下封闭与布尔分解引理；`quantize_*` 舍入、阈值搜索与相位谓词/全相循环分别由 `Yue.CertQuantize`/`Yue.CertSearch`/`Yue.CertSlope`/`Yue.CertPhase` 建模，但 Rust `phases_can_meet_spec` 到 Lean 的完整逐位整数实现精化（`BigInt` 逐肢运算、`prepare_*` 数值、`pass_cover`/`stop_cover` 公式、行和与前置控制流及 `f64` 容差转换）仍未形式化。

### `Yue/CertPhase.lean`（10 条）

模型：`ONE = 1073741824`、`h2Int = ONE^2`、`derivTol up = (up*ONE)^2`；`PreparedPower` 记录 `ds/first/tailMass/energy` 四个 `Int` 字段，`powerOK p goal tolerance den` 写出 `0 < ds ∧ 0 < den ∧ den*(|ds*(energy-goal)+first| + tailMass) ≤ tolerance*ds`，`powerOKB` 是其布尔判定并证明与命题等价。`PassPhase` 含 `ripple`/`slope` 两个 `PreparedPower`；`ripplePhaseOK` 用 `den = r`，`slopePhaseOK` 用 `den = s^2`，`stopPhaseOK` 用 `den = q^2`，分别对应 `phases_can_meet_spec` 的纹波、导数与阻带 `ok` 调用。`phaseCheckAt` 是行和、纹波、可选导数与可选阻带的合取，`phaseCheckB` 是布尔版；`phasesLoopAt` 是 `∀ p < up` 的逐相谓词，`phasesLoopB` 用 `(List.range up).all` 复刻循环。

| 定理 | 内容 |
| --- | --- |
| `intAbs_nonneg` / `powerOKB_eq_true` | 整数绝对值非负；`powerOKB` 为真当且仅当 `powerOK` |
| `powerOK_mono_den` | `tailMass ≥ 0` 且 `0 < den1 ≤ den2` 时 `powerOK … den2 → powerOK … den1`：分母向下封闭 |
| `ripplePhaseOK_mono` / `slopePhaseOK_mono` / `stopPhaseOK_mono` | 三个单相检查分别对 `r`、`s`、`q` 的向下封闭性（`s`/`q` 的分母为平方） |
| `phaseCheckB_eq_true` | 单相布尔检查展开为行和、纹波、`needSlope = true → slopeOK`、`needStop = true → stopOK` 的合取 |
| `phasesLoopB_eq_true` | `List.range up` 全相布尔循环为真当且仅当每个 `p < up` 满足展开后的单相条件 |
| `phasesLoopAt_downclosed` | 每相 `PassPhase`/`PreparedPower` 的 `tailMass` 非负时，全相谓词对 `(r,s,q)` 满足 `DownClosed3` |
| `phasesLoopAt_prune_sound` | 把 `phasesLoopAt` 接到 `CertPrune.phase_prune_of_ripple_stop_thresholds`：若请求最小阈值上全相谓词为假，则不存在满足请求界且 `sReq ≤ sCert` 的实际证书参数能通过同一全相谓词 |

该模块建模 `PreparedPower::ok` 的整数代数判定与 `for phase in 0..up` 循环，并把阈值搜索（`CertSearch`/`CertSlope`）、量化（`CertQuantize`）与相位剪枝（`CertPrune`）串成可组合的端到端论证；不建模 Rust `BigInt` 的 32 位肢逐肢运算、`prepare_pass_phase`/`prepare_stop_phase` 中自相关与 `backward`/`sweep` 如何产生四个数值字段、`pass_cover`/`stop_cover` 的 `best_ratio_above` 有理数公式、行和求和与 `sum == ONE` 的实际循环，以及 `quantize_*`/`required_slope` 之前的前置控制流（这些部分的各自模型见对应模块）。

### `Yue/CertSearch.lean`（10 条）

模型：`searchMinAux ok fuel lo hi` 用结构燃料递归复刻 `required_ripple_den`/`required_stop_den` 的二分循环——若 `lo < hi`，取 `mid = lo + (hi - lo) / 2`，`ok mid` 为真则 `hi := mid`，否则 `lo := mid + 1`；燃料耗尽返回 `lo`。`searchMin ok lo hi = searchMinAux ok (hi - lo) lo hi` 以区间长度作初始燃料。`rippleOKB r Ln Ld`/`stopOKB q Ln Ld` 是 `decide (1*Ld ≤ Ln*(2*r-1))`/`decide (1*Ld ≤ Ln*q)` 的布尔判定版本。

| 定理 | 内容 |
| --- | --- |
| `searchMinAux_spec` | 若 `ok` 向上单调、`lo ≤ hi`、`hi - lo ≤ fuel`、`ok hi = true` 且 `lo` 以下全为假，则返回值满足 `ok` 且其下所有自然数均不满足 |
| `searchMin_leastOK` | 无燃料版本返回 `LeastOK (fun n => ok n = true)` |
| `rippleOKB_eq_true` / `stopOKB_eq_true` | 布尔判定与 `RippleOK`/`StopOK` 命题等价 |
| `rippleOKB_zero_false` / `rippleOKB_mono` | 正分母下 `0` 不满足纹波界；纹波布尔谓词向上单调 |
| `stopOKB_zero_false` / `stopOKB_mono` | 正分母下 `0` 不满足阻带界；阻带布尔谓词向上单调 |
| `searchMin_ripple_leastOK` / `searchMin_stop_leastOK` | 在 `hi ≥ 1`、`hi` 处满足对应界且分母为正时，二分搜索结果是 `RippleOK`/`StopOK` 的 `LeastOK` 阈值 |

该模块补上阈值搜索算法这一环；`required_slope` 的误差界分子与 `minimum_slope` 下界由 `Yue/CertSlope.lean` 建模。本模块不建模 Rust `f64` 容差到精确有理数的转换、`required_ripple_den`/`required_stop_den` 的 `MAX_GAIN_DEN` 具体取值与 `None`（`hi` 失败）分支。

### `Yue/CertSlope.lean`（17 条）

模型：常量 `TWO_PI_NUM = 710`、`TWO_PI_DEN = 113`、`BAND_SCALE = 4096`、`ERROR_SCALE = 1_000_000_000`、`MAX_GAIN_DEN = 1_000_000_000`；`ceilDiv a b = (a + b - 1) / b`。`errorBoundNum n s` 仅当 `s ≠ 0` 时计算 `ceilDiv (710*n*1e9) (113*4096*s)`，结果 `0 < e < 1e9` 返回 `some e`，否则 `none`。`fromErrNum n = ceilDiv (710*n*1e9) (113*4096*(1e9-1))`，`fromPiNum n = (710*n)/(113*4096) + 1`，`minimumSlope n = max (max (fromErrNum n) (fromPiNum n)) 1`。`SlopeOK n Ln Ld s` 表示存在 `e` 使 `errorBoundNum n s = some e` 且 `e*Ld ≤ Ln*ERROR_SCALE`；`slopeOKB` 是其布尔版本；`requiredSlopeModel` 若 `slopeOKB … hi` 为假返回 `none`，否则返回从 `minimumSlope n` 到 `hi` 的 `searchMin`。

| 定理 | 内容 |
| --- | --- |
| `ceilDiv_le_iff` / `ceilDiv_pos` / `ceilDiv_mono_den` / `ceilDiv_mono_num` | 向上取整除法的刻画 `ceilDiv a b ≤ c ↔ a ≤ c*b`（`b > 0`）、正性，以及对分母反单调、对分子单调 |
| `slopeOKB_eq_true` | `slopeOKB n Ln Ld s = true ↔ SlopeOK n Ln Ld s` |
| `errorBoundNum_eq_some_iff` | 正 `slope` 时 `errorBoundNum n slope = some e` 当且仅当 `e` 等于对应 `ceilDiv` 且 `0 < e < ERROR_SCALE` |
| `errorBoundNum_some_iff_fromErr_le` | 正 `pass_n` 时 `(∃ e, errorBoundNum n slope = some e) ↔ fromErrNum n ≤ slope` |
| `fromPiNum_le_iff` | `fromPiNum n ≤ slope ↔ 710*n < (113*4096)*slope` |
| `fromPiNum_le_fromErrNum` / `minimumSlope_eq_fromErrNum` | 正 `pass_n` 时 `from_pi ≤ from_err`，且 `minimumSlope n = fromErrNum n` |
| `errorBoundNum_some_iff_minimumSlope_le` | 正 `pass_n` 时 `errorBoundNum n s` 有返回值等价于 `minimumSlope n ≤ s` |
| `errorBoundNum_antitone` | `s1 ≤ s2` 且两端都有返回值时，后者的 `e2 ≤ e1` |
| `errorBoundNum_none_of_lt_minimumSlope` / `slopeOKB_below_minimumSlope_false` | 正 `pass_n` 且 `slope < minimumSlope n` 时 `errorBoundNum` 为 `none`、`slopeOKB` 为 `false` |
| `slopeOKB_mono` | 正 `pass_n` 下 `slopeOKB` 向上单调 |
| `requiredSlopeModel_leastOK` | 正 `pass_n`、`slopeOKB … hi = true` 时，`requiredSlopeModel` 返回某 `s`，且 `s` 是 `SlopeOK` 的最小满足者 |
| `requiredSlopeRustModel_leastOK` | 取 `hi = MAX_GAIN_DEN = 1e9` 的具体模型版本 |

该模块建模精确整数运算链与 `Rational` 交叉相乘抽象，不建模 `f64` 容差到精确有理数的转换、`u64`/`u128` 溢出、`pass_n = 0`（实际调用前 `quantize_pass_ceil` 保证正数）或 Rust 源码抽取的逐位精化；`quantize_pass_ceil`/`quantize_stop_*` 舍入与 `BigInt` 相位谓词也不在模型内。

### `Yue/Time.lean`（26 条）

模型：`sampleAtBar N B P b = (b * (B * P) + N - 1) / N`，`barOfSample N B P s = (s * N) / (B * P)`，其中 `N = bpm.num`、`B = beats_per_bar`、`P = 60 * bpm.den * sample_rate`；任意拍/分拍模型为 `sampleAtTick N B T P bar beat tick = (((bar*B+beat)*T+tick)*P + N*T - 1) / (N*T)`（`Nat` 精确整数上取整），并定义 `u64Max = 2^64-1` 与 `sampleAtTickCapped = min (sampleAtTick ...) u64Max`。

| 定理 | 内容 |
| --- | --- |
| `sampleAtBar_mono` | 固定的 `N B P` 下，`b1 ≤ b2 → sampleAtBar … b1 ≤ sampleAtBar … b2` |
| `barOfSample_sampleAtBar` | `0 < N`、`0 < B`、`0 < P`、`N ≤ B*P` 时，`barOfSample … (sampleAtBar … b) = b` |
| `sampleAtBar_strict` | 同上前提下 `b1 < b2 → sampleAtBar … b1 < sampleAtBar … b2` |
| `sampleAtBar_zero` | `0 < N → sampleAtBar N B P 0 = 0` |
| `barOfSample_mono` | `s1 ≤ s2 → barOfSample … s1 ≤ barOfSample … s2` |
| `sampleAtBar_barOfSample_le` | `0 < N`、`0 < B`、`0 < P` 时，`sampleAtBar N B P (barOfSample N B P s) ≤ s`（量化下界：归到小节后的边界不大于原样本号） |
| `lt_sampleAtBar_barOfSample_succ` | 同上前提下，`s < sampleAtBar N B P (barOfSample N B P s + 1)`（量化上界：下一小节边界严格大于原样本号） |

| `sampleAtTick_zero` | `0 < N`、`0 < T` 时 `sampleAtTick N B T P 0 0 0 = 0` |
| `sampleAtTick_eq_sampleAtBar` | `beat = 0`、`tick = 0` 时退化为 `sampleAtBar N B P bar` |
| `sampleAtTick_mono_bar` | 固定其他参数时对 `bar` 单调不减 |
| `sampleAtTick_mono_beat` | 固定其他参数时对 `beat` 单调不减 |
| `sampleAtTick_mono_tick` | 固定其他参数时对 `tick` 单调不减 |
| `sampleAtTick_mono` | 三元组逐分量不减时 `sampleAtTick` 单调不减 |
| `sampleAtTick_lower` | `sampleAtTick` 是对应样本边界向上取整的下界（`N*T * sampleAtTick ≥ 分子` 的 ceil 下界形式） |
| `sampleAtTick_upper` | 同前提下的 ceil 上界（`样本边界 < N*T*(sampleAtTick+1)` 语义） |
| `sampleAtTickCapped_eq_of_le` | 精确结果不超过 `u64Max` 时截顶结果等于精确值 |
| `sampleAtTickCapped_eq_max` | 精确结果超过 `u64Max` 时截顶结果等于 `u64Max` |
| `sampleAtTick_overflow_witness` | 极端 `bpm.num = 10^18`、`den = 1`、`T = max` 等参数下展开分子超出 `i128` 最大值，但精确结果 `98_956_046_476_800` 仍在 `u64` 内且截顶结果等于精确值（旧 `i128` 实现会错误饱和） |
| `sampleAtTick_le_nextBar` / `bar_le_barOfSample_sampleAtTick` | 任意 `(bar, beat, tick)` 的样本点落在 `bar` 与 `bar+1` 小节边界之间 |
| `barOfSample_sampleAtTick_le_succ` / `barOfSample_sampleAtTick_range` | 任意 `beat`/`tick` 下 `barOfSample (sampleAtTick ...)` 只能是 `bar` 或 `bar+1` |
| `barOfSample_sampleAtTick_eq_bar_of_lt_next` | 样本点严格小于下一小节边界时反推小节恰为 `bar` |
| `barOfSample_sampleAtTick_eq_succ_of_eq_next` | 样本点恰等于下一小节边界时反推小节为 `bar+1` |
| `barOfSample_sampleAtTick_eq_succ_iff` | 反推结果为 `bar+1` 当且仅当样本点等于下一小节边界 |
| `sampleAtTick_boundary_witness` | 边界见证：末分拍上取整恰落到下一小节边界 |

### `Yue/Rle.lean`（33 条）

模型：`runs : List α → List (Nat × α)` 贪心切出游程，`expand` 把每个 `(n, x)` 展开成 `n` 个 `x`。`splitRun limit x n` 把长度 `n` 的同值游程按正上限 `limit` 拆成 `≤ limit` 的非空段，`splitRuns` 对游程列表逐条拆分。字节层用 `u16Bytes n = leBytesAux 2 n` 与 `recordBytes run value = u16Bytes run ++ u16Bytes value`；`recordsBytes` 串接 4 字节记录；`decodeRecords` 以 4 字节为一条拒绝零游程与尾部残字节；`yrl1Bytes rs = [89,82,76,49] ++ leBytesAux 4 (totalSamples rs) ++ recordsBytes rs`；`decodeYrl1` 校验魔数、count 与展开总数一致。错误变体模型定义 `Yrl1Error = badMagic | badLength`、`decodeRecordsE`（记录层零游程/残尾拒绝）与 `decodeYrl1E`（按 Rust `decode_rle` 顺序：魔数/长度 → 残尾 → `count > 记录数 * 65535` → 记录/零游程 → `count` 与展开总数一致）。

| 定理 | 内容 |
| --- | --- |
| `spanEq_length` | `(spanEq x xs).2.length ≤ xs.length` |
| `spanEq_spec` | `spanEq x xs = (n, rest) → List.replicate n x ++ rest = xs` |
| `expand_runs_aux` | 对长度 ≤ n 的列表的加强归纳：`expand (runs xs) = xs` |
| `expand_runs` | 任意列表：`expand (runs xs) = xs` |
| `expand_append` | `expand (rs ++ rest) = expand rs ++ expand rest` |
| `replicate_add_eq` | `List.replicate a x ++ List.replicate b x = List.replicate (a+b) x` |
| `splitRun_expand` | `0 < limit` 时按上限拆分同值游程，展开仍得到 `n` 个 `x` |
| `splitRun_bounds` | 拆分出的每段都非空且长度不超过 `limit` |
| `expand_splitRuns` | `0 < limit` 时对游程列表逐条拆分再展开，与原展开一致 |
| `splitRuns_bounds` | 拆分后的每个游程都非空且不超过 `limit` |
| `expand_splitRuns_65535` | `65535` 上限拆分后的展开仍等于原样本序列 |
| `splitRuns_65535_bounds` | `65535` 上限拆分后的每段长度都在 `[1, 65535]` |
| `recordBytes_length` | 单条 4 字节记录的长度恒为 4 |
| `recordsBytes_length` | 记录字节串长度恰为 `4 * 记录数` |
| `decodeRecords_recordsBytes` | 合法记录列表（正游程、长度/值 `< 65536`）编码再解码逐项还原；零游程与尾部残字节拒绝 |
| `yrl1Bytes_length` | `YRL1` 字节流长度恰为 `8 + 4 * 记录数` |
| `decodeYrl1_yrl1Bytes` | 合法记录列表且 `totalSamples < 2^32` 时，`decodeYrl1 (yrl1Bytes rs) = some rs` |
| `decodeRecordsE_recordsBytes` | 合法记录列表编码后在带错误变体模型中返回 `ok rs` |
| `decodeRecordsE_recordsBytes_append` | 合法记录前缀不改变尾字节的解码结果/错误：错误传播，成功则拼接 `rs ++ rest` |
| `decodeRecordsE_trailing_one` | 合法记录后接 1 个残字节返回 `badLength` |
| `decodeRecordsE_trailing_two` | 合法记录后接 2 个残字节返回 `badLength` |
| `decodeRecordsE_trailing_three` | 合法记录后接 3 个残字节返回 `badLength` |
| `decodeRecordsE_zero_run` | 记录区以零游程（前两字节为 0）开头返回 `badLength` |
| `decodeRecordsE_recordsBytes_append_zero_run` | 合法记录前缀后出现零游程返回 `badLength` |
| `totalSamples_le_length_mul` | 每条合法游程长度 `< 65536` 时，展开总数 `≤ 记录条数 * 65535` |
| `decodeYrl1E_short` | 长度 `< 8` 的 `YRL1` 输入返回 `badMagic`（对齐 Rust `len < 8` 分支） |
| `decodeYrl1E_bad_magic_first` | 首字节 `≠ 89` 时返回 `badMagic` |
| `decodeYrl1E_bad_magic_second` | 首字节为 89 但第二字节 `≠ 82` 时返回 `badMagic` |
| `decodeYrl1E_recordsBytes_trailing_one` | 合法记录的 `YRL1` 字节流后接 1 个残字节，优先按 `badLength` 拒绝 |
| `decodeYrl1E_count_over_max` | 头部 `count > 记录数 * 65535` 时返回 `badLength`，不进入逐记录展开 |
| `decodeYrl1E_count_mismatch` | 记录全部合法但头部 `count ≠ totalSamples rs` 时返回 `badLength` |
| `decodeYrl1E_zero_run_in_body` | 记录区（含合法记录前缀）出现零游程时，整条 `YRL1` 流返回 `badLength` |
| `decodeYrl1E_yrl1Bytes` | 合法记录且 `totalSamples < 2^32` 时，`decodeYrl1E (yrl1Bytes rs) = ok rs` |

该模块覆盖整数/列表模型上的游程往返、`65535` 拆分保持展开、`YRL1` 字节层往返（4 字节魔数 + 4 字节小端 count + 每条 4 字节记录），以及带错误变体的拒绝模型（坏魔数、短输入、1–3 字节残尾、零游程、`count` 超上限或与展开总数不一致）；不建模 Rust `i16` 双补码位模式、`usize`/`u32` 与 `xs.len() as u32` 截断、`Vec`/切片实现、`try_reserve` 分配失败（`OutOfMemory`）或 `usize` 累加溢出、编码器与真实 `runs` 结果逐位精化或压缩率。

### `Yue/Frame.lean`（4 条）

模型：`splitFuel cap fuel xs` 按容量 `cap` 从列表头部取块；`splitFrames cap xs` 以列表长度为燃料；
`nextIndex i = (i + 1) % 4294967296` 是 32 位帧序号的下一值。

| 定理 | 内容 |
| --- | --- |
| `splitFuel_flatten` | `0 < cap` 且 `xs.length ≤ fuel` 时，`(splitFuel cap fuel xs).flatten = xs` |
| `splitFrames_flatten` | 固定帧长分包再拼接等于原列表：`(splitFrames cap xs).flatten = xs` |
| `nextIndex_step` | `i < 4294967295 → nextIndex i = i + 1`（不提前回绕） |
| `nextIndex_wraps` | `nextIndex 4294967295 = 0`（最大序号之后回绕到 0） |

该模块只覆盖列表级分帧/合帧与序号回绕；不建模 `YFR1` 头部、字节序、CRC32、错误预检或 trait 实现。

### `Yue/FrameWire.lean`（26 条）

模型：`yfr1Magic`、`yfr1HeaderBytes = 26`、`yfr1PrefixBytes = 22`、头部字段宽度表 `yfr1Widths`（宽度和 26）；`YfrConfig { sampleRate, channels, samplesPerChannel }` 与 `yfrExpectedPayload = channels * samplesPerChannel * 2`；`yfrField` 复用 `Yue.Wire.fromLE/takeN/dropN`；`yfrConfigOk` 对声道/采样率/每声道样本数做相等检查；`parseYfr1` 按 Rust `parse_packet` 顺序短路校验（头长 26 → 魔数 `YFR1` → 版本=1 → 格式=1 → 保留=0 → 配置匹配 → 载荷长度匹配 → 总长截断/尾随 → 抽象 `crc` 前缀/载荷比较 → 成功），`decodeYfr1` 在解析成功后检查帧序号并返回 `outOfOrder`；`FrameWireError` 十个变体与拒绝分支对应。

| 定理 | 内容 |
| --- | --- |
| `yfr1Widths_sum` | 头部字段宽度之和为 26 |
| `parseYfr1_truncated_header_priority` | 长度不足 26 时返回 `truncated(26, len)`，优先于其余校验 |
| `parseYfr1_bad_magic_priority` | 头长足够而魔数不为 `YFR1` 时返回 `badMagic` |
| `parseYfr1_bad_version_priority` | 魔数合法而版本不为 1 时返回 `badVersion`，优先于格式/保留/配置/长度/CRC |
| `parseYfr1_bad_format_priority` | 版本合法而格式不为 1 时返回 `badFormat`，优先于保留/配置/长度/CRC |
| `parseYfr1_bad_reserved_priority` | 格式合法而保留字节非零时返回 `badReserved`，优先于配置/长度/CRC |
| `parseYfr1_config_priority` | 配置不匹配返回 `configMismatch`，优先于载荷长度/总长度/CRC |
| `parseYfr1_payload_size_priority` | 载荷长度与配置不符时返回 `payloadSize`，优先于总长度/CRC |
| `parseYfr1_truncated_body_priority` | 载荷长度正确而总长度不足时返回 `truncated(26 + 期望载荷, len)`，优先于 CRC |
| `parseYfr1_trailing_priority` | 载荷长度正确而总长度多出字节时返回 `trailingBytes`，优先于 CRC |
| `parseYfr1_bad_crc_priority` | 头部与长度全部合法而 CRC 不等时返回 `badCrc` |
| `parseYfr1_ok_of_all` | 全部校验通过时成功，序号与载荷长度等于头部字段 |
| `parseYfr1_ok_length_ge` | 解析成功蕴含输入长度不小于 26 |
| `parseYfr1_ok_magic` | 解析成功蕴含前 4 字节等于 `YFR1` |
| `parseYfr1_ok_version` | 解析成功蕴含版本字段为 1 |
| `parseYfr1_ok_format` | 解析成功蕴含格式字段为 1 |
| `parseYfr1_ok_reserved` | 解析成功蕴含保留字节为 0 |
| `parseYfr1_ok_config` | 解析成功蕴含配置匹配谓词为真 |
| `parseYfr1_ok_payload` | 解析成功蕴含头部载荷长度等于配置计算值 |
| `parseYfr1_ok_total_length` | 解析成功蕴含总长度恰为 `26 + 配置载荷长度` |
| `parseYfr1_ok_crc` | 解析成功蕴含抽象 CRC（前缀 22 字节 + 载荷）等于头部 CRC 字段 |
| `decodeYfr1_parse_error_priority` | 解析失败时 `decodeYfr1` 原样返回解析错误，不进入序号检查 |
| `decodeYfr1_outOfOrder_priority` | 解析通过而序号不匹配时返回 `outOfOrder(expected, got)` |
| `decodeYfr1_ok_of_parse` | 解析通过且序号匹配时返回解析结果 |
| `decodeYfr1_ok_frame_index` | `decodeYfr1` 成功蕴含帧序号等于期待序号 |
| `decodeYfr1_ok_parse` | `decodeYfr1` 成功蕴含底层 `parseYfr1` 成功 |

该模块覆盖 YFR1 头部布局常量、字段抽取、配置/长度/截断/尾随/抽象 CRC/序号短路优先级与成功前置条件的整数模型；CRC32 以任意函数 `crc` 表示，不建模多项式数值、检错性质、Rust `to_le_bytes`/切片/`Vec` 追加、`FrameConfig::validate` 边界、预检无副作用或 `FrameEncoder`/`FrameDecoder` trait 实现。

### `Yue/LossyDecode.lean`（41 条）

模型：`imaPayloadBytes s = (s + 1) / 2`（向上取整的 IMA ADPCM 载荷字节数）；`LossyDecodeError` 枚举三类错误（`wire WireError`、`outOfOrder expected got`、`wrongPayloadSize expected got`），`LossyDecoded` 记录 `frameIndex`/`payloadLen`/`totalLen`；`decodeYla1` 复用 `Yue.Wire.parseAndValidate`（输入长度即 `bytes.length`），容器错误原样包装为 `wire`，容器通过后先检查 `hdr.frameIndex ≠ expectedIndex` 返回 `outOfOrder`，再检查 `hdr.payloadLen ≠ expectedPayloadBytes` 返回 `wrongPayloadSize`，否则成功；`decodeYla1Ima` 把预期载荷固定为 `imaPayloadBytes (cfg.channels * cfg.samplesPerChannel)`。该顺序对应 Rust `LossyDecoder::decode_into`（容器校验 → `OutOfOrder` → 后端 `/ IMA 载荷长度检查` → 成功）。

| 定理 | 内容 |
| --- | --- |
| `imaPayloadBytes_zero_iff` | `imaPayloadBytes s = 0` 当且仅当 `s = 0` |
| `imaPayloadBytes_pos` | `0 < s` 时 IMA 载荷至少 1 字节 |
| `imaPayloadBytes_even` | `imaPayloadBytes (2*k) = k` |
| `imaPayloadBytes_odd` | `imaPayloadBytes (2*k+1) = k+1` |
| `imaPayloadBytes_bounds` | `s ≤ 2 * imaPayloadBytes s` 且 `2 * imaPayloadBytes s ≤ s + 1` |
| `decodeYla1_wire_error_priority` | 容器层返回错误 `e` 时 `decodeYla1` 返回 `wire e`，不进入序号/载荷长度检查 |
| `decodeYla1_short_truncated` | 输入短于 26 字节时返回 `wire (truncated 26 len)`，优先于所有字段/序号/载荷检查 |
| `decodeYla1_bad_magic` | 头长足够而魔数不为 `YLA1` 时返回 `wire badMagic` |
| `decodeYla1_bad_version` | 魔数正确而版本不为 1 时返回 `wire (badVersion …)`，优先于格式/保留/配置/长度/CRC/序号 |
| `decodeYla1_bad_format` | 魔数与版本正确而格式不匹配时返回 `wire (badFormat …)` |
| `decodeYla1_bad_reserved` | 前四项正确而保留字节非零时返回 `wire (badReserved …)` |
| `decodeYla1_config_mismatch` | 头部五项中配置不匹配时返回 `wire configMismatch`，优先于长度/CRC/序号 |
| `decodeYla1_packet_len_error_priority` | 头部合法而 `checkPacketLen` 失败时返回对应 `wire e`，优先于 CRC/序号/载荷长度 |
| `decodeYla1_truncated_body_priority` | 包短于声明总长时返回 `wire (truncated …)`，优先于 CRC/序号 |
| `decodeYla1_trailing_priority` | 包长于声明总长时返回 `wire (trailingBytes …)`，优先于 CRC/序号 |
| `decodeYla1_bad_crc_priority` | 头部与长度合法但 CRC 不匹配时返回 `wire (badCrc …)`，优先于序号与载荷长度 |
| `decodeYla1_of_wire_ok` | 容器层通过时 `decodeYla1` 只剩序号判断、载荷长度判断与成功 |
| `decodeYla1_outOfOrder_priority` | 容器通过但序号不匹配返回 `outOfOrder`，优先于载荷长度检查 |
| `decodeYla1_outOfOrder_of_bytes` | 字节级全合法（含 CRC）但帧序号不匹配返回 `outOfOrder` |
| `decodeYla1_wrongPayloadSize_priority` | 容器与序号通过但载荷长度不等于预期返回 `wrongPayloadSize` |
| `decodeYla1_wrongPayloadSize_of_bytes` | 字节级全合法且序号匹配但载荷长度不符返回 `wrongPayloadSize` |
| `decodeYla1_ok_of_all` | 容器、序号与载荷长度全部通过时解码成功并返回解析结果 |
| `decodeYla1_ok_of_bytes` | 字节级全部条件满足且序号/载荷长度匹配时解码成功 |
| `parseAndValidate_ok_props` | 拆出 `parseAndValidate` 成功的 11 项字段/长度/CRC/总长条件 |
| `decodeYla1_ok_components` | 拆出 `decodeYla1` 成功的解析结果、输出字段与序号/载荷匹配条件 |
| `wireHeaderOfBytes_eq_of_parse_ok` | 解析成功且长度至少 26 时，解析头等于字节抽取函数 `wireHeaderOfBytes` |
| `decodeYla1_ok_parse` | 解码成功蕴含容器层 `parseAndValidate` 成功 |
| `decodeYla1_ok_frameIndex` | 解码成功蕴含帧序号等于期待序号 |
| `decodeYla1_ok_payloadLen` | 解码成功蕴含载荷长度等于后端预期载荷字节数 |
| `decodeYla1_ok_totalLen` | 解码成功的 `totalLen = 26 + payloadLen` |
| `decodeYla1_ok_input_length` | 解码成功蕴含输入长度恰为 `26 + payloadLen` |
| `decodeYla1_ok_length_ge` | 解码成功蕴含输入长度至少 26 |
| `decodeYla1_ok_magic` | 解码成功蕴含头魔数等于 `YLA1` |
| `decodeYla1_ok_version` | 解码成功蕴含头版本字段为 1 |
| `decodeYla1_ok_format` | 解码成功蕴含头格式字段等于期待格式 |
| `decodeYla1_ok_reserved` | 解码成功蕴含保留字段为 0 |
| `decodeYla1_ok_config` | 解码成功蕴含声道/采样率/每声道样本数与配置一致 |
| `decodeYla1_ok_crc` | 解码成功蕴含头 CRC 字段等于重算校验值 |
| `decodeYla1Ima_ok_payloadBytes` | IMA 解码成功蕴含 `payloadLen = ceil(channels * samplesPerChannel / 2)` |
| `decodeYla1Ima_outOfOrder_priority` | IMA 模型下序号错优先返回 `outOfOrder`，不进入载荷长度/后端解码 |
| `decodeYla1Ima_wrongPayloadSize_priority` | IMA 模型下容器与序号通过但载荷长度不等于配置计算值时返回 `wrongPayloadSize` |

该模块覆盖 IMA 载荷字节数算术、`YLA1` 解码从原始字节起的容器错误→序号→IMA 载荷长度严格短路优先级与成功前置条件的整数模型；CRC32 以 `Yue.Wire` 的抽象 `crc` 表示，不建模多项式数值、检错性质、预测器/`i16` 饱和、Rust `Vec`/切片、预检无副作用或 trait 实现。

### `Yue/Adpcm.lean`（5 条）

模型：`packNibbles` 把合法（`< 16`）半字节两两打成字节（高半字节在前，奇数末尾补 0）；`unpackNibbles` 每字节拆成高、低两半；`nextStepIndex idx nibble` 按 nibble 低 3 位决定 ±增量并钳在 `[0, 88]`。

| 定理 | 内容 |
| --- | --- |
| `unpack_pack_even` | 合法 nibble 序列长度为偶数时，打包再拆包等于原序列 |
| `unpack_pack_odd` | 合法 nibble 序列长度为奇数时，打包再拆包等于原序列末尾补一个 `0` |
| `nextStepIndex_le_max` | 当前索引 `≤ 88` 时，下一索引仍 `≤ 88` |
| `nextStepIndex_zero_low` | 索引为 0 且低 3 位 `< 4` 时钳在 0 |
| `nextStepIndex_max_high` | 索引为 88 且低 3 位 `≥ 4` 时钳在 88 |

该模块覆盖 nibble 打包往返与步长索引上下界；预测器/步长表数值、`i16` 饱和与任意 nibble 序列状态保持见下节 `Yue.AdpcmState`，仍不建模音频误差/信噪比、`YLA1` 容器、CRC32 或 trait 适配器。

### `Yue/AdpcmState.lean`（21 条）

模型：`imaStepTable` 为标准 89 项 IMA 步长表，`imaDelta step nibble` 为步长增量，`clampI16` 为 `i16` 饱和，`ImaValid pred idx` 表示预测器在 `[-32768, 32767]` 且索引在 `[0, 88]`；`decodeStep`/`encodeStep` 与 `runDecode`/`runEncode` 建模逐 nibble 状态转移。

| 定理 | 内容 |
| --- | --- |
| `imaStepTable_length` / `imaStepTable_all_le` / `imaStepTable_all_pos` | 步长表恰 89 项，每项在 `[7, 32767]` |
| `imaStepAt_le_max` / `imaStepAt_pos` / `imaStepAt_zero` / `imaStepAt_max` | 任意索引取步长有界且为正，首项 7、末项 32767 |
| `imaDelta_le` | 任意 nibble 的增量 `≤ 4 * step` |
| `clampI16_bounds` / `clampI16_eq_of_bounds` | `i16` 饱和结果恒在 `[-32768, 32767]`，区间内保持不变 |
| `rawPredictor_fits_i32` / `updatePredictor_bounds` | 合法状态下预测器更新前中间值落在 `i32`，更新后满足 `ImaValid` |
| `encodeCode_le7` / `encodeNibble_le15` | 编码码位 `≤ 7`，带符号 nibble `≤ 15` |
| `imaValid_zero` / `decodeStep_preserves` / `encodeStep_preserves` | 零态合法，单步编解码均保持预测器/索引不变量 |
| `runEncode_preserves` / `runDecode_preserves` / `runEncode_from_zero_valid` / `runDecode_from_zero_valid` | 任意 nibble 序列编解码运行保持不变量，零态出发恒合法 |

该模块是整数数值安全模型，不建模 Rust `i16`/`i32` 位模式逐位实现对拍、浮点误差或感知 SNR。

### `Yue/Phys.lean`（5 条）

模型：`collectEvents` 按行收集 PHYS 事件，行长度超过 `physMaxLineBytes = 65_536` 拒绝，最多消耗 `fuel` 行（对应 `MAX_EVENTS = 1_000_000`）。不建模 JSON 语法或浮点校验。

| 定理 | 内容 |
| --- | --- |
| `collectEvents_some_length_le` | 收集成功时输出条数不超过燃料上限 |
| `collectEvents_some_length_eq` | 收集成功时输出条数等于输入行数 |
| `collectEvents_some_line_len` | 收集成功时每行长度不超过 65_536 |
| `collectEvents_none_of_fuel_lt` | 输入行数超过燃料上限时收集必定返回 `none` |
| `parseEvents_none_of_excess` | 行数超过 `physMaxEvents = 1_000_000` 时拒绝（`TooManyEvents`） |

### `Yue/Http.lean`（9 条）

模型：`unsafeHeaderChar c` 对应 Rust `is_unsafe_log_char`（C0 控制字符、DEL/C1 控制字符、零宽/双向格式字符、行/段分隔符与 BOM）；`allSafeChars` 递归检查整段字符；`status3` 要求状态码恰为三位 ASCII 数字 `48..57`。不建模 UTF-8 解码与 `read_head` 的字节读取/长度上限。

| 定理 | 内容 |
| --- | --- |
| `allSafeChars_append` | 两段拼接全安全当且仅当两段分别全安全 |
| `header_rejects_unsafe_char` | 段中出现任一不安全字符时整段判定为 `false` |
| `printable_ascii_safe` | `0x20 ≤ c < 0x7f` 的可打印 ASCII 不被拒绝 |
| `esc_is_unsafe` | ESC（`0x1b`）被拒绝 |
| `bidi_override_is_unsafe` | 双向覆盖 `U+202E` 被拒绝 |
| `status3_200` | `"200"` 通过严格三位状态码判定 |
| `status3_rejects_plus200` | `"+200"` 被拒绝 |
| `status3_rejects_two_digits` | 两位状态码被拒绝 |
| `status3_rejects_non_digit` | 含非数字字符的三位状态码被拒绝 |

该模块只覆盖逐字符安全谓词与三位十进制状态码的字符判定；不建模 UTF-8 解码、完整状态行拆分、头部行数/字节上限或网络 IO。

### `Yue/Wire.lean`（96 条）

模型：`leBytesAux n x` 每次取 `x % 256` 并从 `x / 256` 继续，产出最多 `n` 个小端字节（低位在前）；`fromLE` 以 `b % 256 + 256 * fromLE rest` 还原为 `Nat`。`beBytesAux n x = (leBytesAux n x).reverse`，`fromBE` 以 `(b % 256) * 256 ^ rest.length + fromBE rest` 还原。字段串模型用 `takeN`/`dropN` 切字节表：`takeFieldLE`/`takeFieldBE` 切一个 `w` 字节字段，`encodeFieldsLE`/`encodeFieldsBE` 按 `(宽度, 值)` 串接，`decodeFieldsLE`/`decodeFieldsBE` 按宽度列表依次切回字段值，并在字节数恰等于宽度和时成功、在截断或尾随字节时返回 `none`。另定义 `yla1PrefixWidths = [4,1,1,1,1,4,2,4,4]`、`yla1PrefixBytes`、`yla1HeaderBytes`、`yla1HeaderWidths = yla1PrefixWidths ++ [4]` 与 `parseYla1Header`（不足 26 字节拒绝，否则切出前 26 字节解码为 10 个字段）。C1 结构体模型：`abiV1Widths = [4,4,8,12,12,4,4,4,12]`、`abiV1Bytes`、`fieldOffsets`（累计偏移，末项为总字节数）。`YLA1` 校验顺序模型：`WireError` 枚举八种错误变体；`WireHeader` 存 10 个整数字段（`magic : List Nat`），`WireConfig` 存声道数/采样率/每声道样本数；`wireHeaderOfBytes` 按固定偏移从原始字节抽取 10 个字段（偏移 0/4/5/6/7/8/12/14/18/22，宽度 4/1/1/1/1/4/2/4/4/4），`parseWireHeader` 先检查长度 26 再返回它；`validateHeader` 用显式嵌套 `match` 实现 `checkMagic → checkVersion → checkFormat → checkReserved → checkConfig` 短路；`checkCrc` 与 `checkPacketLen` 分别建模 CRC 相等判定和 `maxWord` 上限下的溢出/截断/尾随/成功分支；`validatePacket` 串联头部校验、长度校验和 CRC；`parseAndValidate` 串联头部解析与完整校验。

| 定理 | 内容 |
| --- | --- |
| `fromLE_leBytesAux_lt` | 对所有 `n x`，`x < 256 ^ n` 时 `fromLE (leBytesAux n x) = x` |
| `fromLE_leBytesAux_two` | 16 位无符号值（`x < 65536`）的 2 字节小端往返 |
| `fromLE_leBytesAux_four` | 32 位无符号值（`x < 4294967296`）的 4 字节小端往返 |
| `leBytesAux_length` | `leBytesAux n x` 的长度恰为 `n` |
| `beBytesAux_length` | `beBytesAux n x` 的长度恰为 `n` |
| `fromLE_append` | `fromLE (xs ++ ys) = fromLE xs + 256 ^ xs.length * fromLE ys` |
| `fromBE_append` | `fromBE (xs ++ ys) = fromBE xs * 256 ^ ys.length + fromBE ys` |
| `fromBE_reverse` | `fromBE xs.reverse = fromLE xs` |
| `fromBE_beBytesAux_lt` | 对所有 `n x`，`x < 256 ^ n` 时 `fromBE (beBytesAux n x) = x`（大端往返） |
| `takeN_append_length` | `takeN xs.length (xs ++ rest) = xs` |
| `dropN_append_length` | `dropN xs.length (xs ++ rest) = rest` |
| `takeN_length_of_le` | `n ≤ xs.length` 时 `(takeN n xs).length = n` |
| `dropN_length` | `(dropN n xs).length = xs.length - n` |
| `takeFieldLE_leBytes_concat` | `v < 256 ^ w` 时，小端编码字段后接 `rest` 能切回 `some (v, rest)` |
| `takeFieldBE_beBytes_concat` | `v < 256 ^ w` 时，大端编码字段后接 `rest` 能切回 `some (v, rest)` |
| `takeFieldLE_none_iff` | `takeFieldLE w bytes = none ↔ bytes.length < w` |
| `takeFieldBE_none_iff` | `takeFieldBE w bytes = none ↔ bytes.length < w` |
| `takeFieldLE_some_of_le` | `w ≤ bytes.length` 时存在 `v, rest` 使 `takeFieldLE w bytes = some (v, rest)` 且 `rest.length = bytes.length - w` |
| `takeFieldBE_some_of_le` | 大端同上的成功与剩余长度性质 |
| `takeFieldLE_some_length` | 若 `takeFieldLE w bytes = some (v, rest)`，则 `w ≤ bytes.length` 且 `rest.length = bytes.length - w` |
| `takeFieldBE_some_length` | 大端同上的成功与剩余长度性质 |
| `decodeFieldsLE_encode` | 所有字段值都小于 `256 ^ 宽度` 时，小端字段串解码结果逐字段还原 |
| `decodeFieldsBE_encode` | 所有字段值都小于 `256 ^ 宽度` 时，大端字段串解码结果逐字段还原 |
| `decodeFieldsLE_isSome_iff` | 小端字段流解码成功当且仅当 `bytes.length = ws.sum`（无截断、无尾随） |
| `decodeFieldsBE_isSome_iff` | 大端字段流解码成功当且仅当 `bytes.length = ws.sum`（无截断、无尾随） |
| `decodeFieldsLE_none_of_length_ne` | 小端字段流长度不等于宽度和时解码为 `none` |
| `decodeFieldsBE_none_of_length_ne` | 大端字段流长度不等于宽度和时解码为 `none` |
| `decodeFieldsLE_none_of_short` | 小端字段流截断（长度小于宽度和）时解码为 `none` |
| `decodeFieldsLE_none_of_long` | 小端字段流有尾随字节（长度大于宽度和）时解码为 `none` |
| `decodeFieldsBE_none_of_short` | 大端字段流截断时解码为 `none` |
| `decodeFieldsBE_none_of_long` | 大端字段流有尾随字节时解码为 `none` |
| `decodeFieldsLE_some_spec` | 小端解码成功时输出长度等于宽度个数，且输入长度等于宽度和 |
| `decodeFieldsBE_some_spec` | 大端解码成功时输出长度等于宽度个数，且输入长度等于宽度和 |
| `yla1_prefix_widths_sum` | `yla1PrefixWidths.sum = 22` |
| `yla1_prefix_bytes_eq` | `YLA1` 前缀字段宽度之和为 22 |
| `yla1_header_bytes_eq` | `YLA1` 固定头部总长度（前缀 + CRC32）为 26 |
| `yla1_header_widths_sum` | `yla1HeaderWidths.sum = 26` |
| `yla1_header_bytes_eq_widths_sum` | `yla1HeaderBytes = yla1HeaderWidths.sum` |
| `encodeFieldsLE_length` | `(encodeFieldsLE fs).length = (fs.map Prod.fst).sum`（编码长度等于宽度和） |
| `fieldOffsets_length` | `(fieldOffsets ws).length = ws.length + 1` |
| `yla1_prefix_offsets_eq` | `fieldOffsets yla1PrefixWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22]` |
| `yla1_header_offsets_eq` | `fieldOffsets yla1HeaderWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22, 26]` |
| `abiV1_widths_sum` | `abiV1Widths.sum = 64` |
| `abiV1_bytes_eq` | `abiV1Bytes = 64` |
| `abiV1_offsets_eq` | `fieldOffsets abiV1Widths = [0, 4, 8, 16, 28, 40, 44, 48, 52, 64]` |
| `abiV1_decode_encode` | 9 个字段宽度为 `abiV1Widths` 且各值 `< 256^宽度` 时，小端串接后逐字段还原 |
| `abiV1_encode_length` | 宽度序列为 `abiV1Widths` 的字段串小端编码长度恰为 64 |
| `leBytesAux_zero` | `leBytesAux n 0 = List.replicate n 0` |
| `fromLE_replicate_zero` | `fromLE (List.replicate n 0) = 0` |
| `fromLE_eq_zero_iff` | 每字节 `< 256` 时，`fromLE xs = 0 ↔ ∀ b ∈ xs, b = 0` |
| `leBytesAux_eq_zero_iff` | `v < 256^w` 时，`leBytesAux w v = replicate w 0 ↔ v = 0`（模型 `reserved0`/`reserved1` 全零校验） |
| `parseYla1Header_none_of_short` | 输入短于 26 字节时 `parseYla1Header bytes = none` |
| `parseYla1Header_isSome_iff` | `(parseYla1Header bytes).isSome = true ↔ yla1HeaderBytes ≤ bytes.length` |
| `parseYla1Header_encode` | 10 个字段宽度为 `yla1HeaderWidths` 且值合法时，编码后接任意负载可逐字段还原前 26 字节 |
| `parseWireHeader_error_of_short` | 输入短于 26 字节时 `parseWireHeader` 返回 `Truncated 26 bytes.length` |
| `parseWireHeader_ok_of_ge` | 输入至少 26 字节时 `parseWireHeader` 必成功解析出头部 |
| `parseWireHeader_isOk_iff` | `parseWireHeader` 成功当且仅当输入长度至少 26 字节 |
| `parseWireHeader_eq_ok_of_ge` | 输入至少 26 字节时，`parseWireHeader bytes = ok (wireHeaderOfBytes bytes)` |
| `wireHeaderOfBytes_fields_at_offsets` | 10 个字段逐一等于按偏移 0/4/5/6/7/8/12/14/18/22 与宽度 4/1/1/1/1/4/2/4/4/4 从原字节表切出的小端值（`magic` 为前 4 字节） |
| `wireHeaderOfBytes_offsets_match_table` | `fieldOffsets yla1HeaderWidths = [0,4,5,6,7,8,12,14,18,22,26]` 且 `yla1HeaderWidths = [4,1,1,1,1,4,2,4,4,4]` |
| `validateHeader_bad_magic` | 魔数不合法时返回 `BadMagic`，其余字段任意 |
| `validateHeader_bad_version` | 魔数合法而版本不为 1 时返回 `BadVersion h.version` |
| `validateHeader_bad_format` | 魔数与版本合法而格式号不匹配时返回 `BadFormat h.format` |
| `validateHeader_bad_reserved` | 前三项合法而保留字节非零时返回 `BadReserved h.reserved` |
| `validateHeader_bad_config` | 前四项合法而配置三元组不一致时返回 `ConfigMismatch` |
| `validateHeader_none_iff` | 头部校验通过当且仅当 7 个字段条件（魔数、版本、格式、保留、三项配置）全部成立 |
| `checkCrc_none_iff` | `checkCrc expected actual = none ↔ expected = actual` |
| `checkCrc_some_of_ne` | 期望值与实际值不等时返回 `BadCrc expected actual` |
| `checkPacketLen_overflow_truncated` | `26 + payloadLen > maxWord`（平台字长溢出）时返回 `Truncated maxWord packetLen` |
| `checkPacketLen_short_truncated` | 未溢出而包短于声明总长时返回精确的 `Truncated` |
| `checkPacketLen_long_trailing` | 未溢出而包长于声明总长时返回精确的 `TrailingBytes` |
| `checkPacketLen_ok` | 未溢出且包长恰为声明总长时返回 `26 + payloadLen` |
| `checkPacketLen_ok_iff` | 长度校验成功当且仅当无溢出、包长恰为 `26 + payloadLen` 且返回该总长 |
| `validatePacket_magic_priority` | 魔数错误先于长度与 CRC 返回 |
| `validatePacket_version_priority` | 魔数合法时版本错误先于格式/保留/配置/长度/CRC 返回 |
| `validatePacket_format_priority` | 魔数与版本合法时格式错误先于其余校验返回 |
| `validatePacket_reserved_priority` | 前三项合法时保留字节错误先于配置/长度/CRC 返回 |
| `validatePacket_config_priority` | 前四项合法时配置不一致先于长度与 CRC 返回 |
| `validatePacket_truncated_priority` | 头部全合法时长度截断（含溢出）先于 CRC 返回 |
| `validatePacket_trailing_priority` | 头部全合法时尾随字节错误先于 CRC 返回 |
| `validatePacket_bad_crc` | 头部与长度合法而 CRC 不匹配时返回 `BadCrc h.crc actualCrc` |
| `validatePacket_ok_of_all` | 头部、长度与 CRC 全合法时返回 `26 + payloadLen` |
| `validatePacket_ok_iff` | 完整校验成功当且仅当头部 7 项、长度无溢出且精确、CRC 相等，并返回声明总长 |
| `parseAndValidate_short_truncated` | 输入短于 26 字节时，`parseAndValidate` 的长度预检先于任何字段校验，返回 `Truncated 26 len` |
| `parseAndValidate_isOk_iff` | `parseAndValidate` 成功当且仅当头部解析成功且 `validatePacket` 成功 |
| `parseAndValidate_of_ge` | 输入至少 26 字节时，`parseAndValidate` 先解析出 `wireHeaderOfBytes bytes`，再转入 `validatePacket` |
| `validateHeader_wireHeaderOfBytes_none_iff` | 字节级头部五项检查通过当且仅当原始字节偏移 0/4/5/7/6/8/12 的字段全部合法 |
| `parseAndValidate_bad_magic_of_bytes` | 原始字节至少 26 字节且偏移 0 的 4 字节不等于 `YLA1` 时，魔数错误最先返回 |
| `parseAndValidate_bad_version_of_bytes` | 魔数合法而偏移 4 的版本字节不为 1 时，返回 `BadVersion`（带原始版本字节） |
| `parseAndValidate_bad_format_of_bytes` | 魔数与版本合法而偏移 5 的格式字节不匹配时，返回 `BadFormat` |
| `parseAndValidate_bad_reserved_of_bytes` | 前三项合法而偏移 7 的保留字节非零时，返回 `BadReserved` |
| `parseAndValidate_config_mismatch_of_bytes` | 前四项合法而偏移 6/8/12 的配置字段不一致时，返回 `ConfigMismatch` |
| `parseAndValidate_truncated_priority_of_bytes` | 头部字节五项合法时，长度截断（含溢出）先于 CRC 返回 |
| `parseAndValidate_trailing_priority_of_bytes` | 头部字节五项合法时，尾随字节错误先于 CRC 返回 |
| `parseAndValidate_bad_crc_of_bytes` | 头部与长度合法而偏移 22 的 CRC 不匹配时，返回 `BadCrc`（带原始 CRC） |
| `parseAndValidate_ok_of_bytes` | 字节级头部、长度与 CRC 全部合法时，返回解析头部与 `26 + payload_len` |

该模块覆盖整数层面的小端/大端字节表往返、字段串串联编解码与精确长度判定（成功当且仅当长度等于宽度和，截断/尾随均拒绝）、`YLA1` 前缀/含 CRC32 头部累计偏移与 26 字节头部解析模型、`YLA1` 校验短路顺序与八种错误变体（含长度溢出/截断/尾随与 CRC 相等判定）、`parseWireHeader` 固定字节偏移的逐字段抽取（与宽度表/偏移表对齐）以及 `parseAndValidate` 从原始字节起的截断/字段/长度/CRC 严格优先级，以及 C1 64 字节结构体的字段宽度/累计偏移/保留零判定；不建模 `u8` 字节数组、切片越界检查、CRC32 多项式与检错性质、`Vec` 实现、浮点 `f32` 位模式与有限性、Rust 校验函数/解码器的精化与无副作用语义、`yue-phys` 解码器实现或外部后端工厂。

### `Yue/Abi.lean`（6 条）

模型：`AbiResult.code` 把 C ABI 结果映射到 `0` 成功与 `-1..-8` 八类错误码；`PhysErrorTag` 抽象 `PhysError` 的九类分支标签（含 `other` 回退），`physToAbi` 按 `yue_abi::phys_error_code` 的匹配顺序映射，非 ABI 专属错误回退到 `-1`。

| 定理 | 内容 |
| --- | --- |
| `abiCode_ok` | 成功码为 `0` |
| `abiCode_negative_of_ne_ok` | 除成功外所有返回码均为负数 |
| `abiCode_injective` | 九个返回码互不相同（映射可区分） |
| `physToAbi_codes` | 八类显式分支的码值逐一为 `-1..-8` |
| `physToAbi_other_fallback` | 未列出的错误回退到 `-1` |
| `physToAbi_never_ok` | 任何 `PhysErrorTag` 都不会映射为成功 |

该模块只覆盖错误码常量与映射表取值；不建模 `repr(C)` 布局、指针前置条件、Rust `match` 编译结果或 `decode_abi_impulse_v1` 的校验路径。

### `Yue/AbiDecode.lean`（23 条）

模型：复用 `Yue.Wire` 的 `abiV1Bytes = 64`、`fromLE`、`takeN`、`dropN`，用 `abiField bytes offset width` 抽取小端整数字段；`abiReservedOk` 校验偏移 48 的 4 字节为 0 且偏移 52 起的 12 字节全零；`abiPositionFinite`/`abiNormalFinite` 把三个浮点分量的有限性抽象为布尔谓词；`abiDecode` 按 Rust `decode_abi_impulse_v1` 的实际顺序校验：长度 → 版本(=1) → flags(≤1) → frame(< frameCount) → 保留区 → position/normal/energy 有限性 → energy 范围 → normal 单位长度，通过后返回 `AbiDecoded` 整数字段模型。`AbiDecodeError` 的十个变体与拒绝分支一一对应。

| 定理 | 内容 |
| --- | --- |
| `allZero_eq_true_iff` | `allZero xs = true ↔ xs` 中每个字节都为零 |
| `abiReservedOk_eq_true_iff` | 保留区通过当且仅当 `reserved0 == 0` 且 12 字节 `reserved1` 全零 |
| `abiDecode_length_priority` | 长度不等于 64 时返回 `length`，优先于其余所有校验 |
| `abiDecode_version_priority` | 长度正确而版本不为 1 时返回 `version`，优先于 flags/frame/保留区/浮点 |
| `abiDecode_flags_priority` | 版本正确而 flags > 1 时返回 `badFlags`，优先于 frame/保留区/浮点 |
| `abiDecode_frame_priority` | flags 合法而 `frameCount ≤ frame` 时返回 `frameRange`，优先于保留区/浮点 |
| `abiDecode_reserved_priority` | 保留区非零时返回 `badReserved`，优先于 position/normal/energy 校验 |
| `abiDecode_position_priority` | position 谓词失败时返回 `nonFinitePosition`，优先于 normal/energy |
| `abiDecode_normal_priority` | normal 谓词失败时返回 `nonFiniteNormal`，优先于 energy 校验 |
| `abiDecode_energy_finite_priority` | energy 非有限时返回 `nonFiniteEnergy`，优先于范围与法线校验 |
| `abiDecode_energy_range_priority` | energy 超出范围时返回 `energyRange`，优先于法线单位长度校验 |
| `abiDecode_normal_unit_priority` | 前置检查全通过而 normal 非单位长度时返回最后一个拒绝 `normalNotUnit` |
| `abiDecode_ok_of_all` | 全部条件通过时返回 `.ok`，且逐字段等于对应偏移的小端整数值 |
| `abiDecode_ok_length` | 解码成功蕴含 `bytes.length = 64` |
| `abiDecode_ok_version` | 解码成功蕴含版本字段为 1 |
| `abiDecode_ok_flags` | 解码成功蕴含 `¬ 1 < flags` |
| `abiDecode_ok_frame` | 解码成功蕴含 `¬ frameCount ≤ frame` |
| `abiDecode_ok_reserved` | 解码成功蕴含保留区全部为零 |
| `abiDecode_ok_position` | 解码成功蕴含 position 三个分量都通过抽象有限性谓词 |
| `abiDecode_ok_normal` | 解码成功蕴含 normal 三个分量都通过抽象有限性谓词 |
| `abiDecode_ok_energy` | 解码成功蕴含 energy 有限性谓词与范围谓词都通过 |
| `abiDecode_ok_normal_unit` | 解码成功蕴含 normal 单位长度谓词通过 |
| `abiDecode_ok_values` | 解码成功同时蕴含 position/normal/energy 有限性、energy 范围与 normal 单位长度全部通过 |

该模块覆盖字节级错误短路优先级与成功前置条件的整数模型；浮点字段仅保留原始 32 位整数值并抽象为布尔谓词，不建模 IEEE-754 `f32` 位模式、NaN/Inf 判定、`1e-6` 法线容差、平方根/浮点舍入、Rust 切片边界或 `decode_abi_impulse_v1` 的逐位精化。

### `Yue/Voice.lean`（92 条）

模型：`PoolState = active | virtual | stopped`、`Voice { id, priority, state, frames }`、`Pool { maxActive, voices, nextId }`；`activeCount` 逐项统计 `active`，`idsUnique` 为 `(vs.map Voice.id).Nodup`，`idsFresh vs nextId` 为 `∀ v ∈ vs, v.id < nextId`；`eligibleBool p v` 表示活跃且 `priority < p`，`keyLeBool` 比较 `(priority, id)` 字典序；`pickVictim` 递归取最小可抢占者；`markStopped` 把匹配 id 的状态改为 `stopped`；`start` 在有空位时追加 `active`，否则抢占最小 victim 或追加 `virtual`。`hasVoiceBool`/`hasVirtualBool` 判定目标 id 是否存在/是否为虚拟语音；`stop` 命中时把匹配 id 标记为 `stopped` 并返回 `true`，否则池不变；`reviveVoice` 把匹配 id 的虚拟语音改为 `active`，`revive` 仅在池未满且存在目标虚拟语音时映射并返回 `true`，否则池不变。`dropFirstState target` 删除列表中第一条状态为 `target` 的语音；`dropOldestRetained` 对齐 Rust `evict_oldest_retained`：先删最旧的 `stopped`，没有才删最旧的 `virtual`；`dropFirstState_exists`/`dropFirstState_none_of_forall` 建模存在性与不误删；`retained_exists_nonactive`/`dropOldestRetained_exists` 建模保留计数与可淘汰性；`active_ids_into` 相关模型见下。`activeIds` 按存储顺序列出活跃语音 id；`writeActiveAux` 递归消费缓冲区头并写入活跃 id、把非活跃语音跳过，成功返回 `(写入数, 新缓冲区)`，缓冲区不足返回 `none`；`activeIdsInto` 先检查 `buf.length < activeCount vs`，不足返回 `.error activeCount`，否则取 `writeActiveAux` 的成功结果（不可达的 `none` 也归为 `.error activeCount`）。

| 定理 | 内容 |
| --- | --- |
| `bool_eq_false_of_not_true` | Bool 不为 `true` 时必为 `false`（辅助引理） |
| `activeCount_append_active` | 追加一条活跃语音后活跃数加一 |
| `activeCount_append_virtual` | 追加一条虚拟语音后活跃数不变 |
| `activeCount_markStopped_le` | `markStopped` 不会增加活跃数 |
| `markStoppedVoice_id` | `markStoppedVoice` 不改变语音 id |
| `markStopped_ids` | `markStopped` 整体不改变 id 列表 |
| `idsUnique_markStopped` | `markStopped` 保持 id 唯一性 |
| `markStopped_eq_self` | 列表不含目标 id 时，`markStopped` 是恒等 |
| `activeCount_markStopped_of_mem_active` | id 唯一且目标活跃时，`markStopped` 后活跃数恰减一 |
| `eligibleBool_eq_true_iff` | `eligibleBool p v = true ↔ v.state = .active ∧ v.priority < p` |
| `keyLeBool_eq_true_iff` | `keyLeBool a b = true ↔ a` 的键不大于 `b` 的键 |
| `keyLe_trans` | 键 `(priority, id)` 字典序的传递性 |
| `keyLe_total` | 键 `(priority, id)` 字典序的完全性 |
| `pickVictim_mem` | `pickVictim p vs = some v` 时 `v ∈ vs` |
| `pickVictim_eligible` | 选出的 victim 活跃且优先级严格低于 `p` |
| `pickVictim_none_all` | `pickVictim p vs = none` 时列表中没有可抢占语音 |
| `pickVictim_eq_none_of_no_eligible` | 没有可抢占语音时 `pickVictim p vs = none` |
| `pickVictim_min` | 选出的 victim 的键不劣于任何可抢占语音的键 |
| `start_started_of_slot` | 活跃数小于上限时 `start` 返回 `Started nextId` |
| `start_active_le` | id 唯一且原活跃数不超上限时，`start` 后活跃数仍不超上限 |
| `start_stolen_victim` | 发生抢占时 victim 来自原列表、活跃、优先级严格更低、键最小，且在新池中被标为停止 |
| `start_virtualized_no_lower` | 被虚拟化时原池没有严格低优先级的活跃语音（`p ≤ priority`） |
| `start_full_no_lower_virtualizes` | 池满且没有更低优先级活跃语音时，新语音一定被虚拟化 |
| `idsFresh_snoc` | 追加 id 为 `fresh` 的语音后所有 id 仍小于 `fresh + 1` |
| `idsUnique_append_fresh` | 向 id 唯一且旧 id 都小于 `fresh` 的列表追加 `fresh` 后仍唯一 |
| `idsFresh_markStopped` | `markStopped` 保持 id 新鲜性 |
| `start_idsUnique` | `start` 保持 id 唯一性 |
| `start_idsFresh` | `start` 保持“所有 id 小于下一个 id” |
| `start_invariants` | `start` 同时保持容量上限、id 唯一与 id 新鲜三个不变量 |
| `hasVoiceBool_eq_true_iff` | `hasVoiceBool id vs = true ↔ ∃ v ∈ vs, v.id = id` |
| `hasVirtualBool_eq_true_iff` | `hasVirtualBool id vs = true ↔ ∃ v ∈ vs, v.id = id ∧ v.state = .virtual` |
| `markStoppedVoice_idem` | 对单条语音重复标记停止是幂等的 |
| `markStopped_idem` | 对整个列表重复 `markStopped` 是幂等的 |
| `hasVoiceBool_markStopped` | `markStopped` 不改变 `hasVoiceBool id` |
| `stop_fst_eq_true_iff` | `(stop pool id).1 = true ↔ hasVoiceBool id pool.voices = true` |
| `markStopped_mem_state_of_id` | `markStopped` 后所有匹配该 id 的语音状态均为 `stopped` |
| `hasVirtualBool_markStopped_false` | `markStopped` 后不存在该 id 的虚拟语音 |
| `stop_voices_of_hit` | 命中时 `stop` 返回 `true` 且 `voices = markStopped id voices` |
| `stop_hit_marks_stopped` | 命中后新池中存在同 id 且状态为 `stopped` 的语音 |
| `stop_activeCount_le` | `stop` 不会增加活跃语音数 |
| `stop_activeCount_of_active_hit` | 目标活跃且 id 唯一时，`stop` 后活跃数加一等于原活跃数 |
| `stop_idsUnique` | `stop` 保持 id 唯一性 |
| `stop_idsFresh` | `stop` 保持“所有 id 小于下一个 id” |
| `stop_invariants` | `stop` 同时保持容量、id 唯一与 id 新鲜三个不变量 |
| `stop_idempotent_voices` | 对同一 id 连续 `stop` 后语音列表不变 |
| `reviveVoice_id` | `reviveVoice` 不改变语音 id |
| `reviveVoice_stopped` | `stopped` 语音不会被 `reviveVoice` 改变 |
| `revive_ids` | `reviveVoice` 映射不改变语音 id 列表 |
| `idsUnique_revive` | `reviveVoice` 映射保持 id 唯一性 |
| `idsFresh_revive` | `reviveVoice` 映射保持 id 新鲜性 |
| `voiceActive_reviveVoice_le` | `reviveVoice` 不减少单条语音的活跃贡献 |
| `voiceActive_reviveVoice_le_succ` | `reviveVoice` 最多让单条语音的活跃贡献加一 |
| `activeCount_revive_le` | `reviveVoice` 映射不减少整个列表的活跃数 |
| `activeCount_revive_eq_add` | id 唯一且存在目标虚拟语音时，复活映射恰使活跃数加一 |
| `activeCount_revive_le_succ` | id 唯一时，复活映射最多使活跃数加一 |
| `revive_voices_of_hit` | `revive` 成功时返回 `true` 且 `voices = voices.map (reviveVoice id)` |
| `revive_fst_eq_true_iff` | `revive` 返回 `true` 当且仅当池未满且存在目标虚拟语音 |
| `revive_marks_active_of_mem` | 复活成功时新池存在同 id、保持 priority/frames 且状态为 `active` 的语音 |
| `revive_activeCount_le` | id 唯一且原池不超上限时，`revive` 后活跃数仍不超上限 |
| `revive_activeCount_of_virtual_hit` | id 唯一、池未满且目标虚拟时，`revive` 后活跃数恰加一 |
| `revive_idsUnique` | `revive` 保持 id 唯一性 |
| `revive_idsFresh` | `revive` 保持“所有 id 小于下一个 id” |
| `revive_full` | 池满时 `revive` 返回 `false` 且池不变 |
| `revive_no_virtual` | 不存在目标虚拟语音时 `revive` 返回 `false` 且池不变 |
| `revive_after_stop` | 已停止的语音不能被 `revive` 复活：返回 `false` 且池不变 |
| `revive_invariants` | `revive` 同时保持容量上限、id 唯一与 id 新鲜三个不变量 |
| `activeCount_eq_length_activeIds` | 活跃语音数等于按存储顺序列出的 `activeIds` 长度 |
| `writeActiveAux_none_iff` | `writeActiveAux vs buf = none ↔ buf.length < activeCount vs` |
| `writeActiveAux_spec` | 写入成功时写入数等于活跃数、输出与输入缓冲区长度相等、`out.take n = activeIds vs`、`out.drop n = buf.drop n`（尾部不变） |
| `writeActiveAux_some_of_ge` | 缓冲区长度不小于活跃数时写入必定成功，且写入数等于 `activeCount vs` |
| `activeIdsInto_short_error` | 缓冲区长度小于活跃数时 `activeIdsInto` 返回 `.error (activeCount vs)` |
| `activeIdsInto_error_iff` | `activeIdsInto vs buf = .error k ↔ buf.length < activeCount vs ∧ k = activeCount vs` |
| `activeIdsInto_ok_of_ge` | 容量足够时存在成功结果 `.ok (activeCount vs, out)`，且 `out` 长度不变、前缀为 `activeIds vs`、尾部等于原缓冲区尾部 |
| `activeIdsInto_ok_spec` | 任意成功结果都满足写入数等于活跃数、长度不变、前缀为活跃 id、尾部不变 |
| `activeIdsInto_ok_exists_iff` | 存在成功结果当且仅当 `activeCount vs ≤ buf.length` |
| `activeIdsInto_zero` | 没有活跃语音时，任意缓冲区（含空缓冲区）成功返回 `.ok (0, buf)` 且原样保留 |
| `retainedCount_cons_nonactive` | 表头非活跃时保留计数等于尾部保留计数加一 |
| `retainedCount_cons_active` | 表头活跃时保留计数等于尾部保留计数 |
| `activeCount_dropFirstState` | 删除任一非活跃状态的语音不改变活跃计数 |
| `retainedCount_dropFirstState` | 删除任一非活跃状态的语音使保留计数恰好减一 |
| `dropFirstState_exists` | 列表中存在目标状态时，删除模型必返回某个更短列表 |
| `dropFirstState_none_of_forall` | 列表中不存在目标状态时删除模型返回 `none`（不误删其它状态） |
| `retained_exists_nonactive` | 保留计数为正时必存在至少一条非活跃语音 |
| `dropOldestRetained_exists` | 有保留语音时，按“先 Stopped 后 Virtual”总能淘汰一条 |
| `activeCount_dropOldestRetained` | 淘汰一条保留语音不改变活跃计数 |
| `retainedCount_dropOldestRetained` | 淘汰一条保留语音使保留计数恰好减一 |

该模块覆盖列表整数模型上的容量、抢占选择、虚拟化、`stop`/`revive` 状态机、id 不变量、保留上限淘汰顺序（`dropFirstState` 先 `stopped` 后 `virtual` 的实际优先级）以及 `active_ids_into` 的纯函数写入语义（容量不足返回活跃数错误、容量足够时恰好改写前缀为按存储顺序的活跃 id、长度与尾部不变）；不建模 `Vec` 分配/容量、`&mut [u32]` 原地可变切片/别名、`u8`/`u32`/`u64` 宽度与溢出、`next_id` 的 32 位回绕、线程安全、实际渲染行为或 Rust 实现精化。


### `Yue/Crc32.lean`（29 条）

模型：IEEE 802.3 CRC32 显式整数递推——`crc32Poly = 0xEDB88320`、`crc32Init = 0xFFFFFFFF`、`crcBit` 逐位右移并按最低位异或多项式、`crcBits`/`crcByte`/`crcState` 处理字节流、`crc32Parts head payload` 对前缀与载荷更新、`crc32 = crc32Parts []`；`xorBytes`/`flipByteAt` 建模按字节异或错误与单比特翻转。

| 定理 | 内容 |
| --- | --- |
| `crc32_empty` | `crc32 [] = 0` |
| `crc32_123456789` | 标准校验向量 `crc32 [49,50,51,52,53,54,55,56,57] = 0xCBF43926`（`decide`） |
| `crcState_append` | 状态对字节表拼接可组合：`crcState c (xs ++ ys) = crcState (crcState c xs) ys` |
| `crc32Parts_eq_update` | `crc32Parts head payload` 等于在 `head` 前缀状态上继续处理 `payload` 再取反 |
| `xor_eq_zero_iff` / `xor_right_cancel` | 异或为零当且仅当相等；异或满足右消去律 |
| `crcBit_lt` / `crcBit_eq_zero_iff` | 32 位状态经一位更新仍在 `2^32` 内；结果为零当且仅当输入状态为零 |
| `crcBits_lt` / `crcBits_eq_zero_iff` / `crcBits_zero` | 任意位更新保持 32 位范围；零状态处理任意位仍为零，且仅零状态得到零 |
| `crcByte_lt` / `crcState_lt` | 字节与字节表更新保持状态在 `2^32` 内 |
| `crcState_zero_zeros` | 全零字节表把零状态保持为零 |
| `crcByte_zero_byte_ne` / `crcState_zeros_preserves_nonzero` | 非零字节进入零状态后状态非零，后续任意零字节不回到零 |
| `crcBit_testBit` | 逐位更新的位级表达式与 `testBit` 形式一致 |
| `bool_and_xor_distrib` / `crcBit_xor` / `crcBits_xor` / `crcState_xor` | 布尔与/异或分配律、按位更新对状态异或的线性（输入字节表等长且字节 `< 256`） |
| `xorBytes_zeros` | 与全零错误表异或不改变原表 |
| `flipByteAt_eq_xorBytes` | 翻转单字节某比特等价于与对应单比特错误序列异或 |
| `crcState_single_bit_error_ne_zero` | 从零状态处理任意位置单比特错误加任意零字节后状态仍非零 |
| `eq_zero_of_mem_replicate_zero` | 零重复列表中的元素必为零 |
| `crc32_xorBytes` | CRC 线性：`crc32 (xorBytes bytes err) = crc32 bytes ^^^ crcState 0 err`（等长合法字节表） |
| `crc32_single_bit_error_list_ne` | 单比特错误表使 CRC 变化 |
| `crc32_detects_single_bit_flip` | 任意非空合法字节表中任意位置单比特翻转都会被 CRC32 检出 |
| `crc32Parts_eq_crc32_append` | 帧容器抽象 `crc head payload = crc32 (head ++ payload)`，可把 `Yue.Wire`/`Yue.FrameWire`/`Yue.LossyDecode` 的抽象 `crc` 实例化为 `crc32Parts` |

该模块覆盖 IEEE CRC32 多项式的整数递推、标准向量、状态界、线性与单比特检错；不建模 Rust 字节/切片实现精化、位运算编译结果、CRC32 的密码学强度（可被重算，不作完整性认证）或大端变体。

### `Yue/FrameState.lean`（25 条）

模型：在 `Yue.Frame` 的 `nextIndex = (i+1) % 2^32` 之上定义 `FrameState { expectedIndex, samples }`、`FrameStepInfo` 与 `FrameStepResult ε`（结果或错误加状态）；`decodeYfr1Step`/`decodeYla1Step` 复用 `Yue.FrameWire.decodeYfr1` 与 `Yue.LossyDecode.decodeYla1`，`applyLossyResult` 把有损结果落到状态，`concealStep sampleCount failure st` 成功时向 `samples` 追加 `sampleCount` 个 0 并推进 `expectedIndex`，失败时状态不变；`EncodeState { nextIndex, outBytes }` 与 `encodeStep frameBytes failure st` 建模编码器：成功写帧并推进序号，失败保持状态。`Valid` 表示 `expectedIndex < 2^32`。

| 定理 | 内容 |
| --- | --- |
| `nextIndex_lt` / `nextIndex_valid` | `nextIndex i < 2^32` 恒成立 |
| `nextIndex_cases` | 合法状态下 `nextIndex i = if i = 2^32-1 then 0 else i+1` |
| `decodeYfr1Step_ok_of_decode` | YFR1 解码成功时步骤返回成功且状态追加解码样本、推进序号 |
| `decodeYfr1Step_error_preserves` | YFR1 解码失败时输出样本与前缀、期待序号完全不变 |
| `applyLossyResult_ok` / `applyLossyResult_error_preserves` | 有损解码结果成功时追加样本并推进序号；失败时状态不变 |
| `decodeYla1Step_error_preserves` | YLA1 解码失败时输出与前缀、序号不变 |
| `decodeYla1Step_ok` | YLA1 解码成功时追加样本、推进序号并返回成功信息 |
| `decodeYfr1Step_ok_frame_index` / `decodeYla1Step_ok_frame_index` | 成功时返回的 `frameIndex` 等于步骤前期待序号 |
| `decodeYfr1Step_ok_advance_cases` / `decodeYla1Step_ok_advance_cases` | 成功时序号严格 `+1`，`2^32-1` 后回绕到 0 |
| `concealStep_failure_preserves` | 补偿失败时状态不变并返回错误码 |
| `concealStep_ok` | 补偿成功时追加静音、返回丢帧序号并推进序号 |
| `concealStep_ok_advance_cases` | 补偿成功时序号同样 `+1`/回绕 |
| `concealStep_ok_length_and_prefix` | 补偿成功后原样本前缀不变，长度恰增加 `sampleCount` |
| `decodeYfr1Step_preserves_valid` / `decodeYla1Step_preserves_valid` / `concealStep_preserves_valid` | 三种步骤都保持期待序号在 32 位范围内 |
| `encodeStep_failure_preserves` | 编码失败不改输出字节与下一序号 |
| `encodeStep_ok` | 编码成功追加整帧字节并推进序号，返回原序号与帧字节数 |
| `encodeStep_ok_advance_cases` | 编码成功时序号 `+1`/回绕 |
| `encodeStep_ok_prefix_and_length` | 编码成功后输出字节保留原前缀并追加全部帧字节 |
| `encodeStep_preserves_valid` | 编码步骤保持下一序号在 32 位范围内 |

该模块覆盖 YFR1/YLA1 解码、conceal 与编码适配层的状态机与副作用语义；不建模 Rust `Vec`/切片实现、后端内部状态/错误码映射细节、trait 对象或 Rust 实现精化。

### `Yue/FrameConfig.lean`（15 条）

模型：`FrameConfigModel { sampleRate, channels, samplesPerChannel }`，`Valid` 对应 Rust `FrameConfig::validate` 的 `1 ≤ sampleRate ≤ 192000`、`1 ≤ channels ≤ 2`、`1 ≤ samplesPerChannel ≤ 5760`；`sampleCount = channels * samplesPerChannel`，`payloadBytes = sampleCount * 2`。

| 定理 | 内容 |
| --- | --- |
| `valid_rate_bounds` / `valid_samples_bounds` | 合法配置的采样率与每声道样本数上下界 |
| `valid_channels_cases` | 合法配置声道数只能是 1 或 2 |
| `valid_sample_count_pos` / `valid_sample_count_le` | 合法配置总样本数为正且不超过 `maxSampleCount = 11520` |
| `valid_payload_bytes_pos` / `valid_payload_bytes_le` | 合法配置 PCM16 载荷字节数为正且不超过 `maxPcmPayloadBytes = 23040` |
| `valid_payload_bytes_lt_u32` | 合法配置载荷字节数严格小于 `2^32`，转 `u32` 不会失败 |
| `max_config_valid` | 最大合法配置 `(192000, 2, 5760)` 通过校验，总样本 11520、载荷 23040 字节 |
| `zero_rate_rejected` / `over_rate_rejected` | 采样率 0 与 192001 被拒绝 |
| `zero_channels_rejected` / `three_channels_rejected` | 声道数 0 与 3 被拒绝 |
| `zero_samples_rejected` / `over_samples_rejected` | 每声道样本数 0 与 5761 被拒绝 |

该模块覆盖 `FrameConfig::validate` 的整数边界与载荷上界；不建模 Rust `u8`/`u16`/`u32` 读取、公开字段构造非法配置后各入口的校验路径、`opus_class` 预设换算或 Rust 实现精化（Rust 侧由 `frame_config.rs` 与单测覆盖）。

## 模型与实现的差异（必须读）

这些定理证明的是 **Lean 的抽象模型**，不是 Rust 代码本身。没有做"精化证明"的地方，一条条列在这里：

| 模型 | Rust 实现 | 差异 | 是否有精化证明 |
| --- | --- | --- | --- |
| `Basic.clip : Int → Int`（if 链） | `yue_core::clip : f32 → f32`（`clamp` + `NaN→0`） | 数域不同：`Int` vs `f32`；`NaN` 分支未建模 | **无** |
| `Q31` 抽象为 `Int` + `ONE` | `Q31(i32)`，`from_f32` 有 `round`/饱和 | 舍入、饱和路径未建模 | **无** |
| `Fixed.satAdd` / `gainQ`（`Int`） | `Q31::saturating_add` / `Q31::gain`（`i32`/`i64` 算术、`clamp`、算术右移） | 只建模值域内的 `clip(a+b)` 与 `clip((a*g+2^29)/2^30)`；未建模 `i32::saturating_add` 溢出、`i64` 溢出、`round`/`NaN` 或 Rust 函数精化 | **无** |
| `Acc.gainQ_eq_raw` / `sumQ` / `Contrib` / `MixError` / `validateFrom` / `validateM` / `gainTermAt` / `mixAccAt` / `mixOutAt` / `writeSlots` / `mixIntoModel`（`Int`、`Nat`、`List`） | `yue_mix::{mix, mix_into}` 的 `i64` 增益项、累加器、出口钳位与输入校验/写入 | 建模合法输入范围内单路增益商、64 路累加不超 `64 * ONE = 2^36`、出口 `clip` 后输出界，以及纯函数校验/写入语义（路数上限优先、逐条 `id → gain → samples` 短路、错误不产生输出、成功长度保持并逐槽写入）；未建模 Rust `i64` 溢出语义、`Vec`/切片/`usize`/`u32`、排序分配、原地别名或逐位精化 | **无** |
| `Mix.satAdd`（逐路钳位） | `mix()`（全部 `i64` 累加，出口一次钳位） | **不是同一个函数**；只共享"输出有界"的弱不变量 | **无** |
| `State.step` | `yue_event::step` | 12 种组合逐项一致（人工核对 + Rust 穷举测试），但无形式精化 | **无** |
| `Doctor.diagnoseAux` | `yue_doctor::diagnose` | 非空链逻辑一致；原因码用 `Nat` 抽象，未逐码映射 | **无** |
| `Pack.unpack5` / `Pack.packParam` | `yue_core::pack::{pack_trits, unpack_trits, ParamFrame}` | 值域、低位在前、保留码位拒绝一致（穷举 243 字节与 15360 码位测试）；无形式精化证明 | **无** |
| `Time.sampleAtBar` / `barOfSample` / `sampleAtTick` / `sampleAtTickCapped`（`Nat`） | `yue_time::Tempo::sample_at` / `bar_of_sample`（`i128` 快速路径 + `i128` 溢出时 `Wide256` 精确二分、`u64` 饱和） | 建模 bar 边界互逆、任意 `(bar, beat, tick)` 的 `Nat` 精确上取整、monotonic、ceil 上下界与 `u64` 截顶，并证明任意拍/分拍反推小节只能为 `bar` 或 `bar+1`（严格小于/等于下一小节边界精确区分），给出旧 `i128` 中间溢出见证；未建模 Rust `i128`/`Wide256` 逐位实现、负数截断或 Rust 精化 | **无** |
| `Crc32.crc32` / `crc32Parts` / `crcState` / `xorBytes` / `flipByteAt`（`Nat`、`List Nat`） | `yue_codec::frame::crc32_parts` 与 `lossy_wire`/帧容器中的 CRC32 校验 | 建模 IEEE 802.3 多项式递推、空串/`"123456789"` 向量、32 位状态界、状态可组合、异或线性与单比特翻转检出，并桥接抽象 `crc head payload = crc32 (head ++ payload)`；不建模 Rust `u8` 实现精化或密码学完整性 | **无** |
| `FrameState.decodeYfr1Step` / `decodeYla1Step` / `concealStep` / `encodeStep`（`FrameState`、`EncodeState`、`Except`） | `PcmFrameEncoder/Decoder`、`LossyEncoder/Decoder`、`ImaAdpcmBackend` 的 `encode_into`/`decode_into`/`conceal_into` | 建模失败不改输出/序号、成功追加并序号 `+1`/`u32::MAX` 回绕、conceal 追加静音、编码成功追加整帧与失败不污染；未建模 Rust `Vec`/切片、后端内部状态/错误码、`payload_len` 超 `u32` 或 trait 对象精化 | **无** |
| `FrameConfigModel.Valid` / `sampleCount` / `payloadBytes`（`Nat`） | `yue_codec::frame::FrameConfig::{new, validate, sample_count, payload_bytes}` | 建模 `1..=192000`、声道 `1..=2`、每声道样本 `1..=5760`、总样本 ≤ 11520、PCM 载荷 ≤ 23040 `< 2^32` 与越界组合拒绝；未建模 `opus_class` 换算、公开字段 struct literal 的入口校验或 Rust 精化 | **无** |
| `Rle.runs` / `expand` / `splitRun` / `splitRuns` / `recordsBytes` / `decodeRecords` / `yrl1Bytes` / `decodeYrl1` / `decodeRecordsE` / `decodeYrl1E` / `Yrl1Error`（`List α`、`List Nat`、`Nat`、`Except`） | `yue_codec::{encode_rle, decode_rle}`（`YRL1` 字节格式、`i16`、`Vec<u8>`、`usize`/`u32`） | 建模列表级游程往返、按任意正上限（含 65535）拆分并保持展开、每段非空且不超限，以及魔数/4 字节 count/4 字节记录/零游程/尾随残字节拒绝的字节层往返（含 `decodeYrl1 (yrl1Bytes rs) = some rs`）与 `badMagic`/`badLength` 错误变体、残尾、零游程、`count` 超上限/不一致的拒绝顺序；未建模 `i16` 双补码位模式、`xs.len() as u32` 截断、`Vec` 分配失败（`OutOfMemory`）、`usize` 累加溢出、切片实现、Rust 函数逐位精化或压缩率 | **无** |
| `Bank.casLookup` / `casPut`（`Nat` 做哈希、`List Nat` 做字节） | `yue_bank::LocalStore`（`objects/xx/...` 文件） | 只建模键值语义（不覆盖、幂等、无重复键、条目数上界）；未建模 SHA-256 碰撞、目录布局、`tmp` 暂存、原子改名、`fsync`、并发与 IO 错误 | **无** |
| `Remote.casPull`（`CasStore` 与 `List CasHash`） | `yue_bank::remote::{RemoteStore, HttpRemote, ObjectBackend}` | 只建模“按清单哈希从远端查值并写入本地、不覆盖已有键”的键值语义；未建模 SHA-256 校验、HTTP 解析/超时/响应上限、Bearer 令牌、`contains`/`put` 竞赛、清单字节数核对、并发或 Rust 实现 | **无** |
| `Http.unsafeHeaderChar` / `allSafeChars` / `status3`（`Nat`、`List Nat`、`Bool`） | `yue_bank::remote::{is_unsafe_log_char, read_head}`（`char`、UTF-8 文本、`split("\r\n")`） | 只建模逐字符控制/格式字符拒绝（C0/C1 控制、零宽/双向格式、分隔符、BOM）、拼接拒绝与三位 ASCII 十进制状态码判定；未建模 UTF-8 解码、字节长度上限、状态行版本/原因短语、头部行解析或 IO | **无** |
| `Abi.AbiResult` / `physToAbi`（九类返回码与 `PhysErrorTag`） | `yue_abi::{phys_error_code, yue_phys_decode_impulse_v1}`（`i32`、`#[repr(C)]`、原始指针前置条件） | 只建模错误码常量取值、互异性、负数性与 `PhysError` 分支到码值的匹配顺序（含回退 `-1`）；未建模结构体布局、指针/对齐、Rust `match` 实现或解码校验路径 | **无** |
| `AbiDecode.abiField` / `abiReservedOk` / `abiPositionFinite` / `abiNormalFinite` / `abiDecode` / `AbiDecodeError` / `AbiDecoded`（`List Nat`、`Nat`、`Bool`、`Except`） | `yue_phys::decode_abi_impulse_v1`（`&[u8]`、`u32`/`u64`/`f32`、`PhysError`、`normal_is_unit`） | 只建模 C1 64 字节字段偏移抽取、保留区全零、错误短路优先级（长度 → 版本 → flags → frame → 保留区 → position/normal/energy 有限性 → energy 范围 → normal 单位长度）与成功前置条件；浮点有限性/范围/单位长度是任意布尔谓词，不建模 `f32` 位模式、`1e-6` 容差、浮点平方和/开方、切片边界或 Rust 实现精化 | **无** |
| `Graph.padList_aligns` / `blockLen_add`（`Nat`） | `yue_graph::{compile_exec_with_resampling, Executor}`（`u64`/`u128`、`i32` 缓冲、延迟线、零阶保持/多相 FIR 边重采样） | 只建模 PDC 补齐与 `ceil` 分块长度代数；拓扑序存在性、可达无环、最长路径与汇点总延迟由 `Yue.GraphTopo` 抽象覆盖；`Fir` 节点逐样本整数点积、历史更新与分块拼接由 `Yue.GraphFir` 抽象覆盖，`Biquad` 节点的整数累加界、饱和输出/状态界与逐块拼接由 `Yue.GraphBiquad` 抽象覆盖；未建模跨速率到达换算的逐样本精化、延迟线/`pending` 环形缓冲、跨块 `last` 采样、预分配边界、`u64`/`u128` 溢出；图级频响与失真未证，独立 FIR 见研究工程 | **无** |
| `GraphFir.graphFirPush` / `graphFirRun`（`List Int`、`Int`） | `yue_graph::{ExecNode::fir, Op::Fir, Executor}` 的 `fir_step` 与历史更新（`i32` 抽头/样本、`i128` 累加、`usize` 环形下标） | 建模 Q31 点积 `i128` 界、加偏移不溢出、输出 `[-ONE, ONE]`/`i32` 界、历史与输出个数保持、任意输出有界、单抽头恒等、直流不动点及逐块拼接（`graphFirRun_append`）；未建模 Rust 环形索引实现、抽头设计频响或逐位源码精化 | **无** |
| `GraphBiquad.biquadPush` / `biquadRun` / `biquadYAcc_absLe` / `biquadS1Acc_absLe` / `biquadS2Acc_absLe`（`Int`、`Int × Int`、`List Int`） | `yue_graph::{ExecNode::biquad, Op::Biquad, Executor}` 的 `biquad_step` 与 `(s1, s2)` 状态更新（`i64` 系数、`i32` 样本/状态、`i128` 累加、削波） | 建模三处 Q60 累加器界 `3/5/4·ONE^2` 与加 `HALF` 后不溢出 `i64`/`i128`、每步输出与状态经削波落在 `[-ONE, ONE]`/`i32` 界（任意系数与初态）、输出个数与任意输出有界、合法初态下最终状态有界、单位系数恒等、仅 `b0` 的首样本增益、零输入静音及逐块拼接（`biquadRun_append`）；未建模系数极点稳定性判据/频响、Rust 逐位精化或图级调度 | **无** |
| `GraphOnePole.onePoleStep` / `onePolePush` / `onePoleRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::onepole, Op::OnePole, Executor}` 的 `onepole_step` 与 `i32` 状态更新（`i32` 系数/样本/状态、`i128` 累加、削波） | 建模 `k ∈ [0, ONE]` 时凸组合累加器绝对值 ≤ `ONE^2`、加 `HALF` 后不溢出 `i64`、每步输出与状态经削波落在 `[-ONE, ONE]`/`i32` 界（任意系数与初态）、输出个数与任意输出有界、合法初态下最终状态有界、`k = ONE` 恒等、`k = 0` 保持、`x = y` 不动点、零输入静音、常值流不动点及逐块拼接（`onePoleRun_append`）；未建模时间常数/频响、Rust 逐位精化或图级调度 | **无** |
| `GraphMul.mulStep` / `mulRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::mul, Op::Mul, Executor}` 的 `mul_step` 与两路输入逐样本配对（`i32` 样本、`i128` 乘积、四舍五入右移 30、削波） | 建模 `a`/`b` 在 `[-ONE, ONE]` 时乘积绝对值 ≤ `ONE^2`、加 `HALF` 后不溢出 `i64`、每步输出经削波落在 `[-ONE, ONE]`/`i32` 界（任意输入）、交换律、任一侧乘 `ONE` 恒等、乘 `0` 归零、两边取负不变、四个边界值精确结果、等长配对输出个数保持、任意配对输出有界、首块等长时逐块拼接（`mulRun_append`）、交换输入流不改变输出（`mulRun_comm`）与全 `ONE`/全 `0` 右路流的化简；未建模两路输入长度不等的图级调度、Rust 逐位精化或图级调度 | **无** |
| `GraphSlew.slewStep` / `slewRaw` / `slewPush` / `slewRun`（`Int`、`Int × Int`、`List Int`） | `yue_graph::{ExecNode::slew, Op::Slew, Executor}` 的 `slew_step` 与 `i32` 状态更新（`i64` 步长/差值、`i32` 样本/状态、削波） | 建模未削波分支值在 `[-ONE, ONE]`（值域内且 `step ≥ 0`）、输出 `[-ONE, ONE]`/`i32` 界（任意输入）、`step = 0` 保持、`step ≥ 2·ONE` 恒等、`x = y` 不动点、零输入静音、单步变化量 `-step ≤ y' - y ≤ step`、输出介于旧状态与输入之间，以及 `slewRun` 输出个数保持、任意输出有界、初态有界下最终状态有界、`slewRun_append` 分块拼接、`step = 0` 常值流、`step ≥ 2·ONE` 恒等流、零输入流与常值流不动点；未建模步长越界拒绝路径、Rust 逐位精化或图级调度 | **无** |
| `GraphDcBlock.dcStep` / `dcRaw` / `dcPush` / `dcRun`（`Int`、`Int × Int`、`List Int`） | `yue_graph::{ExecNode::dcblock, Op::DcBlock, Executor}` 的 `dcblock_step` 与 `(x1, y1)` `i32` 状态更新（`i32` 系数/样本/状态、`i128` 累加、削波） | 建模累加器 `(x - x1) * ONE + r * y1` 绝对值不超过 `3·ONE²`、加 `HALF` 仍在 `i64` 范围、输出 `[-ONE, ONE]`/`i32` 界（任意系数与初态）、零初态首样本直通、`r = ONE` 且 `y1 = x1` 时恒等（零初态整条流恒等）、`r = 0` 饱和一阶差分、零输入静音、输出个数保持、任意输出有界、合法初态下最终状态两个分量有界、`dcRun_append` 分块拼接与 `r = 0` 常值输入稳态；未建模系数越界拒绝路径、Rust 逐位精化或图级调度 | **无** |
| `GraphClamp.clampLimit` / `clampRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::clamp, Op::Clamp, Executor}` 的 `clamp_step` 与无状态逐样本映射 | 建模 `0 ≤ l` 时输出恒在 `[-l, l]`、`l ≤ ONE` 时 `[-ONE, ONE]`/`i32` 界（任意输入）、`|x| ≤ l` 直通、`l ≤ x → l`、`x ≤ -l → -l`、零输入保持、`l = 0` 恒静音、`l = ONE` 退化为 `clip` 且值域内恒等、幂等、对称、单调、非负/非正保持，以及 `clampRun` 输出个数保持、任意输出有界、`clampRun_append` 分块拼接、幂等、`l = ONE` 恒等、`l = 0` 全零、零输入保持与全 ≥ `l`/全 ≤ `-l` 流常值化；未建模 `l` 越界拒绝路径、Rust 逐位精化或图级调度 | **无** |
| `GraphAbs.absVal` / `absRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::abs, Op::Abs, Executor}` 的 `abs_step` 与无状态逐样本映射 | 建模输出恒非负、值域内输入输出 `[0, ONE]`/`i32` 界、`absLe (absVal x) ONE ↔ absLe x ONE`、零输入保持、非负/非正语义、对称 `absVal (-x) = absVal x`、幂等、`x ≤ absVal x` 与 `-x ≤ absVal x`、非负区间单调，以及 `absRun` 输出个数保持、输出全非负、任意输出有界、`absRun_append` 分块拼接、幂等、对称输入流输出相同、零输入流保持、非负输入流恒等与常值流常值化；未建模 Rust 逐位精化或图级调度 | **无** |
| `GraphBias.biasAdd` / `biasRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::bias, Op::Bias, Executor}` 的 `bias_step` 与无状态逐样本映射 | 建模输出恒在 `[-ONE, ONE]`/`i32` 界、`bias = 0` 值域内恒等、零输入输出偏置、和不越界时等于 `x + bias`、上下满幅饱和、满幅端点精确结果、偏置与样本可交换、削波与偏置对样本/偏置单调不降、`bias = ONE` 对非负输入饱和与 `bias = -ONE` 对非正输入饱和，以及 `biasRun` 输出个数保持、任意输出有界、`biasRun_append` 分块拼接、`bias = 0` 恒等、零输入流输出全 `b` 与常值流常值化；未建模 `b` 越界拒绝路径、Rust 逐位精化或图级调度 | **无** |
| `GraphConst.constRun`（`Int`、`Nat`、`List Int`） | `yue_graph::{ExecNode::constant, Op::Const, Executor}` 的常量输出流（零输入、不占 `sources` 槽位） | 建模输出长度保持、所有输出等于 `c`、`|c| ≤ ONE` 时输出 `[-ONE, ONE]`/`i32` 界、空流/单步展开、等于 `n` 个 `c` 重复、非空、逐块拼接 `constRun_append`、`c = 0`/`ONE`/`-ONE` 特例、映射与单样本；未建模 `value` 越界拒绝路径、源槽位计数、延迟线、Rust 逐位精化或图级调度 | **无** |
| `GraphMinMax.minVal` / `maxVal` / `minRun` / `maxRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::min, ExecNode::max, Op::Min, Op::Max, Executor}` 的双输入逐样本选择与两路输入流配对 | 建模取小/取大的左右界、条件式选择、交换律、幂等、结合律、吸收律、值域内与 `ONE`/`-ONE` 化简、两输入有界时输出 `[-ONE, ONE]`/`i32` 界，以及 `minRun`/`maxRun` 的空流/单步展开/交换/幂等/等长配对输出个数保持/任意输出有界/等长前缀逐块拼接；未建模输入路数校验、延迟线、Rust 逐位精化或图级调度 | **无** |
| `GraphSquare.squareStep` / `squareRun`（`Int`、`List Int`） | `yue_graph::{ExecNode::square, Op::Square, Executor}` 的 `square_step` 与无状态逐样本映射 | 建模整数平方非负、平方加偏移非负、输出恒非负且 `[-ONE, ONE]`/`i32` 界、关于 0 对称、`0`/`±ONE`/`HALF` 精确结果、值域内平方不超过 `ONE²` 且平方加 `HALF` 仍在 `i64` 范围，以及 `squareRun` 输出个数保持、任意输出有界且非负、分块拼接、输入流取负不变与全零流保持；未建模输入路数校验、延迟线、Rust 逐位精化或图级调度 | **无** |
| `Auth.ctEqAux` / `verifyTag`（`List Nat`） | `yue_bank::{verify_hmac_sha256, ManifestSignature::verify}`（固定 32 字节 `u8` 标签） | 只建模固定长度字节序列的“是否相等”累加器语义；未建模 `u8` 位运算、HMAC-SHA256 计算、SHA-256 压缩函数、常数时间执行（编译器是否重排）与校验失败时的错误返回 | **无** |
| `Resample.phaseAt` / `centerAt` / `outCount` / `latencyOut`（`Nat`） | `yue_resample::Resampler` 与 `yue_graph` 的 FIR 边（`u32`/`u64`、Q31 `i32`、`i128` 累加、固定环形历史、Blackman-windowed sinc 系数、`pending` 输出队列） | 主工程只建模有理调度、延迟取整、点积位宽及分块与 flush；独立研究工程另证明窗系数与频响界、定宽构表、计数及环形状态模型到数学输出的等式。未形式化 Rust 源码、`pending` 队列、图侧消费和 PDC 精化 | **无源码精化** |
| `Frame.splitFuel` / `splitFrames` / `nextIndex`（`List α`、`Nat`） | `yue_codec::frame::{PcmFrameEncoder, PcmFrameDecoder}`（`Vec<u8>`、小端 `u8`/`u16`/`u32`、CRC32、`samples_per_channel` 上限） | 只建模固定容量分块拼接与 32 位序号回绕；未建模 `YFR1` 字节头与字段偏移、长度/配置/保留字节校验、CRC32 多项式与检错性质、`Vec` 追加与截断、错误时不改输出缓冲/不推进序号、trait 对象或后端编码器 | **无** |
| `FrameWire.parseYfr1` / `decodeYfr1` / `yfrField` / `yfrConfigOk` / `FrameWireError` / `YfrParsed`（`List Nat`、`Nat`、`Except`） | `yue_codec::frame::{parse_packet, PcmFrameDecoder::decode_into, PcmFrameEncoder::encode_into}`（`&[u8]`、`u8`/`u16`/`u32`、CRC32、`Vec`） | 只建模 YFR1 26 字节头的字段抽取（`fromLE`/`takeN`/`dropN`）、配置/载荷长度、总长度、抽象 CRC 与帧序号的短路优先级/成功前置条件；CRC32 可由 `Yue.Crc32.crc32Parts` 实例化；未建模 Rust 小端编码/切片/`Vec` 追加、`FrameEncoder`/`FrameDecoder` trait 实现或逐位精化 | **无** |
| `LossyDecode.imaPayloadBytes` / `decodeYla1` / `decodeYla1Ima` / `LossyDecoded` / `LossyDecodeError`（`List Nat`、`Nat`、`Except`） | `yue_codec::adapter::LossyDecoder::decode_into` 与 `ImaAdpcmBackend::{payload_bytes, decode_payload}`（`&[u8]`、`Vec`、`FrameError`） | 只建模 IMA 载荷字节数 `ceil(s/2)`、容器错误包装、序号优先于载荷长度、载荷长度优先于成功及成功前置条件；CRC32 可由 `Yue.Crc32.crc32Parts` 实例化，状态机无副作用另由 `Yue.FrameState` 建模；未建模 Rust 小端编码/切片/`Vec` 追加、后端 `decode_payload` 的预测器/`i16` 饱和/步长表、输出样本数检查或 trait 实现 | **无** |
| `Adpcm.packNibbles` / `unpackNibbles` / `nextStepIndex`（`List Nat`、`Nat`） | `yue_codec::adapter::{ImaAdpcmBackend, LossyEncoder, LossyDecoder}`（`Vec<u8>`、`i32` 预测器、`i16` 饱和、`YLA1` 头与 CRC32、错误阶段映射） | 只建模 nibble 打包往返与步长索引上下界；`Yue.AdpcmState` 另覆盖 89 项步长表界、增量上界、`i16` 饱和、预测器/索引不变量与任意 nibble 序列编解码保持；未建模 Rust 位级实现精化、音频量化误差/SNR、`Vec` 实现、`YLA1` 字节头、CRC32、错误预检无副作用、trait 适配器或 Opus 位流 | **无** |
| `Voice.activeCount` / `pickVictim` / `start` / `stop` / `revive` / `dropFirstState` / `dropOldestRetained` / `activeIds` / `writeActiveAux` / `activeIdsInto`（`Nat`、`List Voice`、`List Nat`） | `yue_voice::Pool::{start, stop, revive, evict_oldest_retained, active_ids, active_ids_into}`（`u32`/`u8`/`u64`、`Vec`、`&mut [u32]`） | 只建模容量上限、严格更低优先级抢占、最小键 victim、虚拟化、`stop`/`revive` 状态机语义、id 唯一/新鲜不变量、淘汰保留语音时的 `Stopped` 优先于 `Virtual` 顺序模型，以及 `active_ids_into` 的纯函数前缀写入/尾部保持/容量不足错误语义；未建模 `Vec` 分配/容量、整数宽度与 `next_id` 回绕、原地可变切片/别名、panic 边界或 Rust 实现精化 | **无** |
| `Wire.leBytesAux` / `beBytesAux` / `fromLE` / `fromBE` / `takeN` / `dropN` / `decodeFieldsLE` / `decodeFieldsBE` / `abiV1Widths` / `fieldOffsets` / `parseWireHeader` / `validateHeader` / `checkPacketLen` / `validatePacket`（`Nat`、`List Nat`、`List (Nat × Nat)`、`Except WireError ...`） | `yue_codec::lossy_wire::{encode_prefix, encode_header, read_header, check_packet_len, ...}`；`yue_conformance/tests/wire_fields.rs` 与 `phys_abi.rs` 的独立字节模型；`yue_phys::{ABI_OFFSET_*, ABI_FIELD_WIDTHS, decode_abi_impulse_v1}` | 只建模小端/大端数值往返、字符串接编解码、字段流精确长度判定（长度等于宽度和才成功）、`YLA1` 字段宽度 22/26、前缀/头部累计偏移、26 字节头部解析、`YLA1` 校验短路顺序与八种错误变体（含长度溢出/截断/尾随与 CRC 相等判定），以及 C1 64 字节布局的宽度/累计偏移/保留零判定；未建模 Rust `to_le_bytes` / `from_le_bytes` 逐位精化、切片边界与错误返回、`f32` 位模式与有限性、CRC32 多项式数值与检错性质、Rust `parse_packet` 的无副作用精化、`FrameError`/`PhysError` 实际构造、外部后端工厂或 `yue-phys` JSON 解析器/比较器 | **无** |

因此，README 里只说"1101 个定理"，不说"Rust 实现已被证明正确"。要让定理对 Rust 生效，还需要：

1. 把 `Q31` 的 `i32` 运算与 Lean `Int` 建立精化关系（可用 `Int` 的数学整数语义 + 范围前提）。
2. 对 `f32` 的 `round`/`clamp` 建立 IEEE-754 误差模型，或把边界函数改成整数实现再证。
3. 把 `mix`/`mix_into` 的整数列表模型与 Rust 实现做精化（`Yue.Acc` 已覆盖 64 路累加不溢出、出口输出界，以及校验/写入的纯函数模型；仍未建模 `Vec`/切片/`usize`/`u32`、排序分配或逐位实现精化）。
4. 把任意 `beat`/`tick` 时间模型与 Rust `i128`/`Wide256`/二分及 `u64` 截断路径做逐位精化（整数模型的任意拍/分拍互逆已由 `Yue.Time` 覆盖）。

前几项是 M1–M2 的证明任务，当前只在整数抽象层完成了其中一部分（`Yue.Graph`/`Yue.GraphTopo`/`Yue.GraphFir`/`Yue.GraphBiquad`/`Yue.GraphOnePole`/`Yue.GraphMul`/`Yue.GraphSlew`/`Yue.GraphDcBlock`/`Yue.GraphClamp`/`Yue.GraphAbs`/`Yue.GraphBias`/`Yue.GraphConst`/`Yue.GraphMinMax`/`Yue.GraphSquare`、`Yue.Resample`/`Yue.ResampleFir`/`Yue.CertCover`、`Yue.Time`、`Yue.Acc`、`Yue.Rle`、`Yue.Adpcm`/`Yue.AdpcmState` 等），与 Rust 实现之间的逐位精化仍未完成。

## 明确没有证明的部分

- Q31 的 `from_f32`（`round`/`NaN`/饱和）、`to_f32` 与 `i16` 移位映射的逐位精化；Rust `i32::saturating_add` 与 `i64` 乘积溢出路径（整数值域内的 `satAdd`、`gainQ`、满幅饱和、非结合性见证与单位/零增益已由 `Yue.Fixed` 覆盖；合法输入范围内单路增益商与 64 路累加器不溢出由 `Yue.Acc` 覆盖；`mix` 输出界与 `mix_into` 纯函数校验/写入语义也只有整数列表模型，不含 Rust `Vec`/切片/`usize`/`u32` 或逐位精化）。
- 连续时间声波、房间声学、麦克风/扬声器物理。
- 感知音质、掩蔽、响度、"好不好听"。
- 真实浮点 DSP 与硬件的端到端时序。
- FFT 的浮点误差界（Rust 侧只有 `ifft(fft(x))` 的容差测试）。
- Biquad 稳定判据与复极点位置的等价性（Rust 的 `is_stable` 是判据，不是定理）。
- RLE 的 Rust `i16` 双补码位模式、`xs.len() as u32` 截断、`Vec`/切片实现、`try_reserve_exact` 分配失败（`OutOfMemory`）与 `usize` 累加溢出、编码器与真实 `runs` 结果的逐位精化及压缩率（Lean 已证列表级 `expand (runs xs) = xs`、按任意正上限含 65535 的拆分保持展开，以及 `YRL1` 魔数/4 字节 count/4 字节记录/零游程/残尾/`count` 超上限或不一致拒绝的字节层往返与 `badMagic`/`badLength` 错误变体模型；字节层另由长游程边界、500 组随机往返与对抗性头部测试覆盖）。
- 帧容器的 Rust 小端读写、字节缓冲/trait 实现精化（Lean 已证列表级固定帧长分块往返与 32 位序号回绕，`Yue.FrameWire` 的头部布局/配置/载荷长度/总长度/CRC 短路优先级与序号匹配，`Yue.FrameConfig` 的 `validate` 边界与载荷上界，`Yue.FrameState` 的解码/编码/conceal 状态机与失败无副作用，以及 `Yue.Crc32` 的显式 IEEE CRC32 递推、标准向量、线性与单比特检错；CRC32 不是密码学完整性；仍无 Opus 位流、有损压缩或丢包补偿音质模型；Rust 侧由 `frame_wire.rs`、`frame_state.rs`、`frame_config.rs` 等性质测试锁定偏移、优先级与状态语义）。
- 有损适配容器 `YLA1` 的完整字节数组布局与 Rust 字节/切片实现精化（Lean 已证小端/大端字节表往返、字段串编解码、字段流精确长度判定、YLA1 前缀/头部累计偏移与 26 字节头部解析、magic → version → format → reserved → config → 长度 → CRC 的整数短路顺序与八种错误变体模型，`Yue.LossyDecode` 的 `YLA1` 解码容器错误→序号→IMA 载荷长度优先级、`ceil(sampleCount/2)` 边界与成功前置条件，`Yue.FrameState` 的解码/conceal/编码状态机与失败无副作用，以及 `Yue.Crc32` 的显式多项式递推与单比特检错；但不建模 Rust `parse_packet`/`decode_into` 的逐位精化）；IMA ADPCM 的量化失真/SNR 与 Rust 位级实现精化（`Yue.Adpcm` 证 nibble 打包往返与步长索引上下界，`Yue.AdpcmState` 证 89 项步长表界、`imaDelta ≤ 4*step`、`i16` 饱和、预测器/索引不变量与任意 nibble 序列编解码保持；仍不证音频失真或跨平台位流）；外部后端工厂实现；不实现也不证明任何 Opus 位流兼容性。
- PHYS-AUDIO C1 离线桥的 JSON 解析器、SHA-256 校验、浮点能量/法线合法性（含 `1e-6` 单位长度容差）、参考脉冲渲染与 WAV 相对误差/SNR 判据：只有 Rust 单元/一致性测试，没有 Lean 模型或精化证明；C1 64 字节结构体有整数布局模型（`Yue.Wire` 的 `abiV1Widths`/`fieldOffsets`/`abiV1_decode_encode`/`abiV1_encode_length`/`leBytesAux_eq_zero_iff`）与字节级错误优先级/成功前置条件模型（`Yue.AbiDecode`，浮点有限性/范围/法线单位长度为抽象布尔谓词），另有 Rust 偏移/拒绝分支性质测试（`phys_abi.rs`）；不建模 Rust `f32` 位模式解码、`1e-6` 容差、浮点舍入、切片边界或 `Vec` 实现。
- `Tempo::sample_at` 的 Rust 逐位实现精化（Lean 已把模型扩到任意 `beat`/`tick` 的 `Nat` 精确上取整、monotonic、ceil 上下界与 `u64` 截顶，并给出旧 `i128` 中间溢出见证；Rust 侧用 `i128` 快速路径加溢出时的 `Wide256` 精确二分修复并由 `time_exact.rs` 极端回归锁定，但不建模 `Wide256` 逐位实现或负数截断；任意 `beat`/`tick` 的整数反推关系已由 `Yue.Time` 覆盖为 `{bar, bar+1}` 并以边界充要条件区分）。
- 图执行器内存实现与跨速率逐样本精化（拓扑序存在性、可达无环、最长路径与汇点总延迟的整数模型已由 `Yue.GraphTopo` 覆盖，PDC 补齐与分块恒等式由 `Yue.Graph` 覆盖，`Fir` 节点点积界/历史长度/分块拼接已由 `Yue.GraphFir` 覆盖，`Biquad` 节点的累加器界/饱和输出与状态界/恒等与分块拼接已由 `Yue.GraphBiquad` 覆盖，`OnePole` 节点的凸组合界/饱和输出与状态界/恒等/保持/不动点与分块拼接已由 `Yue.GraphOnePole` 覆盖，`Mul` 节点的乘积界/输出界/交换律/恒等/零元/边界值/配对输出有界与分块拼接已由 `Yue.GraphMul` 覆盖，`Slew` 节点的分支值界/输出界/`step = 0` 保持/`step ≥ 2·ONE` 恒等/不动点/单步变化量界/输出介于两端/分块拼接与步长流语义已由 `Yue.GraphSlew` 覆盖，`DcBlock` 节点的累加器界/输出界/首样本直通/恒等/饱和一阶差分/分块拼接与常值流稳态已由 `Yue.GraphDcBlock` 覆盖，`Clamp` 节点的输出界/直通/上下限语义/恒等/静音/幂等/对称/单调与分块拼接已由 `Yue.GraphClamp` 覆盖，`Abs` 节点的输出非负/值域界/对称/幂等/单调与分块拼接已由 `Yue.GraphAbs` 覆盖，`Bias` 节点的输出界/恒等/零输入/饱和/交换/单调与分块拼接已由 `Yue.GraphBias` 覆盖，`Const` 常量源的输出流长度/常值性/有界/拼接已由 `Yue.GraphConst` 覆盖，`Min`/`Max` 选择节点的数值界/交换/幂等/结合/吸收律与两路流配对输出个数/有界/拼接已由 `Yue.GraphMinMax` 覆盖，`Square` 平方节点的非负/对称/边界值/数值界/输出个数/有界与分块拼接已由 `Yue.GraphSquare` 覆盖；Rust 侧有随机 DAG/DFS 最长路 oracle 对拍与分块一致性测试；仍不含延迟线、环形索引、`Biquad` 极点稳定性/频响、`OnePole` 时间常数/频响、`Mul`/`Slew`/`DcBlock`/`Clamp`/`Abs`/`Bias`/`Const`/`Min`/`Max`/`Square` 逐位精化、重采样与缓冲区实现）。
- 零阶保持重采样的频响、混叠与失真；多相 FIR 研究工程模型到真实 Rust 编译与执行的逐位精化、异常浮点行为、任意连续谱的混叠功率以及图执行器 `pending` 队列与 PDC 精化。不能把有限频带和有限谱的结论当作无限制的音质保证。
- 语音池 `Vec`/整数溢出、`next_id` 32 位回绕、原地可切片写入/别名与 Rust 精化（容量、抢占、虚拟化、`stop`/`revive` 状态机、id 不变量与 `active_ids_into` 纯函数前缀/尾部/错误语义已由 `Yue.Voice` 覆盖；Rust 侧另有 100 组 × 500 次随机操作、`BTreeMap` 预言机对拍，以及 60 组 × 300 次随机 `active_ids_into` 尾部保持与短缓冲不变性测试）。
- SHA-256 与 HMAC-SHA256 的密码学安全性（抗碰撞、PRF/不可伪造性）、Rust 实现与 FIPS 180-4 / RFC 2104 的逐位精化，以及常数时间执行（只有 NIST/RFC 4231 测试向量与流式对拍；Lean 只证比较函数返回值语义）。
- 本地 CAS 的文件系统布局、原子改名、`fsync` 与并发行为（只有单进程测试，没有形式模型）。
- 远端对象存储的 HTTP 报文解析、TCP 超时、响应体上限、Bearer 令牌、SHA-256 校验与后端冲突语义（Lean 只证 `casPull` 的键值存在性与不覆盖，不证网络实现或服务端行为）。

## 待证清单（按价值排序）

已完成：bar 边界时间互逆、任意 `beat`/`tick` 精确上取整/单调/ceil 上下界/`u64` 截顶、溢出见证及反推 `{bar, bar+1}` 边界充要关系见 `Yue.Time`（26 条），IMA 数值安全见 `Yue.AdpcmState`（21 条），图拓扑与最长延迟见 `Yue.GraphTopo`（23 条），`Fir` 节点整数流式模型见 `Yue.GraphFir`（16 条），`Biquad` 节点整数流式模型见 `Yue.GraphBiquad`（27 条），`OnePole` 节点整数流式模型见 `Yue.GraphOnePole`（24 条），`Mul` 节点整数配对模型见 `Yue.GraphMul`（25 条），`Slew` 节点整数流式模型见 `Yue.GraphSlew`（23 条），`DcBlock` 节点整数流式模型见 `Yue.GraphDcBlock`（26 条），`Clamp` 节点整数模型见 `Yue.GraphClamp`（26 条），`Abs` 节点整数模型见 `Yue.GraphAbs`（23 条），`Bias` 节点整数模型见 `Yue.GraphBias`（25 条），`Const` 常量源模型见 `Yue.GraphConst`（14 条），`Min`/`Max` 选择节点整数模型见 `Yue.GraphMinMax`（42 条），`Square` 平方节点整数模型见 `Yue.GraphSquare`（23 条），多相 FIR 数值界与调度见 `Yue.ResampleFir`（21 条），严格连续证书频带量化方向与规格覆盖见 `Yue.CertCover`（23 条），四个 `quantize_*` 的精确有理数模型与修正循环见 `Yue.CertQuantize`（21 条），列表级 RLE 往返、`YRL1` 字节层、65535 拆分与错误变体/拒绝顺序见 `Yue.Rle`（33 条），Q31 饱和加/增益整数模型见 `Yue.Fixed`（11 条），实际 `mix` 的增益未削波商、64 路 `i64` 累加器安全界、出口输出界与 `mix_into` 纯函数校验/写入模型见 `Yue.Acc`（37 条），语音池容量/抢占/虚拟化/`stop`/`revive` 状态机/id 不变量/淘汰顺序与 `active_ids_into` 纯函数写入语义见 `Yue.Voice`（92 条定理），HTTP 响应头字符安全边界见 `Yue.Http`（9 条），C ABI 错误码映射见 `Yue.Abi`（6 条），C1 64 字节 ABI 解码错误优先级与成功前置条件见 `Yue.AbiDecode`（23 条，浮点部分为抽象谓词），`YLA1` 解码容器错误→序号→IMA 载荷长度优先级、载荷公式边界与成功前置条件见 `Yue.LossyDecode`（41 条），显式 IEEE CRC32 递推/标准向量/线性/单比特检错及抽象 `crc` 桥接见 `Yue.Crc32`（29 条），YFR1/YLA1/编码器状态机与失败无副作用见 `Yue.FrameState`（25 条），`FrameConfig::validate` 边界与载荷上界见 `Yue.FrameConfig`（15 条）；与 Rust 的差异见上表。剩余：

1. `mix`/`mix_into` 的 Rust 实现精化（`Yue.Acc` 已覆盖 64 路累加不溢出、出口输出界，以及校验短路/错误不改写/成功逐槽写入的纯函数模型；仍未建模 `Vec`/切片/`usize`/`u32`、排序分配或逐位实现）。
2. 图执行器内存状态/逐位精化与零阶保持重采样的误差模型（PDC 补齐与分块恒等式由 `Yue.Graph` 覆盖，拓扑序存在性、无环可达、最长路径与总延迟由 `Yue.GraphTopo` 覆盖，`Fir` 节点的整数点积界/历史长度/分块拼接由 `Yue.GraphFir` 覆盖，`Biquad` 节点的累加器界/饱和输出与状态界/恒等与分块拼接由 `Yue.GraphBiquad` 覆盖，`OnePole` 节点的凸组合界/输出与状态界/恒等/保持/不动点与分块拼接由 `Yue.GraphOnePole` 覆盖，`Mul` 节点的乘积界/输出界/交换律/恒等/零元/边界值/配对输出有界与分块拼接由 `Yue.GraphMul` 覆盖，`Slew` 节点的分支值界/输出界/保持/恒等/不动点/变化量界/分块拼接与步长流语义由 `Yue.GraphSlew` 覆盖，`DcBlock` 节点的累加器界/输出界/首样本直通/恒等/饱和一阶差分/分块拼接与常值流稳态由 `Yue.GraphDcBlock` 覆盖，`Clamp` 节点的输出界/直通/上下限语义/恒等/静音/幂等/对称/单调与分块拼接由 `Yue.GraphClamp` 覆盖，`Abs` 节点的输出非负/值域界/对称/幂等/单调与分块拼接由 `Yue.GraphAbs` 覆盖，`Bias` 节点的输出界/恒等/零输入/饱和/交换/单调与分块拼接由 `Yue.GraphBias` 覆盖，`Const` 常量源的输出流长度/常值性/有界/拼接由 `Yue.GraphConst` 覆盖，`Min`/`Max` 选择节点的数值界/交换/幂等/结合/吸收律与两路流配对输出个数/有界/拼接由 `Yue.GraphMinMax` 覆盖，`Square` 平方节点的非负/对称/边界值/数值界/输出个数/有界与分块拼接由 `Yue.GraphSquare` 覆盖）；将独立 FIR 研究工程的生成器、定宽算术和环形模型与 Rust 源码及目标平台逐位连接。
3. `Tempo::sample_at` 的 Rust `Wide256`/二分与 `bar_of_sample` 任意 `beat`/`tick` 互逆精化（整数模型已有）。
4. 本地 CAS 的字节层布局与文件系统操作细化；远端对象存储的 HTTP 传输与校验实现细化（键值层已由 `Yue.Remote` 覆盖，响应头字符安全边界与三位状态码判定已由 `Yue.Http` 覆盖，但不含 UTF-8/完整头部解析）。
5. Rust 帧容器字节缓冲/trait 实现与逐位精化（CRC32 多项式/检错、`FrameConfig` 边界、状态机无副作用均已建模）。
6. 有损适配容器 `YLA1` 的完整字节数组与 Rust 实现精化；IMA ADPCM 的 Rust 位级实现与量化 SNR（nibble 打包与索引上下界由 `Yue.Adpcm` 覆盖，步长表界/增量界/`i16` 饱和/预测器与索引不变量/任意 nibble 序列状态保持由 `Yue.AdpcmState` 覆盖；小端数值往返、22/26 宽度算术、字段流精确长度判定、YLA1 前缀/头部累计偏移、26 字节头部解析及 magic → version → format → reserved → config → 长度 → CRC 校验顺序与八种错误变体模型已由 `Yue.Wire` 覆盖；解码容器错误→序号→IMA 载荷长度优先级、`ceil(s/2)` 边界与成功前置条件已由 `Yue.LossyDecode` 覆盖，Rust 侧由 `lossy_decode.rs` 2 个性质测试锁定）；C1 64 字节 ABI 的字段宽度/累计偏移/字段级编解码/保留零已由 `Yue.Wire` 覆盖，解码错误优先级与成功前置条件的整数模型已由 `Yue.AbiDecode` 覆盖，剩余的是 Rust `f32` 位模式解码、`1e-6` 法线容差与逐位精化。
7. 语音池 Rust 整数宽度/溢出模型精化与 `&mut [u32]` 原地写入精化（容量、抢占、虚拟化、`stop`/`revive` 状态机、id 不变量、`Stopped` 优先淘汰顺序与 `active_ids_into` 纯函数前缀/尾部/错误语义已由 `Yue.Voice` 覆盖）。

## 为什么主工程不用 Mathlib

- 目标之一是**零第三方依赖**；Mathlib 会把证明工程变成数百 MB 的依赖树。
- `proofs/` 下的定理只需要 `Int`/`List`/`String` 等基础引理，Lean core 足够。涉及实分析的 FIR 证明留在独立研究工程，不计入主工程定理数。
- 代价：`le_max_left`、`min_eq_right` 这类名字在 core 里不存在，`omega` 也不会自动展开 `ONE` 这样的定义；证明里用 `simp only [ONE]`、`by_cases`、`decide` 显式处理。这些坑写在 `proofs/README.md`，避免后来者重复踩。
