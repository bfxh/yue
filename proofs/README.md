# `yue` 的 Lean 4 证明工程

独立于 Rust 的 Lake 工程，只依赖 Lean 核心库（不依赖 Mathlib）。

```bash
cd proofs
lake build          # 首次会下载 Lean 4.37.1
```

当前 52 个模块、1101 个定理，全部通过，无 `sorry`、无自定义 `axiom`。

## 目录

```
proofs/
├── lakefile.lean       # package yue_proofs，autoImplicit = false
├── lean-toolchain      # leanprover/lean4:v4.37.1
├── Yue.lean            # 汇总导入
└── Yue/
    ├── Basic.lean      # ONE、absLe、clip、求和界
    ├── Fixed.lean      # Q31 饱和加边界/非结合性与 gainQ 单位元/零元/值域（11 条）
    ├── Acc.lean        # mix 实际 i64 累加器安全模型、输出界与 mix_into 校验/写入模型（34 条）
    ├── Mix.lean        # satAdd、busSum
    ├── State.lean      # 4 状态 × 3 命令
    ├── Doctor.lean     # 诊断扫描
    ├── Pack.lean       # 5 trits / byte、12×8×32×5 参数帧
    ├── Time.lean       # 小节边界样本号模型
    ├── Rle.lean        # 列表级游程往返、65535 拆分、YRL1 字节层往返与错误变体/拒绝顺序（33 条）
    ├── Bank.lean       # 本地 CAS 键值模型（不覆盖、幂等、无重复键）
    ├── Auth.lean       # 常数时间标签比较的整数模型（相等当且仅当序列相等）
    ├── Remote.lean     # 远端拉取键值模型（不覆盖、清单命中后本地存在）
    ├── Frame.lean      # 固定帧长分包往返与 32 位序号回绕
    ├── Adpcm.lean      # nibble 打包往返与 IMA 步长索引上下界
    ├── Wire.lean       # 小端/大端字节表往返、字段串串联编解码与精确长度判定、YLA1 22/26 宽度与偏移/头部解析、校验顺序与错误变体、固定字节偏移抽取与原始字节级优先级、C1 64 字节 ABI 布局与保留零（96 条）
    ├── Graph.lean      # PDC 补齐与多速率 ceil 分块恒等式
    ├── GraphFir.lean   # Op::Fir 节点整数流式点积、历史长度、输出界与分块拼接（16 条）
    ├── GraphBiquad.lean # Op::Biquad 节点 Q60 累加器界、饱和输出/状态界、恒等/增益/静音与分块拼接（27 条）
    ├── GraphOnePole.lean # Op::OnePole 节点凸组合界、饱和输出/状态界、恒等/保持/不动点与分块拼接（24 条）
    ├── GraphMul.lean   # Op::Mul 节点乘积界、饱和输出界、交换律、恒等/零元、边界值、配对输出有界与分块拼接（25 条）
    ├── GraphSlew.lean  # Op::Slew 节点分支值界、输出界、保持/恒等/不动点、变化量界、分块拼接与步长流语义（23 条）
    ├── GraphDcBlock.lean  # Op::DcBlock 节点累加器界、输出界、首样本直通、恒等、饱和一阶差分、分块拼接与常值流稳态（26 条）
    ├── GraphClamp.lean  # Op::Clamp 节点输出界、直通、上下限语义、恒等、静音、幂等、对称、单调与分块拼接（26 条）
    ├── GraphAbs.lean   # Op::Abs 节点输出非负、值域界、对称、幂等、单调、流式语义与分块拼接（23 条）
    ├── GraphBias.lean  # Op::Bias 节点输出界、恒等、零输入、饱和、交换、单调、流式语义与分块拼接（25 条）
    ├── GraphConst.lean # Op::Const 内部常量源输出流长度、常值性、有界、拼接与映射（14 条）
    ├── GraphMinMax.lean # Op::Min/Op::Max 节点数值界、交换/幂等/结合/吸收律、两路流配对输出有界与分块拼接（42 条）
    ├── GraphSquare.lean # Op::Square 节点非负、对称、边界值、数值界、输出个数、有界与分块拼接（23 条）
    ├── Resample.lean   # 多相重采样相位/中心调度、总输出数与 ceil 延迟取整代数
    ├── CertCover.lean  # 严格连续证书的频带量化方向与精确规格覆盖模型（23 条）
    ├── CertQuantize.lean # quantize_pass/pass_ceil/stop_floor/stop 精确有理数模型、修正循环与舍入方向（21 条）
    ├── CertSuggest.lean # 证书建议容差的二进向上取整与覆盖/最小性模型（20 条）
    ├── F64Upper.lean   # binary64 位解码/nextUp 与 upper_f64 最小覆盖选择模型（26 条）
    ├── F64Round.lean   # u32 有理数 IEEE-754 RNE 除法模型、IsRNE 与 upper_f64 端到端最小覆盖（45 条）
    ├── F64Cmp.lean     # cmp_nonneg_f64 整数位级比较模型与精确交叉相乘等价、checked_mul/前导零快捷分支（6 条）
    ├── CertPrune.lean  # 相位剪枝阈值、最小阈值、向下封闭证书谓词与对称行合并阈值剪枝（15 条）
    ├── CertSearch.lean # 阈值二分搜索整数模型、RippleOK/StopOK 布尔单调性与最小阈值搜索（10 条）
    ├── CertSlope.lean  # 斜率误差界分子、minimum_slope 下界与 required_slope 整数二分模型（17 条）
    ├── CertPhase.lean  # PreparedPower::ok、逐相检查、List.range 全相循环与三参数剪枝端到端（10 条）
    └── Voice.lean      # 语音池容量、严格更低优先级抢占、最小 victim、虚拟化、stop/revive 状态机、id 不变量与 active_ids_into 前缀写入/错误语义（76 条）
```

## 约定

- `autoImplicit := false`：所有变量必须显式声明，避免隐式参数漂移。
- 定理名用 snake_case，与 Rust 侧的测试名尽量对应。
- 不写 `sorry`；不写 `axiom`；`native_decide` 只用于封闭有限枚举（当前未使用）。
- 模型与实现的差异写在 `docs/proofs/THEOREMS.md`，不在代码注释里狡辩。

## 踩过的坑（Lean 4.36 core）

1. **没有 Mathlib 的引理名**：`le_max_left`、`max_le`、`min_eq_right`、`max_eq_right` 在 core 里不存在。`clip` 改成 if 链 + `split`，避免依赖 `min/max` 引理。
2. **`omega` 不展开定义**：`ONE` 是 `def`，`omega` 会把它当自由变量，证不动 `-ONE ≤ ONE`。需要用 `simp only [ONE]` 先把常量展开，再 `omega`。
3. **`decide` 适合闭式等式**：`clip (-ONE) = -ONE`、`clip ONE = ONE` 直接用 `by decide`，比展开 if 稳。
4. **结构体字面量需要类型**：`{ name := ..., state := ... }` 单独出现时 Lean 推不出类型，要写成 `({ ... } : Hop)` 或放在已知类型的列表/构造器里。
5. **`<;>` 没有两个分号的变体**：Lean 4 只有 `<;>`；多策略串联用 `<;>`。
6. **嵌套 `match` 的化简**：`diagnose` 里对 `rest` 再匹配 `[]` 会让 `simp` 需要 `List.cons_ne_nil`；用 `diagnoseAux` 把"空链"和"链首"分开，证明干净很多。
7. **良基递归展开**：`runs` 用 `termination_by xs.length`，证明里用 `simp only [runs]` 展开；`cases hsp : spanEq x xs` 之后目标是 `(m, rest).fst` 这类投影，直接 `simp only` 化简，不要再 `rw [hsp]`。加强归纳要对列表 `generalizing xs`，否则 `cases xs` 会把归纳假设特化掉。
8. **`unfold` 会展开所有同名调用**：证 `casPut_idempotent` 时，目标里嵌套了两次 `casPut`；`unfold casPut` 会把内层也展开，导致 `rw [hsome]` 找不到 `casLookup h (casPut h b s)`。用 `change (match casLookup h (casPut h b s) with ...) = ...` 只把最外层按定义展开，再 `rw` 即可。
9. **`simp` 报告未使用的参数**：`casLookup_put_ne` 的 `none` 分支里，`hc` 在 `cases` 后已不需要；`simp [casLookup, Ne.symm hne]` 即可（`if` 条件是 `h' = h`，需要 `Ne.symm` 把 `h' ≠ h` 转成 `¬ h' = h` 的匹配形式）。
10. **`maxList [x]` 需要 `change` 暴露空表**：`maxList` 的递归在 `[x]` 上仍留一层 `maxList []`，`unfold maxList maxAB` 后 `omega` 不一定看到 `maxList [] = 0`；先 `change maxAB x 0 = x` 再展开 `maxAB`。`blockLen_add` 里 `t + a + b` 与 `t + (a + b)` 也要先 `rw [h3] at h2 ⊢` 统一后再 `omega`。

11. **`Nat.div_add_mod` 的乘法顺序**：它给出 `up * (n*down/up) + (n*down)%up = n*down`，而 `center * up + phase` 需要先用 `rw [Nat.mul_comm up ((n * down) / up)] at h` 调整；`Nat.add_mul_mod_self_left` 直接匹配 `(x + up*down) % up = x % up`，`Nat.add_mul_div_left` 的除数是隐式参数，从 `n*down + up*down` 可直接推出 `/ up = ... + down`；`outCount_down_one` 里 `n + 1 - 1` 用 `omega` 改写后再 `Nat.div_one`。

12. **`ceil` 次可加性用 `Nat.div_le_iff_le_mul_add_pred`**：证 `ceilDivR (a+b) d ≤ ceilDivR a d + ceilDivR b d` 时，别直接展开 div 硬算；先由 `Nat.div_add_mod` 与 `Nat.mod_lt` 得到 `a ≤ d * ceilDivR a d`、`b ≤ d * ceilDivR b d`，再对目标应用 `(Nat.div_le_iff_le_mul_add_pred hd).2`，最后 `omega` 收尾。`outCount_latency_gap` 里 `len * up` 拆成 `(len-half)*up + half*up` 用 `rw [← Nat.add_mul, Nat.sub_add_cancel hlen]`。

13. **`if_pos`/`if_neg` 在 Lean 4.36 已弃用**：`simp only [ctEqAux, hif]` 里不要用 `if_pos`/`if_neg`；直接 `simp only [ctEqAux, heq, ↓reduceIte]`，或用 `eq_false` 把否定命题改写成 `False` 再化简。`omega` 也不会自动知道 `ctEqAux (acc+1) ... ≠ 0`，需要调用归纳假设取 `acc+1=0` 再收尾。

14. **`local` 是关键字，且 `List.Mem` 用构造子消去更稳**：变量名不能叫 `local`（`local notation` 等命令的起始关键字），证明里统一改叫 `loc`。对 `h ∈ x :: xs` 做分支时，直接 `cases hmem with | head => ... | tail _ h => ...` 比 `rcases hmem with hhead | htail` 更稳，避免分支假设名在后续 tactic 中不可见。

15. **归纳分支里的 `List.length_cons` 要同时改写假设和目标**：`splitFuel_flatten` 在 `cons x xs` 分支里，`hfuel` 化简后已把 `(x :: xs).length` 换成 `xs.length + 1`，但目标里的 `(x :: xs).length` 若不同时 `simp only [List.length_cons] at hfuel ⊢`，`omega` 会把它当成与 `xs.length` 无关的自由变量而失败。另外 `splitFuel` 的空表分支写成 `| _, [] => []`，可避免 `fuel + 1` 在未使用时报 linter 警告。

16. **双元素递归要用函数的 `.induct` 原则**：`packNibbles` 一次剥两个元素，普通 `induction xs` 的归纳假设只针对单个尾部（奇偶性刚好相反）用不上；改用 `induction xs using packNibbles.induct` 的 `case1 / case2 / case3` 三分支。`(a * 16 + b) / 16 = a` 与 `% 16 = b` 在 `b < 16` 下交给 `omega` 即可，不要硬找 `Nat.div` 引理。

17. **`Nat.div_lt_of_lt_mul` 期望 `m < n * k` 且除数是第一个因子**：证 `fromLE_leBytesAux_lt` 时 `Nat.pow_succ` 给出 `256 ^ n * 256`，直接传给 `Nat.div_lt_of_lt_mul` 会因参数顺序报类型不匹配；先用 `Nat.mul_comm` 改成 `256 * 256 ^ n` 再应用。末尾用 `Nat.div_add_mod x 256` 与 `omega` 收尾，避免手推乘除交换。

18. **多参数递归函数把结构递归放在第一个列表参数上**：`decodeFieldsLE` 若同时对两个列表参数做模式匹配，Lean 会为第二个参数生成带 `x = [] → False` 证明参数的 `brecOn` 等式，`simp [decodeFieldsLE]` 无法化简目标；改成只匹配第一个参数（`[]` / `w :: ws`），把空字节判断写成 `if bytes.isEmpty then some [] else none`，等式就干净了。另外 `simp only` 不会自动补 `List.length_nil`，`fromBE [b]` 这类式子直接 `simp [fromBE, fromLE, Nat.mul_comm, Nat.add_comm]` 更稳。
19. **`simp` 多余参数与未使用绑定会报 warning**：`simp [encodeFieldsLE, leBytesAux_length, ih, Nat.add_comm]` 里 `Nat.add_comm` 若没被用到会触发 `unusedSimpArgs`；证明可编译但会留警告。去掉多余参数、把未使用的假设参数整个删掉（而不是留作隐式）可保持 `lake build` 零警告。`fieldOffsets abiV1Widths = [...]` 这类闭式列表等式直接用 `by decide` 最稳。
20. **Bool 分支与列表成员分支的消去**：对 `b : Bool` 做 `by_cases h : b` 时，否定分支给的是 `¬ b = true`，直接 `simp [h]` 不会把 `if b then ...` 化掉；先证 `hf : b = false := by cases b <;> simp_all`，再 `simp [hf]`。`cases hw with | head => ...` 会自动把成员变量替换成表头元素，不要再写 `subst w`（会报 unknown identifier）。对列表做归纳而结论里带有被量化变量 `v` 时，要写 `induction vs generalizing v`，否则归纳假设被特化成原来的 `v`。
21. **`ite_eq_left`/`ite_eq_right` 与“复活最多加一”的前提**：Lean 4.36 的 `if_pos`/`if_neg` 已弃用，改写为 `ite_eq_left`/`ite_eq_right`；负分支要传 `¬ b = true` 的原始假设（`by_cases h : b = true` 的负分支），不要传 `b = false`，否则类型不匹配。`conv_rhs` 在当前 core 里不可用；证 `List.map f vs = vs` 先 `apply List.map_congr_left` 或对 `vs.map (fun x => x)` 用 `simpa`。`activeCount_revive_le_succ` 需要 `idsUnique` 前提：同一 id 多条虚拟语音时 `map reviveVoice` 可能一次复活多条；先分 `hasVirtualBool` 真假——真时用存在目标的精确 `+1` 定理，假时证明映射恒等，再用 `omega`。另外 `omega` 看不见 `(true, record).snd.voices` 的投影，先 `change` 成 `List.map ... pool.voices` 再交给 `omega`。

22. **`Option.isSome` 是 `Bool`，且 `cases hd : e` 会替换目标里的 `e`**：证 `decodeFieldsLE_isSome_iff` 时，命题要写成 `(...).isSome = true ↔ ...`，不能写成 `(...).isSome ↔ ...`。执行 `cases hd : decodeFieldsLE ws rest` 后目标已被替换，不要把 `hd` 再传给 `simp`（会报 unused）；分支假设里的 `(w :: ws).sum` 也不会自动化简，先把结论写成 `w + ws.sum`（`omega` 可直接从 `bytes.length = w + rest.length` 推出）再用 `simpa [List.sum_cons]`。另外 `split at h` 对 `if bytes.isEmpty then some [] else none` 得到 `bytes.isEmpty = true` 时不会自动给出 `bytes = []`，直接对 `bytes` 做 `cases` 更省事。

23. **短路校验用嵌套 `match` 比 `runChecks` 列表更稳**：先用 `runChecks : List (WireHeader → Option WireError) → WireHeader → Option WireError` 递归短路，`unfold` 后 `simp [hv]` 容易只展开一层、留下未化简的 `runChecks [...] h`，并产生 `unusedSimpArgs` 警告；改成 `validateHeader` 内显式五层 `match`，优先级定理一条 `simp [validateHeader, checkMagic, ..., hm, hv]` 就能通过。另一个坑是 `validatePacket` 的 `match validateHeader ... with` 不能直接 `rw [validateHeader_none_iff]`（`rw` 不重写 match 的判别项）；正向证明应 `cases hh : validateHeader ... with`，再用 `(validateHeader_none_iff ...).mp hh` 还原字段条件。

24. **纯函数写入模型用 `List.take`/`List.drop` 规格最干净**：证 `active_ids_into` 时不要用下标/修改函数硬写缓冲区；定义递归 `writeActiveAux : List Voice → List Nat → Option (Nat × List Nat)`，只消费活跃语音对应的缓冲区头元素，成功规格写成“长度不变 + `out.take n = activeIds vs` + `out.drop n = buf.drop n`”，`simp` 会直接用 `List.take_succ_cons`/`List.drop_succ_cons`。`Except` 的错误分支用 `by_cases h : buf.length < activeCount vs` + `activeIdsInto_ok_exists_iff` 消去不可达的 `none` 分支。注意 `omega` 对 `bs.length + 1 < 1 + activeCount rest` 比 `Nat.succ_lt_succ` 稳（后者要求两边都是 `.succ` 形式）。

25. **`omega` 看不见 `ONE` 的正性，Int 除法用 `Int.add_mul_ediv_right`**：`ONE` 是 `def` 不是字面量，`omega` 不会自动知道 `0 < ONE`；凡是要在 `satAdd_eq_one_of_ge` 里由 `ONE ≤ a + b` 推出 `¬ a + b < -ONE`，先放 `have hpos : (0 : Int) < ONE := one_pos`，或 `unfold ONE` 展开成数字。满幅分支不要硬 `simp` 展开成嵌套 `if`，得到 `x = ONE` / `x = -ONE` 后直接 `rw` 再加 `clip_one` / `clip_neg_one` 最稳。`Int` 的 `/` 是向下取整；证 `((a * ONE + HALF) / ONE = a)` 时先把分子改成 `HALF + a * ONE`，用 `Int.add_mul_ediv_right HALF a hONE_ne_zero` 拆成 `HALF / ONE + a`，再用 `decide` 化掉 `HALF / ONE = 0`，避免自己找 `Int.ediv` 的整除引理。

26. **乘法区间界用 `Int.mul_le_mul_of_nonpos_left/right` 分符号讨论，`Nat` 提升用 `Int.natCast_add`**：证 `absLe_mul` 时不能直接让 `omega` 猜 `a*b` 的界，先按 `0 ≤ b` / `b ≤ 0` 分支，用 `Int.mul_le_mul_of_nonneg_right`、`Int.mul_le_mul_of_nonpos_left/right` 一步步放缩，最后用 `Int.neg_mul`/`Int.mul_neg` 对齐符号；`Int` 的除法界用 `Int.le_ediv_iff_mul_le` 与 `Int.ediv_le_iff_le_mul`（配合 `one_pos`）。`List.length_cons` 转成 `Int` 时不能写 `Nat.cast_add`（core 里没有），用 `show ... ((xs.length + 1 : Nat) : Int) * ONE` 再 `rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]`。另外 `absLe_mul` 不需要 `0 ≤ B` 的假设，留着会报 `unusedVariables` 警告，直接删掉参数。


27. **自定义谓词做 `decide` 要先展开成可判定表达式；`decide_eq_true_eq` 不是 `Iff`**：`absLe` 是自定义 `def`，直接 `decide (absLe x b)` 找不到 `Decidable` 实例，写成 `decide (-b ≤ x ∧ x ≤ b)`；把布尔等式转成命题等价用 `decide_eq_true_iff`（`decide_eq_true_eq` 是命题等式，`exact` 到 `↔` 目标会卡在类型类）。`by_cases h : b = true` 的负分支不要用 `cases b <;> simp_all` 硬猜，直接 `cases h' : b`，`true` 分支用 `absurd h' h` 得到 `b = false`；`List.getElem? = some x` 的成员证明用 `List.mem_of_getElem?`。校验/写入类证明先按布尔条件三分支（`prevOk`/`absLeB`/`samplesOk`），每个分支用对应的 `validateFrom_*` 等式重写，避免 `simp` 把 `¬ b = true` 留成难消的条件。

28. **没有 Mathlib 时强归纳用 `Nat.strongRecOn`；`splitRun` 的良基证明要显式给出步长正性**：`Nat.strong_induction_on` 在 core 里不存在，写 `induction n using Nat.strongRecOn with | ind n ih =>`。对 `splitRun` 证明展开保持时，`let k` 在证明里不等于展开后的 `Nat.min`；不要用 `simp only [if_neg]`（已弃用且不化简 `let`），用 `rw [ite_eq_right hnot]` 后直接把 `Nat.min (n+1) limit` 写进 `ih` 的参数，并先用 `Nat.lt_min.mpr` + `omega` 证明调用下降。`List.replicate` 的加法拼接引理 core 里也没有，自己用 `List.replicate_succ` 证 `replicate_add_eq`，且 `rw` 时注意方向：`rw [replicate_add_eq a b x, hsum]` 只重写左侧 append，反向 `←` 会先把右侧 `replicate (n+1)` 拆开导致目标变形。字节层解 `leBytesAux` 时要 `simp only [leBytesAux]` 让它完整展开成四个 cons 再交给 `decodeYrl1`，只 `rw [leBytesAux]` 一次会留下一层 `leBytesAux 0`。

29. **`Except` 的 `match` 与 `if` 分支要显式消去**：`decodeYrl1E` 返回 `Except` 时，直接 `rw [hrec]` 只会把目标里的 `decodeRecordsE ...` 换成 `Except.ok rs`，不会化简外层 `match`；用 `simp only [hrec]` 让它归约。`let count` 的字节层证明先用 `simp only [decodeYrl1E, hcnt4]` 把 `fromLE [...]` 换成已证的值，再用 `ite_eq_left`/`ite_eq_right` 显式走真/假分支（`simp` 有时会把条件留成蕴含目标）。`fromLE [0,0]` 要 `simp [decodeRecordsE, fromLE]` 才会化为 0；`decodeRecordsE_recordsBytes` 里 `hrun` 改写后 `if` 条件是 `r.1 = 0`，用 `omega` 加 `hrpos` 证明非零即可。

## 加新定理的流程

1. 先在 `docs/proofs/THEOREMS.md` 写清命题、模型、与 Rust 实现的差异。
2. 在对应模块加定义与定理，`lake build` 通过。
3. 在 Rust 侧加对应测试（或说明为何不可测）。
4. CI 的 `proofs.yml` 会跑 `lake build`，并 grep `sorry`/`axiom`。

## 不做什么

- 不把 Rust 代码翻译成 Lean 再证（成本高、收益低）。
- 不证明浮点误差界（当前没有可信的误差模型）。
- 不证明感知/声学（没有形式化模型）。
