import Yue.Fixed
import Yue.Acc
import Yue.GraphOnePole

/-!
图执行器 `Op::DcBlock` 节点的整数流式模型。

`dcStep` 对应 Rust `dcblock_step`：单输入隔直高通（DC blocker）
`y[n] = sat(((x[n] - x[n-1]) * ONE + r * y[n-1] + HALF) >> 30)`，`r ∈ [0, ONE]`；
`dcPush` 携带 `(x1, y1)` 两个状态，`dcRun` 线程化状态并收集输出
（对应跨块连续调用 `process_block`）。

覆盖：
1. 数值安全：`r ∈ [0, ONE]`、样本与状态在 `[-ONE, ONE]` 时，累加器
   `(x - x1) * ONE + r * y1` 的绝对值不超过 `3 * ONE^2`，加四舍五入偏移后仍在 `i64`
   范围内；输出恒在 `[-ONE, ONE]` 与 `i32` 范围（削波后转 `i32`）。
2. 有界性：每一步的输出与新的 `y` 状态都因削波落在 `[-ONE, ONE]`；任意输入流的
   全部输出有界，合法初态下最终状态两个分量有界，输出个数等于输入个数。
3. 语义：`r = ONE` 且 `y1 = x1` 时在值域内是恒等直通（零初态整条流输出等于输入）；
   零初态首样本直通；`r = 0` 时是饱和一阶差分，常值输入首样本直通、其后归零
   （从第三样本起进入稳态）；全零输入与零状态保持静音；逐块处理可拼接
   （`dcRun_append`）。
-/

namespace Yue

section GraphDcBlock

/-- 隔直高通的未削波累加器：`(x - x1) * ONE + r * y1`。 -/
def dcRaw (r x x1 y1 : Int) : Int :=
  (x - x1) * ONE + r * y1

/-- 单步输出：`clip ((dcRaw r x x1 y1 + HALF) / ONE)`，对应 Rust `dcblock_step`。 -/
def dcStep (r x x1 y1 : Int) : Int :=
  clip ((dcRaw r x x1 y1 + HALF) / ONE)

/-- 输出恒在 `[-ONE, ONE]`（对任意系数、输入与旧状态，无需值域假设）。 -/
theorem dcStep_bounds (r x x1 y1 : Int) : absLe (dcStep r x x1 y1) ONE :=
  clip_bounds _

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem dcStep_fits_i32 (r x x1 y1 : Int) :
    -(2 ^ 31 : Int) ≤ dcStep r x x1 y1 ∧
      dcStep r x x1 y1 ≤ (2 ^ 31 : Int) - 1 := by
  have h := dcStep_bounds r x x1 y1
  unfold absLe at h
  unfold ONE at h
  omega

/-- `0 ≤ r ≤ ONE`、`x`/`x1`/`y1` 在 `[-ONE, ONE]` 时，累加器
`(x - x1) * ONE + r * y1` 的绝对值不超过 `3 * ONE^2`。 -/
theorem dcAcc_absLe {r x x1 y1 : Int}
    (hr0 : 0 ≤ r) (hr1 : r ≤ ONE) (hx : absLe x ONE) (hx1 : absLe x1 ONE)
    (hy1 : absLe y1 ONE) :
    absLe (dcRaw r x x1 y1) (3 * (ONE * ONE)) := by
  have hONE0 : (0 : Int) ≤ ONE := by unfold ONE; decide
  have hd1 : -(2 * ONE) ≤ x - x1 := by
    unfold absLe at hx hx1
    omega
  have hd2 : x - x1 ≤ 2 * ONE := by
    unfold absLe at hx hx1
    omega
  have hm1 : -(2 * (ONE * ONE)) ≤ (x - x1) * ONE := by
    have h := Int.mul_le_mul_of_nonneg_right hd1 hONE0
    have he : -(2 * ONE) * ONE = -(2 * (ONE * ONE)) := by
      rw [Int.neg_mul, Int.mul_assoc 2 ONE ONE]
    rwa [he] at h
  have hm2 : (x - x1) * ONE ≤ 2 * (ONE * ONE) := by
    have h := Int.mul_le_mul_of_nonneg_right hd2 hONE0
    have he : (2 * ONE) * ONE = 2 * (ONE * ONE) := Int.mul_assoc 2 ONE ONE
    rwa [he] at h
  have hp1 : -(ONE * ONE) ≤ r * y1 := by
    have h1 : r * (-ONE) ≤ r * y1 :=
      Int.mul_le_mul_of_nonneg_left hy1.1 hr0
    have h2 : r * (-ONE) = -(r * ONE) := by rw [Int.mul_neg]
    have h3 : r * ONE ≤ ONE * ONE :=
      Int.mul_le_mul_of_nonneg_right hr1 hONE0
    omega
  have hp2 : r * y1 ≤ ONE * ONE := by
    have h1 : r * y1 ≤ r * ONE :=
      Int.mul_le_mul_of_nonneg_left hy1.2 hr0
    have h2 : r * ONE ≤ ONE * ONE :=
      Int.mul_le_mul_of_nonneg_right hr1 hONE0
    omega
  unfold absLe at hm1 hm2 hp1 hp2 ⊢
  unfold dcRaw
  constructor <;> omega

/-- 任意满足 `|acc| ≤ 3 * ONE^2` 的累加器加上四舍五入偏移后仍落在 `i64` 范围内
（`3·2^60 + 2^29 < 2^63`）。 -/
theorem dcAcc_add_half_fits_i64 (acc : Int) (h : absLe acc (3 * (ONE * ONE))) :
    -(2 ^ 63 : Int) ≤ acc + HALF ∧ acc + HALF ≤ (2 ^ 63 : Int) - 1 := by
  unfold absLe at h
  have hmax : 3 * (ONE * ONE) + HALF ≤ 2 ^ 63 - 1 := by
    unfold ONE HALF
    decide
  have hhalf : (0 : Int) ≤ HALF := by unfold HALF; decide
  omega

/-- Rust `dcblock_step` 的纯函数模型：给定系数 `r`、旧状态 `(x1, y1)` 与输入 `x`，
返回 `(输出, 新状态)`；新状态为 `(x, 输出)`。 -/
def dcPush (r : Int) (st : Int × Int) (x : Int) : Int × (Int × Int) :=
  let y' := dcStep r x st.1 st.2
  (y', (x, y'))

/-- 每一步的输出都因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem dcPush_out_absLe (r : Int) (st : Int × Int) (x : Int) :
    absLe (dcPush r st x).1 ONE := by
  unfold dcPush
  dsimp only
  exact dcStep_bounds r x st.1 st.2

/-- 新状态的 `y` 分量因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem dcPush_state_y_absLe (r : Int) (st : Int × Int) (x : Int) :
    absLe (dcPush r st x).2.2 ONE := by
  unfold dcPush
  dsimp only
  exact dcStep_bounds r x st.1 st.2

/-- 全零输入与零状态保持静音（对任意系数成立）。 -/
theorem dcPush_silence (r : Int) : dcPush r (0, 0) 0 = (0, (0, 0)) := by
  unfold dcPush dcStep dcRaw
  dsimp only
  have h0 : (0 - 0) * ONE + r * 0 + HALF = HALF := by
    rw [Int.sub_self, Int.zero_mul, Int.mul_zero]
    omega
  rw [h0]
  have hdiv : HALF / ONE = 0 := by unfold HALF ONE; decide
  have hc : clip 0 = 0 := by decide
  rw [hdiv, hc]

/-- 零初态下首样本直通（输出为 `clip x`，状态变为 `(x, clip x)`）。 -/
theorem dcStep_zero_state (r x : Int) : dcStep r x 0 0 = clip x := by
  unfold dcStep dcRaw
  have h : (x - 0) * ONE + r * 0 + HALF = x * ONE + HALF := by
    rw [Int.sub_zero, Int.mul_zero]
    omega
  rw [h, Int.mul_comm x ONE, one_mul_add_half_div x]

/-- `r = ONE` 且 `y1 = x1` 时在值域内是恒等：`dcStep` 输出 `x`。 -/
theorem dcStep_identity_one {x x1 y1 : Int} (hx : absLe x ONE) (hxy : y1 = x1) :
    dcStep ONE x x1 y1 = x := by
  unfold dcStep dcRaw
  rw [hxy]
  have h1 : (x - x1) * ONE = x * ONE - x1 * ONE := Int.sub_mul x x1 ONE
  have h2 : ONE * x1 = x1 * ONE := Int.mul_comm ONE x1
  have h : (x - x1) * ONE + ONE * x1 + HALF = x * ONE + HALF := by
    rw [h1, h2]
    omega
  rw [h, Int.mul_comm x ONE, one_mul_add_half_div x]
  exact clip_eq_self_of_absLe hx

/-- `r = ONE` 且 `y1 = x1` 时：值域内输入得到 `(x, (x, x))`。 -/
theorem dcPush_identity {x x1 y1 : Int} (hx : absLe x ONE) (hxy : y1 = x1) :
    dcPush ONE (x1, y1) x = (x, (x, x)) := by
  unfold dcPush
  dsimp only
  rw [dcStep_identity_one hx hxy]

/-- `r = 0` 时是饱和一阶差分：`dcStep 0 x x1 y1 = clip (x - x1)`。 -/
theorem dcStep_zero_coef (x x1 y1 : Int) :
    dcStep 0 x x1 y1 = clip (x - x1) := by
  unfold dcStep dcRaw
  have h : (x - x1) * ONE + 0 * y1 + HALF = (x - x1) * ONE + HALF := by
    rw [Int.zero_mul, Int.add_zero]
  rw [h, Int.mul_comm (x - x1) ONE, one_mul_add_half_div (x - x1)]

/-- 按顺序处理整个输入流，线程化 `(x1, y1)` 状态；对应跨块连续调用 `process_block`。 -/
def dcRun (r : Int) (st : Int × Int) (xs : List Int) : List Int × (Int × Int) :=
  match xs with
  | [] => ([], st)
  | x :: rest =>
    let step := dcPush r st x
    let tail := dcRun r step.2 rest
    (step.1 :: tail.1, tail.2)

/-- 空输入不产生输出，也不改变状态。 -/
theorem dcRun_nil (r : Int) (st : Int × Int) :
    dcRun r st [] = ([], st) := rfl

/-- 单步展开 `dcRun`。 -/
theorem dcRun_cons (r : Int) (st : Int × Int) (x : Int) (rest : List Int) :
    dcRun r st (x :: rest) =
      let step := dcPush r st x
      let tail := dcRun r step.2 rest
      (step.1 :: tail.1, tail.2) := rfl

/-- 处理 `xs` 后的输出个数恰好等于输入个数（含空输入）。 -/
theorem dcRun_outputs_length (r : Int) (xs : List Int) :
    ∀ st : Int × Int, (dcRun r st xs).1.length = xs.length := by
  induction xs with
  | nil =>
    intro st
    rfl
  | cons x rest ih =>
    intro st
    unfold dcRun
    simp only [List.length_cons]
    rw [ih (dcPush r st x).2]

/-- 零初态下首样本直通：第一个输出等于输入，其后状态为 `(x, x)`。 -/
theorem dcRun_cons_zero (r x : Int) (rest : List Int) (hx : absLe x ONE) :
    dcRun r (0, 0) (x :: rest) =
      (x :: (dcRun r (x, x) rest).1, (dcRun r (x, x) rest).2) := by
  rw [dcRun_cons]
  dsimp only
  have hstep : dcPush r (0, 0) x = (x, (x, x)) := by
    unfold dcPush
    dsimp only
    rw [dcStep_zero_state, clip_eq_self_of_absLe hx]
  rw [hstep]

/-- 处理任意输入流后的所有输出样本都在 `[-ONE, ONE]`。 -/
theorem dcRun_outputs_bounded (r : Int) (xs : List Int) :
    ∀ st : Int × Int, ∀ out ∈ (dcRun r st xs).1, absLe out ONE := by
  induction xs with
  | nil =>
    intro st out hout
    rw [dcRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro st out hout
    unfold dcRun at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact dcPush_out_absLe r st x
    | inr h =>
      exact ih (dcPush r st x).2 out h

/-- 初态 `y1` 在 `[-ONE, ONE]` 时，处理任意输入流后的最终 `y` 状态仍在 `[-ONE, ONE]`。 -/
theorem dcRun_state_y_bounded (r : Int) (xs : List Int) :
    ∀ st : Int × Int, absLe st.2 ONE → absLe (dcRun r st xs).2.2 ONE := by
  induction xs with
  | nil =>
    intro st hy
    exact hy
  | cons x rest ih =>
    intro st hy
    unfold dcRun
    dsimp only
    exact ih (dcPush r st x).2 (dcPush_state_y_absLe r st x)

/-- 初态 `(x1, y1)` 与输入都在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态两个分量
都仍在 `[-ONE, ONE]`。 -/
theorem dcRun_state_bounded (r : Int) (xs : List Int) :
    ∀ st : Int × Int,
      absLe st.1 ONE →
      absLe st.2 ONE →
      (∀ x ∈ xs, absLe x ONE) →
      absLe (dcRun r st xs).2.1 ONE ∧ absLe (dcRun r st xs).2.2 ONE := by
  induction xs with
  | nil =>
    intro st hx1 hy1 _
    exact ⟨hx1, hy1⟩
  | cons x rest ih =>
    intro st hx1 hy1 hxs
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    unfold dcRun
    dsimp only
    have hx1' : absLe (dcPush r st x).2.1 ONE := by
      unfold dcPush
      dsimp only
      exact hx
    exact ih (dcPush r st x).2 hx1' (dcPush_state_y_absLe r st x) hrest

/-- 分块处理可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys`。 -/
theorem dcRun_append (r : Int) (xs ys : List Int) (st : Int × Int) :
    dcRun r st (xs ++ ys) =
      let first := dcRun r st xs
      let second := dcRun r first.2 ys
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing st with
  | nil =>
    simp only [List.nil_append, dcRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, dcRun_cons]
    rw [dcRun_cons]
    have hrec := ih (dcPush r st x).2
    simp only
    rw [hrec]
    rw [List.cons_append]

/-- `r = ONE`：只要初态满足 `y1 = x1`，值域内输入流的输出恒等于输入。 -/
theorem dcRun_identity_aux (xs : List Int) :
    ∀ (x1 y1 : Int), y1 = x1 → (∀ x ∈ xs, absLe x ONE) →
      (dcRun ONE (x1, y1) xs).1 = xs := by
  induction xs with
  | nil =>
    intro x1 y1 _ _
    rfl
  | cons x rest ih =>
    intro x1 y1 hxy hxs
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [dcRun_cons]
    dsimp only
    have hstep : dcPush ONE (x1, y1) x = (x, (x, x)) := by
      unfold dcPush
      dsimp only
      rw [dcStep_identity_one hx hxy]
    rw [hstep]
    dsimp only
    rw [ih x x rfl hrest]

/-- `r = ONE`：零初态下值域内输入流的输出恒等于输入。 -/
theorem dcRun_identity (xs : List Int) (hxs : ∀ x ∈ xs, absLe x ONE) :
    (dcRun ONE (0, 0) xs).1 = xs :=
  dcRun_identity_aux xs 0 0 rfl hxs

/-- 任意系数下，长为 `n` 的零输入流从零状态得到的仍是全零输出与零状态。 -/
theorem dcRun_silence (r : Int) (n : Nat) :
    dcRun r (0, 0) (List.replicate n 0) = (List.replicate n 0, (0, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, dcRun_cons, dcPush_silence]
    simp only [ih]

/-- `r = 0` 时，连续两个相同输入（任意旧状态）输出 0，新状态为 `(x1, 0)`。 -/
theorem dcPush_zero_coef_equal (x1 y1 : Int) :
    dcPush 0 (x1, y1) x1 = (0, (x1, 0)) := by
  unfold dcPush
  dsimp only
  rw [dcStep_zero_coef, Int.sub_self]
  have h0 : clip 0 = 0 := by decide
  rw [h0]

/-- `r = 0` 时，状态 `(c, 0)` 在常值流 `c` 下是稳态：输出全 0、状态保持 `(c, 0)`。 -/
theorem dcRun_zero_coef_steady (c : Int) (n : Nat) :
    dcRun 0 (c, 0) (List.replicate n c) = (List.replicate n 0, (c, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, dcRun_cons]
    dsimp only
    have hstep : dcPush 0 (c, 0) c = (0, (c, 0)) := by
      unfold dcPush
      dsimp only
      rw [dcStep_zero_coef, Int.sub_self]
      have h0 : clip 0 = 0 := by decide
      rw [h0]
    rw [hstep]
    dsimp only
    rw [ih]
    dsimp only
    rw [List.replicate_succ]

/-- `r = 0` 时，状态 `(c, c)` 在至少一个常值 `c` 后进入稳态 `(c, 0)`。 -/
theorem dcRun_zero_coef_from_c (c : Int) (n : Nat) :
    dcRun 0 (c, c) (List.replicate (n + 1) c) =
      (List.replicate (n + 1) 0, (c, 0)) := by
  rw [List.replicate_succ, dcRun_cons]
  dsimp only
  have hstep : dcPush 0 (c, c) c = (0, (c, 0)) :=
    dcPush_zero_coef_equal c c
  rw [hstep]
  dsimp only
  rw [dcRun_zero_coef_steady c n]
  dsimp only
  rw [List.replicate_succ]

/-- `r = 0` 时，常值输入 `c` 从零初态出发：首样本直通为 `c`，其后全为 0
（`n` 为除首样本与第二个样本之外的额外样本个数）。 -/
theorem dcRun_zero_coef_const (c : Int) (hc : absLe c ONE) (n : Nat) :
    dcRun 0 (0, 0) (List.replicate (n + 2) c) =
      (c :: 0 :: List.replicate n 0, (c, 0)) := by
  rw [List.replicate_succ, dcRun_cons]
  dsimp only
  have hfirst : dcPush 0 (0, 0) c = (c, (c, c)) := by
    unfold dcPush
    dsimp only
    rw [dcStep_zero_state, clip_eq_self_of_absLe hc]
  rw [hfirst]
  dsimp only
  rw [dcRun_zero_coef_from_c c n]
  rw [List.replicate_succ]

end GraphDcBlock

end Yue