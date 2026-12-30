import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Slew` 节点的整数流式模型。

`slewStep` 对应 Rust `slew_step`：单输入压摆率限制（slew limiter）
`y' = y + step` / `y - step` / `x`（朝输入移动至多 `step`，`step ∈ [0, 2·ONE]`），
最后削波到 `[-ONE, ONE]`；`slewRun` 线程化输出状态（对应跨块连续调用 `process_block`）。

覆盖：
1. 数值安全：输出恒在 `[-ONE, ONE]` 与 `i32` 范围（对任意输入）；输入/状态在
   `[-ONE, ONE]` 且 `step ≥ 0` 时原始分支值已在该范围内（削波不变）。
2. 有界性与步长：每步输出相对上一输出变化不超过 `step`；输出介于旧状态与输入之间；
   任意输入流的全部输出有界、合法初态下最终状态有界、输出个数等于输入个数。
3. 语义：`step = 0` 在值域内保持上一输出；`step ≥ 2·ONE` 在值域内是恒等直通；
   `x = y` 是不动点；零输入保持静音；常值流从同值状态出发不动；逐块可拼接
   （`slewRun_append`）。
-/

namespace Yue

section GraphSlew

/-- 压摆率限制的未削波分支结果：朝输入移动至多 `step`。 -/
def slewRaw (step x y : Int) : Int :=
  if x - y > step then y + step
  else if x - y < -step then y - step
  else x

/-- 单步输出：`clip (slewRaw step x y)`，对应 Rust `slew_step`。 -/
def slewStep (step x y : Int) : Int :=
  clip (slewRaw step x y)

/-- 输出恒在 `[-ONE, ONE]`（对任意步长与输入，无需值域假设）。 -/
theorem slewStep_bounds (step x y : Int) : absLe (slewStep step x y) ONE :=
  clip_bounds _

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem slewStep_fits_i32 (step x y : Int) :
    -(2 ^ 31 : Int) ≤ slewStep step x y ∧ slewStep step x y ≤ (2 ^ 31 : Int) - 1 := by
  have h := slewStep_bounds step x y
  unfold absLe at h
  unfold ONE at h
  omega

/-- `step ≥ 0`、`x`/`y` 在 `[-ONE, ONE]` 时未削波分支结果已在 `[-ONE, ONE]`
（分支值为 `y ± step` 或 `x`，且夹在 `y` 与 `x` 之间）。 -/
theorem slewRaw_absLe {step x y : Int} (hstep : 0 ≤ step)
    (hx : absLe x ONE) (hy : absLe y ONE) : absLe (slewRaw step x y) ONE := by
  unfold slewRaw
  unfold absLe at hx hy ⊢
  by_cases h1 : x - y > step
  · rw [ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x - y < -step
    · rw [ite_eq_left h2]
      omega
    · rw [ite_eq_right h2]
      omega

/-- 值域内且 `step ≥ 0` 时削波不改变结果：`slewStep = slewRaw`。 -/
theorem slewStep_eq_raw {step x y : Int} (hstep : 0 ≤ step)
    (hx : absLe x ONE) (hy : absLe y ONE) :
    slewStep step x y = slewRaw step x y := by
  unfold slewStep
  exact clip_eq_self_of_absLe (slewRaw_absLe hstep hx hy)

/-- `step = 0` 时在值域内保持上一输出：`y' = y`（与输入无关）。 -/
theorem slewStep_zero {x y : Int} (hx : absLe x ONE) (hy : absLe y ONE) :
    slewStep 0 x y = y := by
  rw [slewStep_eq_raw (by omega) hx hy]
  unfold slewRaw
  by_cases h1 : x - y > 0
  · rw [ite_eq_left h1, Int.add_zero]
  · rw [ite_eq_right h1]
    by_cases h2 : x - y < -(0 : Int)
    · rw [ite_eq_left h2, Int.sub_zero]
    · rw [ite_eq_right h2]
      omega

/-- `step ≥ 2·ONE` 时在值域内是恒等直通：`y' = x`（与旧状态无关）。 -/
theorem slewStep_max {step x y : Int} (hstep : 2 * ONE ≤ step)
    (hx : absLe x ONE) (hy : absLe y ONE) :
    slewStep step x y = x := by
  have h0 : 0 ≤ step := by
    have hone : (0 : Int) ≤ ONE := by unfold ONE; decide
    omega
  rw [slewStep_eq_raw h0 hx hy]
  unfold slewRaw
  unfold absLe at hx hy
  have h1 : ¬ (x - y > step) := by omega
  have h2 : ¬ (x - y < -step) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- `x = y` 是不动点：`y' = x = y`（`step ≥ 0`、值域内）。 -/
theorem slewStep_fixed {step x : Int} (hstep : 0 ≤ step) (hx : absLe x ONE) :
    slewStep step x x = x := by
  rw [slewStep_eq_raw hstep hx hx]
  unfold slewRaw
  have h1 : ¬ (x - x > step) := by omega
  have h2 : ¬ (x - x < -step) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- 零输入与零状态保持静音（`step ≥ 0`）。 -/
theorem slewStep_silence {step : Int} (hstep : 0 ≤ step) : slewStep step 0 0 = 0 := by
  have hzero : absLe 0 ONE := by
    unfold absLe ONE
    decide
  rw [slewStep_fixed hstep hzero]

/-- 单步变化量受 `step` 限制：`-step ≤ y' - y ≤ step`（`step ≥ 0`、值域内）。 -/
theorem slewStep_step_bound {step x y : Int} (hstep : 0 ≤ step)
    (hx : absLe x ONE) (hy : absLe y ONE) :
    -step ≤ slewStep step x y - y ∧ slewStep step x y - y ≤ step := by
  rw [slewStep_eq_raw hstep hx hy]
  unfold slewRaw
  by_cases h1 : x - y > step
  · rw [ite_eq_left h1]
    constructor <;> omega
  · rw [ite_eq_right h1]
    by_cases h2 : x - y < -step
    · rw [ite_eq_left h2]
      constructor <;> omega
    · rw [ite_eq_right h2]
      constructor <;> omega

/-- 输入不高于旧状态（`x ≤ y`）时，输出介于两者之间：`x ≤ y' ≤ y`。 -/
theorem slewStep_between_le {step x y : Int} (hstep : 0 ≤ step)
    (hxy : x ≤ y) (hx : absLe x ONE) (hy : absLe y ONE) :
    x ≤ slewStep step x y ∧ slewStep step x y ≤ y := by
  rw [slewStep_eq_raw hstep hx hy]
  unfold slewRaw
  by_cases h1 : x - y > step
  · rw [ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x - y < -step
    · rw [ite_eq_left h2]
      omega
    · rw [ite_eq_right h2]
      exact ⟨by omega, hxy⟩

/-- 输入不低于旧状态（`y ≤ x`）时，输出介于两者之间：`y ≤ y' ≤ x`。 -/
theorem slewStep_between_ge {step x y : Int} (hstep : 0 ≤ step)
    (hyx : y ≤ x) (hx : absLe x ONE) (hy : absLe y ONE) :
    y ≤ slewStep step x y ∧ slewStep step x y ≤ x := by
  rw [slewStep_eq_raw hstep hx hy]
  unfold slewRaw
  by_cases h1 : x - y > step
  · rw [ite_eq_left h1]
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x - y < -step
    · rw [ite_eq_left h2]
      omega
    · rw [ite_eq_right h2]
      exact ⟨hyx, by omega⟩

/-- Rust `slew_step` 的纯函数模型：给定步长、旧状态 `y` 与输入 `x`，
返回 `(输出, 新状态)`；状态直接取新的输出。 -/
def slewPush (step x y : Int) : Int × Int :=
  let y' := slewStep step x y
  (y', y')

/-- 每一步的输出都因削波落在 `[-ONE, ONE]`（无需步长或初态假设）。 -/
theorem slewPush_out_absLe (step x y : Int) :
    absLe (slewPush step x y).1 ONE := by
  unfold slewPush
  exact slewStep_bounds step x y

/-- 每一步之后的状态都因削波落在 `[-ONE, ONE]`（无需步长或初态假设）。 -/
theorem slewPush_state_absLe (step x y : Int) :
    absLe (slewPush step x y).2 ONE := by
  unfold slewPush
  exact slewStep_bounds step x y

/-- 按顺序处理整个输入流，线程化状态；对应跨块连续调用 `process_block`。 -/
def slewRun (step : Int) (xs : List Int) (y : Int) : List Int × Int :=
  match xs with
  | [] => ([], y)
  | x :: rest =>
    let st := slewPush step x y
    let tail := slewRun step rest st.2
    (st.1 :: tail.1, tail.2)

/-- 空输入不产生输出，也不改变状态。 -/
theorem slewRun_nil (step y : Int) :
    slewRun step [] y = ([], y) := rfl

/-- 单步展开 `slewRun`。 -/
theorem slewRun_cons (step x : Int) (rest : List Int) (y : Int) :
    slewRun step (x :: rest) y =
      let st := slewPush step x y
      let tail := slewRun step rest st.2
      (st.1 :: tail.1, tail.2) := rfl

/-- 处理 `xs` 后的输出个数恰好等于输入个数（含空输入）。 -/
theorem slewRun_outputs_length (step : Int) (xs : List Int) :
    ∀ y : Int, (slewRun step xs y).1.length = xs.length := by
  induction xs with
  | nil =>
    intro y
    rfl
  | cons x rest ih =>
    intro y
    unfold slewRun
    simp only [List.length_cons]
    rw [ih (slewPush step x y).2]

/-- 处理任意输入流后的所有输出样本都在 `[-ONE, ONE]`。 -/
theorem slewRun_outputs_bounded (step : Int) (xs : List Int) :
    ∀ y : Int, ∀ out ∈ (slewRun step xs y).1, absLe out ONE := by
  induction xs with
  | nil =>
    intro y out hout
    rw [slewRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro y out hout
    unfold slewRun at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact slewPush_out_absLe step x y
    | inr h =>
      exact ih (slewPush step x y).2 out h

/-- 初态在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]`。 -/
theorem slewRun_state_bounded (step : Int) (xs : List Int) :
    ∀ y : Int, absLe y ONE → absLe (slewRun step xs y).2 ONE := by
  induction xs with
  | nil =>
    intro y hy
    exact hy
  | cons x rest ih =>
    intro y hy
    unfold slewRun
    dsimp only
    exact ih (slewPush step x y).2 (slewPush_state_absLe step x y)

/-- 分块处理可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys`。 -/
theorem slewRun_append (step : Int) (xs ys : List Int) (y : Int) :
    slewRun step (xs ++ ys) y =
      let first := slewRun step xs y
      let second := slewRun step ys first.2
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing y with
  | nil =>
    simp only [List.nil_append, slewRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, slewRun_cons]
    rw [slewRun_cons]
    have hrec := ih (slewPush step x y).2
    simp only
    rw [hrec]
    rw [List.cons_append]

/-- 输入都在 `[-ONE, ONE]` 时，`step = 0` 对任意输入流保持旧状态并输出常值。 -/
theorem slewRun_zero_step (xs : List Int) :
    ∀ y : Int, (∀ x ∈ xs, absLe x ONE) → absLe y ONE →
      slewRun 0 xs y = (List.replicate xs.length y, y) := by
  induction xs with
  | nil =>
    intro y _ _
    rfl
  | cons x rest ih =>
    intro y hxs hy
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [slewRun_cons]
    unfold slewPush
    rw [slewStep_zero hx hy]
    dsimp only
    rw [ih y hrest hy]
    simp only [List.length_cons, List.replicate_succ]

/-- 输入都在 `[-ONE, ONE]` 时，`step ≥ 2·ONE` 流式处理输出恒等于输入（任意合法初态）。 -/
theorem slewRun_identity_max (step : Int) (hstep : 2 * ONE ≤ step) (xs : List Int) :
    ∀ y : Int, (∀ x ∈ xs, absLe x ONE) → absLe y ONE →
      (slewRun step xs y).1 = xs := by
  induction xs with
  | nil =>
    intro y _ _
    rfl
  | cons x rest ih =>
    intro y hxs hy
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [slewRun_cons]
    unfold slewPush
    rw [slewStep_max hstep hx hy]
    dsimp only
    rw [ih x hrest hx]

/-- 任意 `step ≥ 0` 下，长为 `n` 的零输入流从零状态得到的仍是全零输出与零状态。 -/
theorem slewRun_silence (step : Int) (hstep : 0 ≤ step) (n : Nat) :
    slewRun step (List.replicate n 0) 0 = (List.replicate n 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, slewRun_cons]
    unfold slewPush
    rw [slewStep_silence hstep]
    dsimp only
    rw [ih]

/-- 常值 `c`（值域内）从状态 `c` 出发是不动点：任意长的常值流输出与状态都不变（`step ≥ 0`）。 -/
theorem slewRun_const (step : Int) (hstep : 0 ≤ step) (c : Int) (hc : absLe c ONE) (n : Nat) :
    slewRun step (List.replicate n c) c = (List.replicate n c, c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, slewRun_cons]
    unfold slewPush
    rw [slewStep_fixed hstep hc]
    dsimp only
    rw [ih]

end GraphSlew

end Yue