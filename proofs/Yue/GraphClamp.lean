import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Clamp` 节点的整数模型。

`clampLimit l x` 对应 Rust `clamp_step`：单输入硬限幅（clamp / hard clip）
`y = clamp(x, -l, l)`，`l ∈ [0, ONE]`；`clampRun` 对输入流逐样本应用并收集输出
（对应跨块连续调用 `process_block`，节点无状态）。

覆盖：
1. 数值安全与有界：`0 ≤ l` 时输出恒在 `[-l, l]`（对任意输入）；`l ≤ ONE` 时输出
   恒在 `[-ONE, ONE]` 与 `i32` 范围。
2. 语义：`l ≤ x` 时输出 `l`；`x ≤ -l` 时输出 `-l`；`|x| ≤ l` 时直通；`x = 0` 保持 0
   （`l ≥ 0`）；`l = 0` 恒为静音；`l = ONE` 时等于 `clip x`（值域内恒等）；幂等；
   `clamp(-x) = -clamp(x)`（关于 0 对称）；关于输入单调不降；非负输入输出非负、
   非正输入输出非正。
3. 流式：输出个数等于输入个数、任意输出有界、逐块可拼接（`clampRun_append`）、
   幂等、`l = ONE` 值域内恒等、`l = 0` 恒为零、零输入保持零、全 ≥ `l` 的流输出全 `l`、
   全 ≤ `-l` 的流输出全 `-l`。
-/

namespace Yue

section GraphClamp

/-- 硬限幅：`x > l` 取 `l`，`x < -l` 取 `-l`，否则直通；对应 Rust `clamp_step`。 -/
def clampLimit (l x : Int) : Int :=
  if x > l then l else if x < -l then -l else x

/-- `0 ≤ l` 时输出恒在 `[-l, l]`（对任意输入 `x`，无需值域假设）。 -/
theorem clampLimit_bounds {l x : Int} (hl0 : 0 ≤ l) :
    absLe (clampLimit l x) l := by
  unfold clampLimit
  by_cases h1 : x > l
  · rw [ite_eq_left h1]
    unfold absLe
    omega
  · rw [ite_eq_right h1]
    by_cases h2 : x < -l
    · rw [ite_eq_left h2]
      unfold absLe
      omega
    · rw [ite_eq_right h2]
      unfold absLe
      omega

/-- `0 ≤ l ≤ ONE` 时输出恒在 `[-ONE, ONE]`（对任意输入 `x`）。 -/
theorem clampLimit_absLe_one {l x : Int} (hl0 : 0 ≤ l) (hl1 : l ≤ ONE) :
    absLe (clampLimit l x) ONE := by
  have h := clampLimit_bounds (x := x) hl0
  unfold absLe at h ⊢
  omega

/-- 输出一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem clampLimit_fits_i32 {l x : Int} (hl0 : 0 ≤ l) (hl1 : l ≤ ONE) :
    -(2 ^ 31 : Int) ≤ clampLimit l x ∧
      clampLimit l x ≤ (2 ^ 31 : Int) - 1 := by
  have h := clampLimit_absLe_one (x := x) hl0 hl1
  unfold absLe at h
  unfold ONE at h
  omega

/-- 值域内（`|x| ≤ l`）直通：`clampLimit l x = x`。 -/
theorem clampLimit_eq_self {l x : Int} (_hl0 : 0 ≤ l) (hx : absLe x l) :
    clampLimit l x = x := by
  unfold clampLimit
  unfold absLe at hx
  have h1 : ¬ (x > l) := by omega
  have h2 : ¬ (x < -l) := by omega
  rw [ite_eq_right h1, ite_eq_right h2]

/-- 输入不低于上限（`l ≤ x`）时输出上限 `l`。 -/
theorem clampLimit_ge {l x : Int} (hl0 : 0 ≤ l) (h : l ≤ x) :
    clampLimit l x = l := by
  unfold clampLimit
  by_cases hgt : x > l
  · rw [ite_eq_left hgt]
  · rw [ite_eq_right hgt]
    have hlt : ¬ (x < -l) := by omega
    rw [ite_eq_right hlt]
    omega

/-- 输入不高于下限（`x ≤ -l`）时输出下限 `-l`。 -/
theorem clampLimit_le_neg {l x : Int} (hl0 : 0 ≤ l) (h : x ≤ -l) :
    clampLimit l x = -l := by
  unfold clampLimit
  have hgt : ¬ (x > l) := by omega
  rw [ite_eq_right hgt]
  by_cases hlt : x < -l
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    omega

/-- 零输入在 `l ≥ 0` 时保持 0。 -/
theorem clampLimit_zero_input {l : Int} (hl0 : 0 ≤ l) : clampLimit l 0 = 0 := by
  unfold clampLimit
  have h1 : ¬ ((0 : Int) > l) := by omega
  rw [ite_eq_right h1]
  have h2 : ¬ ((0 : Int) < -l) := by omega
  rw [ite_eq_right h2]

/-- `l = 0` 时任意输入都输出 0（恒静音）。 -/
theorem clampLimit_zero_limit (x : Int) : clampLimit 0 x = 0 := by
  unfold clampLimit
  by_cases h1 : x > 0
  · rw [ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : x < -(0 : Int)
    · rw [ite_eq_left h2]
      decide
    · rw [ite_eq_right h2]
      omega

/-- `l = ONE` 时硬限幅退化为 `clip`：`clampLimit ONE x = clip x`（对任意 `x`）。 -/
theorem clampLimit_one (x : Int) : clampLimit ONE x = clip x := by
  have hone : (0 : Int) < ONE := by unfold ONE; decide
  unfold clampLimit clip
  by_cases h1 : x > ONE
  · have hn : ¬ (x < -ONE) := by omega
    rw [ite_eq_left h1, ite_eq_right hn, ite_eq_left h1]
  · rw [ite_eq_right h1]
    by_cases h2 : x < -ONE
    · rw [ite_eq_left h2, ite_eq_left h2]
    · rw [ite_eq_right h2, ite_eq_right h2]
      rw [ite_eq_right h1]

/-- `l = ONE` 时值域内输入恒等直通。 -/
theorem clampLimit_id_one {x : Int} (hx : absLe x ONE) :
    clampLimit ONE x = x := by
  rw [clampLimit_one x]
  exact clip_eq_self_of_absLe hx

/-- 幂等：`clampLimit l (clampLimit l x) = clampLimit l x`（`l ≥ 0`）。 -/
theorem clampLimit_idem {l x : Int} (hl0 : 0 ≤ l) :
    clampLimit l (clampLimit l x) = clampLimit l x := by
  by_cases h1 : x > l
  · have hx : clampLimit l x = l := clampLimit_ge hl0 (by omega)
    rw [hx]
    exact clampLimit_ge hl0 (by omega)
  · by_cases h2 : x < -l
    · have hx : clampLimit l x = -l := clampLimit_le_neg hl0 (by omega)
      rw [hx]
      exact clampLimit_le_neg hl0 (by omega)
    · have hx : clampLimit l x = x :=
        clampLimit_eq_self hl0 (by
          unfold absLe
          omega)
      rw [hx]
      exact hx

/-- 关于 0 对称：`clampLimit l (-x) = -clampLimit l x`（`l ≥ 0`）。 -/
theorem clampLimit_symm {l x : Int} (hl0 : 0 ≤ l) :
    clampLimit l (-x) = -clampLimit l x := by
  by_cases h1 : x > l
  · have hx : clampLimit l x = l := clampLimit_ge hl0 (by omega)
    have hnx : clampLimit l (-x) = -l := clampLimit_le_neg hl0 (by omega)
    rw [hx, hnx]
  · by_cases h2 : x < -l
    · have hx : clampLimit l x = -l := clampLimit_le_neg hl0 (by omega)
      have hnx : clampLimit l (-x) = l := clampLimit_ge hl0 (by omega)
      rw [hx, hnx]
      omega
    · have hx : clampLimit l x = x :=
        clampLimit_eq_self hl0 (by
          unfold absLe
          omega)
      have hnx : clampLimit l (-x) = -x :=
        clampLimit_eq_self hl0 (by
          unfold absLe
          omega)
      rw [hx, hnx]

/-- 关于输入单调不降：`x ≤ y → clampLimit l x ≤ clampLimit l y`（`l ≥ 0`）。 -/
theorem clampLimit_monotone {l x y : Int} (hl0 : 0 ≤ l) (hxy : x ≤ y) :
    clampLimit l x ≤ clampLimit l y := by
  by_cases hy : y > l
  · have hxle : clampLimit l x ≤ l := by
      have h := clampLimit_bounds (l := l) (x := x) hl0
      unfold absLe at h
      omega
    rw [clampLimit_ge (l := l) (x := y) hl0 (by omega)]
    exact hxle
  · by_cases hx : x < -l
    · have hyge : -l ≤ clampLimit l y := by
        have h := clampLimit_bounds (l := l) (x := y) hl0
        unfold absLe at h
        omega
      rw [clampLimit_le_neg (l := l) (x := x) hl0 (by omega)]
      exact hyge
    · have hxself : clampLimit l x = x :=
        clampLimit_eq_self hl0 (by
          unfold absLe
          omega)
      have hyself : clampLimit l y = y :=
        clampLimit_eq_self hl0 (by
          unfold absLe
          omega)
      rw [hxself, hyself]
      exact hxy

/-- 非负输入在 `l ≥ 0` 时输出非负。 -/
theorem clampLimit_nonneg {l x : Int} (hl0 : 0 ≤ l) (hx : 0 ≤ x) :
    0 ≤ clampLimit l x := by
  unfold clampLimit
  by_cases h1 : x > l
  · rw [ite_eq_left h1]
    exact hl0
  · rw [ite_eq_right h1]
    by_cases h2 : x < -l
    · rw [ite_eq_left h2]
      omega
    · rw [ite_eq_right h2]
      exact hx

/-- 非正输入在 `l ≥ 0` 时输出非正。 -/
theorem clampLimit_nonpos {l x : Int} (hl0 : 0 ≤ l) (hx : x ≤ 0) :
    clampLimit l x ≤ 0 := by
  unfold clampLimit
  have h1 : ¬ (x > l) := by omega
  rw [ite_eq_right h1]
  by_cases h2 : x < -l
  · rw [ite_eq_left h2]
    omega
  · rw [ite_eq_right h2]
    exact hx

/-- 对输入流逐样本硬限幅；对应跨块连续调用 `process_block`（节点无状态）。 -/
def clampRun (l : Int) (xs : List Int) : List Int :=
  match xs with
  | [] => []
  | x :: rest => clampLimit l x :: clampRun l rest

/-- 空输入不产生输出。 -/
theorem clampRun_nil (l : Int) : clampRun l [] = [] := rfl

/-- 单步展开 `clampRun`。 -/
theorem clampRun_cons (l x : Int) (rest : List Int) :
    clampRun l (x :: rest) = clampLimit l x :: clampRun l rest := rfl

/-- 输出个数恰好等于输入个数。 -/
theorem clampRun_outputs_length (l : Int) (xs : List Int) :
    (clampRun l xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [clampRun_cons]
    simp only [List.length_cons, ih]

/-- 合法限幅值下，处理任意输入流后的所有输出都在 `[-ONE, ONE]`。 -/
theorem clampRun_outputs_bounded {l : Int} (hl0 : 0 ≤ l) (hl1 : l ≤ ONE)
    (xs : List Int) :
    ∀ out ∈ clampRun l xs, absLe out ONE := by
  induction xs with
  | nil =>
    intro out hout
    rw [clampRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro out hout
    rw [clampRun_cons] at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact clampLimit_absLe_one hl0 hl1
    | inr h =>
      exact ih out h

/-- 逐块可拼接：`clampRun l (xs ++ ys) = clampRun l xs ++ clampRun l ys`。 -/
theorem clampRun_append (l : Int) (xs ys : List Int) :
    clampRun l (xs ++ ys) = clampRun l xs ++ clampRun l ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, clampRun_nil, List.nil_append]
  | cons x rest ih =>
    rw [List.cons_append, clampRun_cons, clampRun_cons, ih, List.cons_append]

/-- 幂等：对已限幅的流再次限幅结果不变（`l ≥ 0`）。 -/
theorem clampRun_idem {l : Int} (hl0 : 0 ≤ l) (xs : List Int) :
    clampRun l (clampRun l xs) = clampRun l xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [clampRun_cons, clampRun_cons, clampLimit_idem hl0, ih]

/-- `l = ONE`：值域内输入流的输出恒等于输入。 -/
theorem clampRun_identity_one (xs : List Int)
    (hxs : ∀ x ∈ xs, absLe x ONE) : clampRun ONE xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [clampRun_cons, clampLimit_id_one hx, ih hrest]

/-- `l = 0`：任意输入流输出全 0（长度不变）。 -/
theorem clampRun_zero_limit (xs : List Int) :
    clampRun 0 xs = List.replicate xs.length 0 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [clampRun_cons, clampLimit_zero_limit, ih, List.length_cons, List.replicate_succ]

/-- `l ≥ 0` 时零输入流保持零输出。 -/
theorem clampRun_zero_input {l : Int} (hl0 : 0 ≤ l) (n : Nat) :
    clampRun l (List.replicate n 0) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, clampRun_cons, clampLimit_zero_input hl0, ih]

/-- 输入全都不低于上限 `l` 时，输出全为 `l`（`l ≥ 0`）。 -/
theorem clampRun_ge_limit {l : Int} (hl0 : 0 ≤ l) (xs : List Int)
    (h : ∀ x ∈ xs, l ≤ x) :
    clampRun l xs = List.replicate xs.length l := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : l ≤ x := h x (by simp)
    have hrest : ∀ z ∈ rest, l ≤ z := fun z hz => h z (by simp [hz])
    rw [clampRun_cons, clampLimit_ge hl0 hx, ih hrest, List.length_cons, List.replicate_succ]

/-- 输入全都不高于下限 `-l` 时，输出全为 `-l`（`l ≥ 0`）。 -/
theorem clampRun_le_neg_limit {l : Int} (hl0 : 0 ≤ l) (xs : List Int)
    (h : ∀ x ∈ xs, x ≤ -l) :
    clampRun l xs = List.replicate xs.length (-l) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : x ≤ -l := h x (by simp)
    have hrest : ∀ z ∈ rest, z ≤ -l := fun z hz => h z (by simp [hz])
    rw [clampRun_cons, clampLimit_le_neg hl0 hx, ih hrest, List.length_cons, List.replicate_succ]

end GraphClamp

end Yue