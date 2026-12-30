import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Abs` 节点的整数模型。

`absVal x` 对应 Rust `abs_step`：单输入全波整流 `y = |x|`；`absRun` 对输入流
逐样本应用并收集输出（对应跨块连续调用 `process_block`，节点无状态）。

覆盖：
1. 数值安全与有界：输出恒非负；输入在 `[-ONE, ONE]` 时输出在 `[0, ONE]`
   且在 `i32` 范围内；`absLe (absVal x) ONE ↔ absLe x ONE`。
2. 语义：零输入保持 0；非负输入直通、非负（含 0）输入取 `-x`；关于 0 对称
   `absVal (-x) = absVal x`；幂等；`x ≤ absVal x` 且 `-x ≤ absVal x`；非负区间单调不降。
3. 流式：输出个数等于输入个数、输出全非负、值域内输入流输出全有界、逐块可拼接
   （`absRun_append`）、幂等、对称输入流输出相同、零输入流保持零、非负输入流恒等、
   常值流输出常值 `absVal c`。
-/

namespace Yue

section GraphAbs

/-- 全波整流：`x < 0` 取 `-x`，否则直通；对应 Rust `abs_step`。 -/
def absVal (x : Int) : Int :=
  if x < 0 then -x else x

/-- 输出恒非负。 -/
theorem absVal_nonneg (x : Int) : 0 ≤ absVal x := by
  unfold absVal
  by_cases h : x < 0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- 输入在 `[-ONE, ONE]` 时输出在 `[0, ONE]`（也就在 `[-ONE, ONE]`）。 -/
theorem absVal_bounds {x : Int} (hx : absLe x ONE) :
    absLe (absVal x) ONE := by
  unfold absLe at hx ⊢
  have hn : 0 ≤ absVal x := absVal_nonneg x
  unfold absVal
  by_cases h : x < 0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- 值域内输入的全波整流输出一定落在 `i32` 范围内。 -/
theorem absVal_fits_i32 {x : Int} (hx : absLe x ONE) :
    -(2 ^ 31 : Int) ≤ absVal x ∧ absVal x ≤ (2 ^ 31 : Int) - 1 := by
  have h := absVal_bounds hx
  unfold absLe at h
  unfold ONE at h
  omega

/-- 零输入保持 0。 -/
theorem absVal_zero : absVal 0 = 0 := by
  unfold absVal
  decide

/-- 非负输入直通。 -/
theorem absVal_of_nonneg {x : Int} (h : 0 ≤ x) : absVal x = x := by
  unfold absVal
  have hlt : ¬ (x < 0) := by omega
  rw [ite_eq_right hlt]

/-- 非正输入取 `-x`。 -/
theorem absVal_of_nonpos {x : Int} (h : x ≤ 0) : absVal x = -x := by
  unfold absVal
  by_cases hlt : x < 0
  · rw [ite_eq_left hlt]
  · rw [ite_eq_right hlt]
    omega

/-- 关于 0 对称：`absVal (-x) = absVal x`。 -/
theorem absVal_neg (x : Int) : absVal (-x) = absVal x := by
  by_cases h : x < 0
  · have hx : absVal x = -x := absVal_of_nonpos (by omega)
    rw [hx]
    exact absVal_of_nonneg (by omega)
  · have hx : absVal x = x := absVal_of_nonneg (by omega)
    rw [hx, absVal_of_nonpos (by omega)]
    omega

/-- 幂等：`absVal (absVal x) = absVal x`。 -/
theorem absVal_idem (x : Int) : absVal (absVal x) = absVal x := by
  by_cases h : x < 0
  · have hx : absVal x = -x := absVal_of_nonpos (by omega)
    rw [hx]
    exact absVal_of_nonneg (by omega)
  · have hx : absVal x = x := absVal_of_nonneg (by omega)
    rw [hx, hx]

/-- 输出不小于输入：`x ≤ absVal x`。 -/
theorem absVal_ge_self (x : Int) : x ≤ absVal x := by
  unfold absVal
  by_cases h : x < 0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- 输出不小于输入的相反数：`-x ≤ absVal x`。 -/
theorem absVal_ge_neg (x : Int) : -x ≤ absVal x := by
  unfold absVal
  by_cases h : x < 0
  · rw [ite_eq_left h]
    omega
  · rw [ite_eq_right h]
    omega

/-- 全波整流不改变是否落在值域内：`absLe (absVal x) ONE ↔ absLe x ONE`。 -/
theorem absVal_absLe_iff {x : Int} :
    absLe (absVal x) ONE ↔ absLe x ONE := by
  constructor
  · intro h
    unfold absLe at h ⊢
    have hge := absVal_ge_self x
    have hneg := absVal_ge_neg x
    omega
  · intro h
    exact absVal_bounds h

/-- 在非负区间单调不降：`0 ≤ x ≤ y → absVal x ≤ absVal y`。 -/
theorem absVal_mono_nonneg {x y : Int} (hx : 0 ≤ x) (hxy : x ≤ y) :
    absVal x ≤ absVal y := by
  rw [absVal_of_nonneg hx, absVal_of_nonneg (by omega)]
  exact hxy

/-- 逐样本应用 `absVal` 得到输出流。 -/
def absRun (xs : List Int) : List Int :=
  match xs with
  | [] => []
  | x :: rest => absVal x :: absRun rest

/-- 空输入不产生输出。 -/
theorem absRun_nil : absRun [] = [] := rfl

/-- 单步展开 `absRun`。 -/
theorem absRun_cons (x : Int) (rest : List Int) :
    absRun (x :: rest) = absVal x :: absRun rest := rfl

/-- 输出个数恰好等于输入个数。 -/
theorem absRun_outputs_length (xs : List Int) :
    (absRun xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [absRun_cons]
    simp only [List.length_cons, ih]

/-- 任意输入流的所有输出恒非负。 -/
theorem absRun_outputs_nonneg (xs : List Int) :
    ∀ out ∈ absRun xs, 0 ≤ out := by
  induction xs with
  | nil =>
    intro out hout
    rw [absRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro out hout
    rw [absRun_cons] at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact absVal_nonneg x
    | inr h =>
      exact ih out h

/-- 值域内输入流的所有输出都在 `[-ONE, ONE]`。 -/
theorem absRun_outputs_bounded (xs : List Int)
    (hxs : ∀ x ∈ xs, absLe x ONE) :
    ∀ out ∈ absRun xs, absLe out ONE := by
  induction xs with
  | nil =>
    intro out hout
    rw [absRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro out hout
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [absRun_cons] at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact absVal_bounds hx
    | inr h =>
      exact ih hrest out h

/-- 逐块可拼接：`absRun (xs ++ ys) = absRun xs ++ absRun ys`。 -/
theorem absRun_append (xs ys : List Int) :
    absRun (xs ++ ys) = absRun xs ++ absRun ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, absRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, absRun_cons, absRun_cons, ih, List.cons_append]

/-- 幂等：对已整流的流再次整流结果不变。 -/
theorem absRun_idem (xs : List Int) :
    absRun (absRun xs) = absRun xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [absRun_cons, absRun_cons, absVal_idem, ih]

/-- 对称性：逐样本取负后的输入流输出不变。 -/
theorem absRun_symm (xs : List Int) :
    absRun (xs.map (fun x => -x)) = absRun xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons, absRun_cons, absVal_neg, ih]

/-- 零输入流保持零输出。 -/
theorem absRun_zero (n : Nat) :
    absRun (List.replicate n 0) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, absRun_cons, absVal_zero, ih]

/-- 非负输入流恒等直通。 -/
theorem absRun_of_nonneg (xs : List Int)
    (h : ∀ x ∈ xs, 0 ≤ x) : absRun xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : 0 ≤ x := h x (by simp)
    have hrest : ∀ z ∈ rest, 0 ≤ z := fun z hz => h z (by simp [hz])
    rw [absRun_cons, absVal_of_nonneg hx, ih hrest]

/-- 常值输入流输出常值 `absVal c`。 -/
theorem absRun_const (n : Nat) (c : Int) :
    absRun (List.replicate n c) = List.replicate n (absVal c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, absRun_cons, ih, List.replicate_succ]

end GraphAbs

end Yue
