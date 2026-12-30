import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Min` / `Op::Max` 节点的整数模型。

`minVal a b` / `maxVal a b` 对应 Rust 的 `a.min(b)` / `a.max(b)`：双输入取小 / 取大，
零固有延迟、无状态；`minRun` / `maxRun` 对两路输入流逐样本配对应用并收集输出
（对应跨块连续调用 `process_block`）。

覆盖：
1. 数值安全与有界：两路输入都在 `[-ONE, ONE]` 时输出也在 `[-ONE, ONE]` 与 `i32` 范围。
2. 格语义：`minVal`/`maxVal` 分别不大于/不小于两输入；给出相等一侧的条件式；
   交换律、幂等、结合律；`min(x, ONE) = x`、`min(x, -ONE) = -ONE`、
   `max(x, -ONE) = x`、`max(x, ONE) = ONE`（值域内）；吸收律。
3. 流式：空流侧输出为空、单步展开、交换两路输入流结果不变、幂等、等长配对
   输出个数保持、任意输出有界、等长前缀逐块可拼接。
-/

namespace Yue

section GraphMinMax

/-- 取小：`a ≤ b` 取 `a`，否则取 `b`。 -/
def minVal (a b : Int) : Int :=
  if a ≤ b then a else b

/-- 取大：`a ≤ b` 取 `b`，否则取 `a`。 -/
def maxVal (a b : Int) : Int :=
  if a ≤ b then b else a

/-- `minVal a b` 不大于左输入。 -/
theorem minVal_le_left (a b : Int) : minVal a b ≤ a := by
  unfold minVal
  split <;> omega

/-- `minVal a b` 不大于右输入。 -/
theorem minVal_le_right (a b : Int) : minVal a b ≤ b := by
  unfold minVal
  split <;> omega

/-- `a ≤ b` 时取小结果为左输入。 -/
theorem minVal_eq_left {a b : Int} (h : a ≤ b) : minVal a b = a := by
  unfold minVal
  rw [ite_eq_left h]

/-- `b ≤ a` 时取小结果为右输入。 -/
theorem minVal_eq_right {a b : Int} (h : b ≤ a) : minVal a b = b := by
  unfold minVal
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]
    omega
  · rw [ite_eq_right hab]

/-- 取小可交换。 -/
theorem minVal_comm (a b : Int) : minVal a b = minVal b a := by
  by_cases hab : a ≤ b
  · rw [minVal_eq_left hab, minVal_eq_right (a := b) (b := a) hab]
  · have hba : b ≤ a := by omega
    rw [minVal_eq_right hba, minVal_eq_left hba]

/-- 取小幂等。 -/
theorem minVal_idem (a : Int) : minVal a a = a := by
  exact minVal_eq_left (by omega)

/-- 若 `x` 不大于 `a`、`b`，则 `x ≤ minVal a b`。 -/
theorem le_minVal {x a b : Int} (ha : x ≤ a) (hb : x ≤ b) : x ≤ minVal a b := by
  by_cases h : a ≤ b
  · rw [minVal_eq_left h]
    exact ha
  · rw [minVal_eq_right (by omega : b ≤ a)]
    exact hb

/-- 取小结合律。 -/
theorem minVal_assoc (a b c : Int) :
    minVal (minVal a b) c = minVal a (minVal b c) := by
  apply Int.le_antisymm
  · apply le_minVal
    · exact Int.le_trans (minVal_le_left (minVal a b) c) (minVal_le_left a b)
    · apply le_minVal
      · exact Int.le_trans (minVal_le_left (minVal a b) c) (minVal_le_right a b)
      · exact minVal_le_right (minVal a b) c
  · apply le_minVal
    · apply le_minVal
      · exact minVal_le_left a (minVal b c)
      · exact Int.le_trans (minVal_le_right a (minVal b c)) (minVal_le_left b c)
    · exact Int.le_trans (minVal_le_right a (minVal b c)) (minVal_le_right b c)

/-- 两路输入都在值域内时取小输出也在 `[-ONE, ONE]`。 -/
theorem minVal_bounds {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    absLe (minVal a b) ONE := by
  unfold absLe at ha hb ⊢
  by_cases h : a ≤ b
  · rw [minVal_eq_left h]
    exact ha
  · rw [minVal_eq_right (by omega : b ≤ a)]
    exact hb

/-- 值域内输入取小输出落在 `i32` 范围内。 -/
theorem minVal_fits_i32 {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    -(2 ^ 31 : Int) ≤ minVal a b ∧ minVal a b ≤ (2 ^ 31 : Int) - 1 := by
  have h := minVal_bounds ha hb
  unfold absLe at h
  unfold ONE at h
  omega

/-- 值域内 `min(x, ONE) = x`。 -/
theorem minVal_min_one {a : Int} (ha : absLe a ONE) : minVal a ONE = a := by
  apply minVal_eq_left
  unfold absLe at ha
  omega

/-- 值域内 `min(x, -ONE) = -ONE`。 -/
theorem minVal_min_neg_one {a : Int} (ha : absLe a ONE) : minVal a (-ONE) = -ONE := by
  apply minVal_eq_right
  unfold absLe at ha
  omega

/-- `maxVal a b` 不小于左输入。 -/
theorem maxVal_ge_left (a b : Int) : a ≤ maxVal a b := by
  unfold maxVal
  split <;> omega

/-- `maxVal a b` 不小于右输入。 -/
theorem maxVal_ge_right (a b : Int) : b ≤ maxVal a b := by
  unfold maxVal
  split <;> omega

/-- `b ≤ a` 时取大结果为左输入。 -/
theorem maxVal_eq_left {a b : Int} (h : b ≤ a) : maxVal a b = a := by
  unfold maxVal
  by_cases hab : a ≤ b
  · rw [ite_eq_left hab]
    omega
  · rw [ite_eq_right hab]

/-- `a ≤ b` 时取大结果为右输入。 -/
theorem maxVal_eq_right {a b : Int} (h : a ≤ b) : maxVal a b = b := by
  unfold maxVal
  rw [ite_eq_left h]

/-- 取大可交换。 -/
theorem maxVal_comm (a b : Int) : maxVal a b = maxVal b a := by
  by_cases hab : a ≤ b
  · rw [maxVal_eq_right hab, maxVal_eq_left hab]
  · have hba : b ≤ a := by omega
    rw [maxVal_eq_left hba, maxVal_eq_right hba]

/-- 取大幂等。 -/
theorem maxVal_idem (a : Int) : maxVal a a = a := by
  exact maxVal_eq_left (by omega)

/-- 若 `a`、`b` 都不大于 `x`，则 `maxVal a b ≤ x`。 -/
theorem maxVal_le {a b x : Int} (ha : a ≤ x) (hb : b ≤ x) : maxVal a b ≤ x := by
  by_cases h : a ≤ b
  · rw [maxVal_eq_right h]
    exact hb
  · rw [maxVal_eq_left (by omega : b ≤ a)]
    exact ha

/-- 取大结合律。 -/
theorem maxVal_assoc (a b c : Int) :
    maxVal (maxVal a b) c = maxVal a (maxVal b c) := by
  apply Int.le_antisymm
  · apply maxVal_le
    · apply maxVal_le
      · exact maxVal_ge_left a (maxVal b c)
      · exact Int.le_trans (maxVal_ge_left b c) (maxVal_ge_right a (maxVal b c))
    · exact Int.le_trans (maxVal_ge_right b c) (maxVal_ge_right a (maxVal b c))
  · apply maxVal_le
    · exact Int.le_trans (maxVal_ge_left a b) (maxVal_ge_left (maxVal a b) c)
    · apply maxVal_le
      · exact Int.le_trans (maxVal_ge_right a b) (maxVal_ge_left (maxVal a b) c)
      · exact maxVal_ge_right (maxVal a b) c

/-- 两路输入都在值域内时取大输出也在 `[-ONE, ONE]`。 -/
theorem maxVal_bounds {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    absLe (maxVal a b) ONE := by
  unfold absLe at ha hb ⊢
  by_cases h : a ≤ b
  · rw [maxVal_eq_right h]
    exact hb
  · rw [maxVal_eq_left (by omega : b ≤ a)]
    exact ha

/-- 值域内输入取大输出落在 `i32` 范围内。 -/
theorem maxVal_fits_i32 {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    -(2 ^ 31 : Int) ≤ maxVal a b ∧ maxVal a b ≤ (2 ^ 31 : Int) - 1 := by
  have h := maxVal_bounds ha hb
  unfold absLe at h
  unfold ONE at h
  omega

/-- 值域内 `max(x, -ONE) = x`。 -/
theorem maxVal_max_neg_one {a : Int} (ha : absLe a ONE) : maxVal a (-ONE) = a := by
  apply maxVal_eq_left
  unfold absLe at ha
  omega

/-- 值域内 `max(x, ONE) = ONE`。 -/
theorem maxVal_max_one {a : Int} (ha : absLe a ONE) : maxVal a ONE = ONE := by
  apply maxVal_eq_right
  unfold absLe at ha
  omega

/-- 吸收律（取小吸收取大）：`minVal a (maxVal a b) = a`。 -/
theorem minVal_maxVal (a b : Int) : minVal a (maxVal a b) = a := by
  apply minVal_eq_left
  exact maxVal_ge_left a b

/-- 吸收律（取大吸收取小）：`maxVal a (minVal a b) = a`。 -/
theorem maxVal_minVal (a b : Int) : maxVal a (minVal a b) = a := by
  apply maxVal_eq_left
  exact minVal_le_left a b

/-- 两路输入流逐样本取小；任一输入流耗尽即停止。 -/
def minRun : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => minVal a b :: minRun as bs

/-- 左输入为空时取小流为空。 -/
theorem minRun_nil_left (ys : List Int) : minRun [] ys = [] := rfl

/-- 右输入为空时取小流为空。 -/
theorem minRun_nil_right (xs : List Int) : minRun xs [] = [] := by
  cases xs with
  | nil => rfl
  | cons a as => rfl

/-- 两路均非空时单步展开取小流。 -/
theorem minRun_cons (a : Int) (as : List Int) (b : Int) (bs : List Int) :
    minRun (a :: as) (b :: bs) = minVal a b :: minRun as bs := rfl

/-- 交换两路输入流，取小结果不变。 -/
theorem minRun_comm (xs ys : List Int) : minRun xs ys = minRun ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      rw [minRun_cons, minRun_cons, minVal_comm, ih bs]

/-- 对同一输入流重复取小结果不变（幂等）。 -/
theorem minRun_idem (xs : List Int) : minRun xs xs = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [minRun_cons, minVal_idem, ih]

/-- 等长输入流配对取小后输出个数等于输入个数。 -/
theorem minRun_length {xs ys : List Int} (h : xs.length = ys.length) :
    (minRun xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      rw [minRun_cons]
      simp only [List.length_cons]
      rw [ih (by omega)]

/-- 值域内两路输入流的取小流任意输出有界。 -/
theorem minRun_bounded (xs ys : List Int)
    (hxs : ∀ x ∈ xs, absLe x ONE) (hys : ∀ y ∈ ys, absLe y ONE) :
    ∀ out ∈ minRun xs ys, absLe out ONE := by
  induction xs generalizing ys with
  | nil =>
    intro out hout
    rw [minRun_nil_left] at hout
    simp at hout
  | cons a as ih =>
    cases ys with
    | nil =>
      intro out hout
      rw [minRun_nil_right] at hout
      simp at hout
    | cons b bs =>
      intro out hout
      have ha : absLe a ONE := hxs a (by simp)
      have hb : absLe b ONE := hys b (by simp)
      have has : ∀ x ∈ as, absLe x ONE := fun x hx => hxs x (by simp [hx])
      have hbs : ∀ y ∈ bs, absLe y ONE := fun y hy => hys y (by simp [hy])
      rw [minRun_cons] at hout
      simp only [List.mem_cons] at hout
      cases hout with
      | inl h =>
        rw [h]
        exact minVal_bounds ha hb
      | inr h =>
        exact ih bs has hbs out h

/-- 等长前缀逐块可拼接：`minRun (xs ++ xs2) (ys ++ ys2) = minRun xs ys ++ minRun xs2 ys2`。 -/
theorem minRun_append {xs ys xs2 ys2 : List Int} (h : xs.length = ys.length) :
    minRun (xs ++ xs2) (ys ++ ys2) = minRun xs ys ++ minRun xs2 ys2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      rw [List.cons_append, List.cons_append, minRun_cons, minRun_cons,
        ih (ys := bs) (by omega), List.cons_append]

/-- 两路输入流逐样本取大；任一输入流耗尽即停止。 -/
def maxRun : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => maxVal a b :: maxRun as bs

/-- 左输入为空时取大流为空。 -/
theorem maxRun_nil_left (ys : List Int) : maxRun [] ys = [] := rfl

/-- 右输入为空时取大流为空。 -/
theorem maxRun_nil_right (xs : List Int) : maxRun xs [] = [] := by
  cases xs with
  | nil => rfl
  | cons a as => rfl

/-- 两路均非空时单步展开取大流。 -/
theorem maxRun_cons (a : Int) (as : List Int) (b : Int) (bs : List Int) :
    maxRun (a :: as) (b :: bs) = maxVal a b :: maxRun as bs := rfl

/-- 交换两路输入流，取大结果不变。 -/
theorem maxRun_comm (xs ys : List Int) : maxRun xs ys = maxRun ys xs := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => rfl
  | cons a as ih =>
    cases ys with
    | nil => rfl
    | cons b bs =>
      rw [maxRun_cons, maxRun_cons, maxVal_comm, ih bs]

/-- 对同一输入流重复取大结果不变（幂等）。 -/
theorem maxRun_idem (xs : List Int) : maxRun xs xs = xs := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
    rw [maxRun_cons, maxVal_idem, ih]

/-- 等长输入流配对取大后输出个数等于输入个数。 -/
theorem maxRun_length {xs ys : List Int} (h : xs.length = ys.length) :
    (maxRun xs ys).length = xs.length := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      rw [maxRun_cons]
      simp only [List.length_cons]
      rw [ih (by omega)]

/-- 值域内两路输入流的取大流任意输出有界。 -/
theorem maxRun_bounded (xs ys : List Int)
    (hxs : ∀ x ∈ xs, absLe x ONE) (hys : ∀ y ∈ ys, absLe y ONE) :
    ∀ out ∈ maxRun xs ys, absLe out ONE := by
  induction xs generalizing ys with
  | nil =>
    intro out hout
    rw [maxRun_nil_left] at hout
    simp at hout
  | cons a as ih =>
    cases ys with
    | nil =>
      intro out hout
      rw [maxRun_nil_right] at hout
      simp at hout
    | cons b bs =>
      intro out hout
      have ha : absLe a ONE := hxs a (by simp)
      have hb : absLe b ONE := hys b (by simp)
      have has : ∀ x ∈ as, absLe x ONE := fun x hx => hxs x (by simp [hx])
      have hbs : ∀ y ∈ bs, absLe y ONE := fun y hy => hys y (by simp [hy])
      rw [maxRun_cons] at hout
      simp only [List.mem_cons] at hout
      cases hout with
      | inl h =>
        rw [h]
        exact maxVal_bounds ha hb
      | inr h =>
        exact ih bs has hbs out h

/-- 等长前缀逐块可拼接：`maxRun (xs ++ xs2) (ys ++ ys2) = maxRun xs ys ++ maxRun xs2 ys2`。 -/
theorem maxRun_append {xs ys xs2 ys2 : List Int} (h : xs.length = ys.length) :
    maxRun (xs ++ xs2) (ys ++ ys2) = maxRun xs ys ++ maxRun xs2 ys2 := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases ys with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h
      rw [List.cons_append, List.cons_append, maxRun_cons, maxRun_cons,
        ih (ys := bs) (by omega), List.cons_append]

end GraphMinMax

end Yue
