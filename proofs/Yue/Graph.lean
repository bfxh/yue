import Yue.Basic

namespace Yue

/-- 两个自然数的较大者（避免依赖 Mathlib 的 max 引理）。 -/
def maxAB (a b : Nat) : Nat := if a < b then b else a

theorem le_maxAB_left (a b : Nat) : a ≤ maxAB a b := by
  unfold maxAB
  split <;> omega

theorem le_maxAB_right (a b : Nat) : b ≤ maxAB a b := by
  unfold maxAB
  split <;> omega

/-- 输入到达时刻列表的最大值。 -/
def maxList : List Nat → Nat
  | [] => 0
  | x :: xs => maxAB x (maxList xs)

theorem maxList_singleton (x : Nat) : maxList [x] = x := by
  change maxAB x 0 = x
  unfold maxAB
  split <;> omega

/-- 列表里每个元素都不超过 `maxList`。 -/
theorem le_maxList (x : Nat) (xs : List Nat) (hx : x ∈ xs) : x ≤ maxList xs := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
    simp only [List.mem_cons] at hx
    cases hx with
    | inl h =>
      rw [h]
      exact le_maxAB_left y (maxList ys)
    | inr h =>
      exact Nat.le_trans (ih h) (le_maxAB_right y (maxList ys))

/-- PDC 补齐：把每个到达时刻补到列表最大值，补齐后恰好等于最大值。 -/
theorem padList_aligns (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    x + (maxList xs - x) = maxList xs := by
  have hle := le_maxList x xs hx
  omega

/-- PDC 补齐量不超过该输入到达时刻本身的最大值界。 -/
theorem padList_le_max (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    maxList xs - x ≤ maxList xs := by
  have hle := le_maxList x xs hx
  omega

/-- 向上取整除法（分母为正）。 -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

/-- 到基准时刻 `t` 为止，速率 `n/d` 的节点应有的样本数。 -/
def samplesBefore (n d t : Nat) : Nat := ceilDiv (t * n) d

theorem samplesBefore_zero (n d : Nat) (hd : 0 < d) : samplesBefore n d 0 = 0 := by
  unfold samplesBefore ceilDiv
  have hlt : 0 * n + d - 1 < d := by omega
  exact Nat.div_eq_of_lt hlt

theorem samplesBefore_mono (n d t1 t2 : Nat) (hd : 0 < d) (ht : t1 ≤ t2) :
    samplesBefore n d t1 ≤ samplesBefore n d t2 := by
  unfold samplesBefore ceilDiv
  apply Nat.div_le_div_right
  have hmul : t1 * n ≤ t2 * n := Nat.mul_le_mul_right n ht
  omega

/-- 基准区间 `[t, t+len)` 在速率 `n/d` 下的样本数。 -/
def blockLen (n d t len : Nat) : Nat :=
  samplesBefore n d (t + len) - samplesBefore n d t

theorem blockLen_zero (n d t : Nat) : blockLen n d t 0 = 0 := by
  unfold blockLen
  have h : t + 0 = t := by omega
  rw [h]
  omega

theorem blockLen_add (n d t a b : Nat) (hd : 0 < d) :
    blockLen n d t a + blockLen n d (t + a) b = blockLen n d t (a + b) := by
  unfold blockLen
  have h1 : samplesBefore n d t ≤ samplesBefore n d (t + a) :=
    samplesBefore_mono n d t (t + a) hd (by omega)
  have h2 : samplesBefore n d (t + a) ≤ samplesBefore n d (t + a + b) :=
    samplesBefore_mono n d (t + a) (t + a + b) hd (by omega)
  have h3 : t + a + b = t + (a + b) := by omega
  rw [h3] at h2 ⊢
  omega

end Yue
