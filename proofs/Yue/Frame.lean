import Yue.Basic

namespace Yue

section Frame

variable {α : Type}

/-- 把列表按容量 `cap` 切成若干块，`fuel` 保证递归终止。 -/
def splitFuel (cap : Nat) : Nat → List α → List (List α)
  | 0, _ => []
  | _, [] => []
  | fuel + 1, xs => xs.take cap :: splitFuel cap fuel (xs.drop cap)

/-- 固定帧长分包：按 `cap` 切块，燃料取输入长度。 -/
def splitFrames (cap : Nat) (xs : List α) : List (List α) :=
  splitFuel cap xs.length xs

/-- 在燃料足够且 `cap > 0` 时，切块后按顺序拼接还原原列表。 -/
theorem splitFuel_flatten (cap fuel : Nat) (xs : List α) (hcap : 0 < cap)
    (hfuel : xs.length ≤ fuel) :
    (splitFuel cap fuel xs).flatten = xs := by
  induction fuel generalizing xs with
  | zero =>
      have hlen : xs.length = 0 := Nat.eq_zero_of_le_zero hfuel
      have hnil : xs = [] := List.length_eq_zero_iff.mp hlen
      subst hnil
      simp [splitFuel]
  | succ fuel ih =>
      cases xs with
      | nil => simp [splitFuel]
      | cons x xs =>
          cases cap with
          | zero => omega
          | succ c =>
              simp only [splitFuel, List.flatten_cons]
              have hdrop : (List.drop (c + 1) (x :: xs)).length ≤ fuel := by
                rw [List.length_drop]
                simp only [List.length_cons] at hfuel ⊢
                omega
              have hrec :
                  (splitFuel (c + 1) fuel (List.drop (c + 1) (x :: xs))).flatten =
                    List.drop (c + 1) (x :: xs) :=
                ih (List.drop (c + 1) (x :: xs)) hdrop
              rw [hrec, List.take_append_drop]

/-- 固定帧长分包的往返定理：拆帧再拼接等于原序列。 -/
theorem splitFrames_flatten (cap : Nat) (xs : List α) (hcap : 0 < cap) :
    (splitFrames cap xs).flatten = xs :=
  splitFuel_flatten cap xs.length xs hcap (Nat.le_refl _)

/-- 32 位帧序号的下一个值（回绕）。 -/
def nextIndex (i : Nat) : Nat := (i + 1) % 4294967296

/-- 未到最大值时，下一序号就是 `i + 1`，不丢失也不提前回绕。 -/
theorem nextIndex_step (i : Nat) (hi : i < 4294967295) :
    nextIndex i = i + 1 := by
  unfold nextIndex
  apply Nat.mod_eq_of_lt
  omega

/-- 最大序号之后回绕到 0。 -/
theorem nextIndex_wraps : nextIndex 4294967295 = 0 := by
  decide

end Frame

end Yue