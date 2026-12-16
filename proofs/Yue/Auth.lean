import Yue.Basic

namespace Yue

/-- 标签比较的失配累加器（常数时间比较的整数模型）：
    对应位置相等不改变累加器，不等加一；长度不一致在尾部再加一。 -/
def ctEqAux : Nat → List Nat → List Nat → Nat
  | acc, [], [] => acc
  | acc, x :: xs, y :: ys =>
      ctEqAux (if x = y then acc else acc + 1) xs ys
  | acc, _, _ => acc + 1

/-- 累加器为 0 当且仅当初始累加器为 0 且两列表相等（对任意初始值更强）。 -/
theorem ctEqAux_eq_zero_imp (acc : Nat) (xs ys : List Nat) :
    ctEqAux acc xs ys = 0 → acc = 0 ∧ xs = ys := by
  induction xs generalizing acc ys with
  | nil =>
      cases ys with
      | nil =>
          intro h
          simp only [ctEqAux] at h
          exact ⟨h, rfl⟩
      | cons y ys =>
          intro h
          simp only [ctEqAux] at h
          omega
  | cons x xs ih =>
      cases ys with
      | nil =>
          intro h
          simp only [ctEqAux] at h
          omega
      | cons y ys =>
          intro h
          by_cases heq : x = y
          · simp only [ctEqAux, heq, ↓reduceIte] at h
            have ih' := ih acc ys h
            exact ⟨ih'.1, by rw [heq, ih'.2]⟩
          · have hne : (x = y) = False := eq_false heq
            simp only [ctEqAux, hne, ↓reduceIte] at h
            have ih' := ih (acc + 1) ys h
            omega

/-- 常数时间比较的模型：失配累加器为 0 当且仅当两个字节序列相等。 -/
theorem ctEqAux_zero_iff (xs ys : List Nat) : ctEqAux 0 xs ys = 0 ↔ xs = ys := by
  constructor
  · intro h
    exact (ctEqAux_eq_zero_imp 0 xs ys h).2
  · intro h
    subst h
    induction xs with
    | nil => simp only [ctEqAux]
    | cons x xs ih =>
        simp only [ctEqAux, ↓reduceIte]
        exact ih

/-- 校验函数：返回 `true` 当且仅当累加器归零。 -/
def verifyTag (tag expected : List Nat) : Bool :=
  ctEqAux 0 tag expected == 0

/-- 标签校验通过当且仅当标签与期望逐字节相等。 -/
theorem verifyTag_iff (tag expected : List Nat) :
    verifyTag tag expected = true ↔ tag = expected := by
  unfold verifyTag
  rw [beq_iff_eq]
  exact ctEqAux_zero_iff tag expected

/-- 每个标签与自身比较都通过。 -/
theorem ctEqAux_self_zero (xs : List Nat) : ctEqAux 0 xs xs = 0 :=
  (ctEqAux_zero_iff xs xs).2 rfl

end Yue
