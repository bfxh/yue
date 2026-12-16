import Yue.Basic

namespace Yue

section Rle

variable {α : Type} [DecidableEq α]

/-- 从 `x` 后面连续多少个元素仍等于 `x`，以及剥掉这一段后的剩余。 -/
def spanEq (x : α) : List α → Nat × List α
  | [] => (0, [])
  | y :: ys =>
      if y = x then
        let r := spanEq x ys
        (r.1 + 1, r.2)
      else
        (0, y :: ys)

/-- `spanEq` 返回的剩余不会比输入更长。 -/
theorem spanEq_length (x : α) (xs : List α) :
    (spanEq x xs).2.length ≤ xs.length := by
  induction xs with
  | nil => simp [spanEq]
  | cons y ys ih =>
      unfold spanEq
      split
      · simp only [List.length_cons]
        omega
      · simp

/-- `spanEq` 的基本性质：复制 `n` 个 `x` 再接剩余，恰好还原输入。 -/
theorem spanEq_spec (x : α) (xs : List α) :
    let r := spanEq x xs
    List.replicate r.1 x ++ r.2 = xs := by
  induction xs with
  | nil => simp [spanEq]
  | cons y ys ih =>
      unfold spanEq
      by_cases h : y = x
      · subst h
        simp only [ite_true]
        cases hsp : spanEq y ys with
        | mk n rest =>
            simp only [List.replicate_succ, List.cons_append]
            have hih : List.replicate n y ++ rest = ys := by
              simpa [hsp] using ih
            rw [hih]
      · simp [h]

/-- 游程编码：贪心取最长相同前缀，输出 `(长度, 值)` 列表。 -/
def runs : List α → List (Nat × α)
  | [] => []
  | x :: xs =>
      let r := spanEq x xs
      ((r.1 + 1, x) :: runs r.2)
termination_by xs => xs.length
decreasing_by
  have h := spanEq_length x xs
  simp_wf
  omega

/-- 展开游程列表：每个 `(n, x)` 复制成 `n` 个 `x`，再接上后面的展开。 -/
def expand : List (Nat × α) → List α
  | [] => []
  | (n, x) :: rest => List.replicate n x ++ expand rest

theorem expand_runs_aux (n : Nat) (xs : List α) (h : xs.length ≤ n) :
    expand (runs xs) = xs := by
  induction n generalizing xs with
  | zero =>
      have hz : xs.length = 0 := Nat.eq_zero_of_le_zero h
      have hnil : xs = [] := List.length_eq_zero_iff.mp hz
      subst hnil
      simp [runs, expand]
  | succ n ih =>
      cases xs with
      | nil => simp [runs, expand]
      | cons x xs =>
          simp only [runs]
          cases hsp : spanEq x xs with
          | mk m rest =>
              simp only [expand, List.replicate_succ, List.cons_append]
              have hrest : rest.length ≤ n := by
                have hlen := spanEq_length x xs
                rw [hsp] at hlen
                simp only [List.length_cons] at h
                exact Nat.le_trans hlen (Nat.le_of_succ_le_succ h)
              have hih : expand (runs rest) = rest := ih rest hrest
              have hspec : List.replicate m x ++ rest = xs := by
                have hs := spanEq_spec x xs
                rw [hsp] at hs
                exact hs
              rw [hih, hspec]

/-- 游程编码的往返定理：先编码再展开，得到原序列。 -/
theorem expand_runs (xs : List α) : expand (runs xs) = xs :=
  expand_runs_aux xs.length xs (Nat.le_refl _)

end Rle

end Yue
