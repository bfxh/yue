import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Square` 节点的整数流式模型。

`squareStep` 对应 Rust `square_step`：单输入 Q31 平方（waveshaper）
`y[n] = sat((x[n] * x[n] + HALF) >> 30)`；`squareRun` 逐样本映射输入流
（对应同一无状态节点跨块连续调用 `process_block`）。

覆盖：
1. 数值安全：`x` 在 `[-ONE, ONE]` 时平方的绝对值不超过 `ONE^2`（平方本身非负），
   加四舍五入偏移后仍在 `i64` 范围内；输出恒非负、恒在 `[-ONE, ONE]` 与 `i32` 范围。
2. 语义：关于 0 对称 `squareStep (-x) = squareStep x`；`0 → 0`、`±ONE → ONE`、
   `HALF → ONE/4`（四舍五入）等边界值；输出个数保持、任意输出有界且非负、
   逐块拼接（`squareRun_append`）、输入取负结果不变与全零流保持。
-/

namespace Yue

section GraphSquare

/-- 单输入 Q31 平方单步输出：`clip ((x * x + HALF) / ONE)`，对应 Rust `square_step`。 -/
def squareStep (x : Int) : Int :=
  clip ((x * x + HALF) / ONE)

/-- 整数平方非负（任意整数）。 -/
theorem square_nonneg (x : Int) : 0 ≤ x * x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · have hn : 0 ≤ -x := by omega
    have h2 := Int.mul_nonneg hn hn
    rw [Int.neg_mul_neg] at h2
    exact h2

/-- 平方加四舍五入偏移非负。 -/
theorem squareAcc_nonneg (x : Int) : 0 ≤ x * x + HALF := by
  have h := square_nonneg x
  have hhalf : (0 : Int) ≤ HALF := by unfold HALF; decide
  omega

/-- 输出恒在 `[-ONE, ONE]`（对任意输入，无需值域假设）。 -/
theorem squareStep_bounds (x : Int) : absLe (squareStep x) ONE :=
  clip_bounds _

/-- 输出恒非负（平方经四舍五入与削波后不会变成负数）。 -/
theorem squareStep_nonneg (x : Int) : 0 ≤ squareStep x := by
  have hdiv : 0 ≤ (x * x + HALF) / ONE := by
    apply Int.ediv_nonneg (squareAcc_nonneg x)
    unfold ONE
    decide
  have hpos : (0 : Int) < ONE := one_pos
  unfold squareStep clip
  split
  · omega
  · split
    · omega
    · exact hdiv

/-- 输出不超过 `ONE`。 -/
theorem squareStep_le_one (x : Int) : squareStep x ≤ ONE :=
  (squareStep_bounds x).2

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem squareStep_fits_i32 (x : Int) :
    -(2 ^ 31 : Int) ≤ squareStep x ∧ squareStep x ≤ (2 ^ 31 : Int) - 1 := by
  have h := squareStep_bounds x
  unfold absLe at h
  unfold ONE at h
  omega

/-- 输入 `0` 输出 `0`。 -/
theorem squareStep_zero : squareStep 0 = 0 := by
  unfold squareStep HALF ONE
  decide

/-- 输入 `ONE` 输出 `ONE`。 -/
theorem squareStep_one : squareStep ONE = ONE := by
  unfold squareStep HALF ONE
  decide

/-- 输入 `-ONE` 输出 `ONE`。 -/
theorem squareStep_neg_one : squareStep (-ONE) = ONE := by
  unfold squareStep HALF ONE
  decide

/-- 输入 `HALF` 输出 `ONE / 4`（`2^29 * 2^29 / 2^30 = 2^28`，四舍五入偏移不改变商）。 -/
theorem squareStep_half : squareStep HALF = ONE / 4 := by
  unfold squareStep HALF ONE
  decide

/-- 关于 0 对称：`squareStep (-x) = squareStep x`。 -/
theorem squareStep_neg (x : Int) : squareStep (-x) = squareStep x := by
  unfold squareStep
  rw [Int.neg_mul_neg]

/-- `x` 在 `[-ONE, ONE]` 时平方不超过 `ONE^2`。 -/
theorem squareAcc_le_sq {x : Int} (hx : absLe x ONE) :
    x * x ≤ ONE * ONE := by
  have h0 : (0 : Int) ≤ ONE := by unfold ONE; decide
  have hx' : -ONE ≤ x ∧ x ≤ ONE := hx
  by_cases h : 0 ≤ x
  · exact Int.mul_le_mul hx'.2 hx'.2 h h0
  · have hn : 0 ≤ -x := by omega
    have hn1 : -x ≤ ONE := by omega
    have h2 : (-x) * (-x) ≤ ONE * ONE := Int.mul_le_mul hn1 hn1 hn h0
    rw [Int.neg_mul_neg] at h2
    exact h2

/-- `x` 在 `[-ONE, ONE]` 时平方的绝对值不超过 `ONE^2`。 -/
theorem squareAcc_absLe {x : Int} (hx : absLe x ONE) :
    absLe (x * x) (ONE * ONE) := by
  have hnn := square_nonneg x
  have hle := squareAcc_le_sq hx
  constructor <;> omega

/-- 值域内输入的平方加四舍五入偏移仍落在 `i64` 范围内（`2^60 + 2^29 < 2^63`）。 -/
theorem squareAcc_add_half_fits_i64 {x : Int} (hx : absLe x ONE) :
    -(2 ^ 63 : Int) ≤ x * x + HALF ∧ x * x + HALF ≤ (2 ^ 63 : Int) - 1 := by
  have h := squareAcc_absLe hx
  unfold absLe at h
  have hmax : (ONE * ONE : Int) + HALF ≤ 2 ^ 63 - 1 := by
    unfold ONE HALF
    decide
  have hhalf : (0 : Int) ≤ HALF := by unfold HALF; decide
  omega

/-- 逐样本映射输入流：对应无状态 `Op::Square` 节点跨块连续调用。 -/
def squareRun : List Int → List Int
  | [] => []
  | x :: xs => squareStep x :: squareRun xs

/-- 空输入流输出为空。 -/
theorem squareRun_nil : squareRun [] = [] := rfl

/-- 非空输入流展开一步。 -/
theorem squareRun_cons (x : Int) (xs : List Int) :
    squareRun (x :: xs) = squareStep x :: squareRun xs := rfl

/-- 输出个数等于输入个数。 -/
theorem squareRun_length (xs : List Int) : (squareRun xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [squareRun_cons, List.length_cons, List.length_cons, ih]

/-- 任意输出恒在 `[-ONE, ONE]`（无需输入值域假设）。 -/
theorem squareRun_bounded (xs : List Int) :
    ∀ out ∈ squareRun xs, absLe out ONE := by
  induction xs with
  | nil =>
    intro out h
    rw [squareRun_nil] at h
    simp at h
  | cons x xs ih =>
    intro out h
    rw [squareRun_cons] at h
    simp only [List.mem_cons] at h
    cases h with
    | inl h =>
      rw [h]
      exact squareStep_bounds x
    | inr h =>
      exact ih out h

/-- 任意输出恒非负。 -/
theorem squareRun_nonneg (xs : List Int) :
    ∀ out ∈ squareRun xs, 0 ≤ out := by
  induction xs with
  | nil =>
    intro out h
    rw [squareRun_nil] at h
    simp at h
  | cons x xs ih =>
    intro out h
    rw [squareRun_cons] at h
    simp only [List.mem_cons] at h
    cases h with
    | inl h =>
      rw [h]
      exact squareStep_nonneg x
    | inr h =>
      exact ih out h

/-- 逐块可拼接：`squareRun (xs ++ ys) = squareRun xs ++ squareRun ys`。 -/
theorem squareRun_append (xs ys : List Int) :
    squareRun (xs ++ ys) = squareRun xs ++ squareRun ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.cons_append, squareRun_cons, squareRun_cons, ih, List.cons_append]

/-- 输入流逐样本取负，输出流不变。 -/
theorem squareRun_neg (xs : List Int) :
    squareRun (xs.map (fun x => -x)) = squareRun xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons, squareRun_cons, squareRun_cons, squareStep_neg, ih]

/-- 全零输入流映射为全零输出流。 -/
theorem squareRun_replicate_zero (n : Nat) :
    squareRun (List.replicate n 0) = List.replicate n 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, squareRun_cons, squareStep_zero, ih]

/-- 单样本输入流输出单样本结果。 -/
theorem squareRun_single (x : Int) : squareRun [x] = [squareStep x] := rfl

end GraphSquare

end Yue
