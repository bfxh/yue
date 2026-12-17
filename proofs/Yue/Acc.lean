import Yue.Fixed

/-!
`mix` 的实际 `i64` 累加器安全模型：每条贡献经 Q1.30 增益后仍落在 `[-ONE, ONE]`，
64 条贡献之和的绝对值不超过 `64 * ONE = 2^36`，严格小于 `2^63`，因此 `i64`
累加不会溢出。只覆盖整数模型，不涉及 Rust `i64` 算术溢出语义或浮点转换。
-/

namespace Yue

/-- 单调放缩 `absLe` 的界。 -/
theorem absLe_mono {x B C : Int} (h : absLe x B) (hBC : B ≤ C) : absLe x C := by
  unfold absLe at h ⊢
  constructor <;> omega

/-- 两个 `[-A, A]`、`[-B, B]` 区间内的数之积落在 `[-A*B, A*B]`。 -/
theorem absLe_mul {a b A B : Int} (hA : 0 ≤ A)
    (ha : absLe a A) (hb : absLe b B) : absLe (a * b) (A * B) := by
  unfold absLe at ha hb ⊢
  constructor
  · by_cases hbnonneg : 0 ≤ b
    · have h1 : (-A) * b ≤ a * b :=
        Int.mul_le_mul_of_nonneg_right (by omega) hbnonneg
      have h2 : (-A) * B ≤ (-A) * b :=
        Int.mul_le_mul_of_nonpos_left (by omega) hb.2
      have h3 : -(A * B) = (-A) * B := (Int.neg_mul A B).symm
      omega
    · have hbneg : b ≤ 0 := by omega
      have h1 : A * b ≤ a * b :=
        Int.mul_le_mul_of_nonpos_right ha.2 hbneg
      have h2 : A * (-B) ≤ A * b :=
        Int.mul_le_mul_of_nonneg_left hb.1 hA
      have h3 : -(A * B) = A * (-B) := by
        rw [Int.mul_neg]
      omega
  · by_cases hbnonneg : 0 ≤ b
    · have h1 : a * b ≤ A * b :=
        Int.mul_le_mul_of_nonneg_right ha.2 hbnonneg
      have h2 : A * b ≤ A * B :=
        Int.mul_le_mul_of_nonneg_left hb.2 hA
      omega
    · have hbneg : b ≤ 0 := by omega
      have h1 : a * b ≤ (-A) * b := by
        have := Int.mul_le_mul_of_nonpos_right ha.1 hbneg
        omega
      have h2 : (-A) * b ≤ (-A) * (-B) := by
        have := Int.mul_le_mul_of_nonpos_left (by omega : -A ≤ 0) (by omega : -B ≤ b)
        -- this : (-A) * b ≤ (-A) * (-B)
        exact this
      have h3 : A * B = (-A) * (-B) := by
        rw [Int.neg_mul, Int.mul_neg, Int.neg_neg]
      omega

/-- Q1.30 增益的未削波商仍落在 `[-ONE, ONE]`。 -/
theorem rawGain_bounds {a g : Int} (ha : absLe a ONE) (hg : absLe g ONE) :
    absLe ((a * g + HALF) / ONE) ONE := by
  have hprod : absLe (a * g) (ONE * ONE) :=
    absLe_mul (by unfold ONE; decide) ha hg
  have hpos : (0 : Int) < ONE := one_pos
  have hhalf_pos : 0 < HALF := by unfold HALF; decide
  have hhalf_lt : HALF < ONE := by unfold HALF ONE; decide
  unfold absLe at hprod ⊢
  constructor
  · rw [Int.le_ediv_iff_mul_le hpos]
    have hlow : -(ONE * ONE) ≤ a * g := hprod.1
    have hneg : (-ONE) * ONE = -(ONE * ONE) := Int.neg_mul ONE ONE
    omega
  · rw [Int.ediv_le_iff_le_mul hpos]
    have hhi : a * g ≤ ONE * ONE := hprod.2
    omega

/-- 在合法输入范围内，`gainQ` 的出口削波是恒等，等于 Rust 的算术右移公式。 -/
theorem gainQ_eq_raw {a g : Int} (ha : absLe a ONE) (hg : absLe g ONE) :
    gainQ a g = (a * g + HALF) / ONE := by
  unfold gainQ
  exact clip_eq_self_of_absLe (rawGain_bounds ha hg)

/-- 总线求和模型：按列表顺序相加（对应 `i64` 累加器）。 -/
def sumQ : List Int → Int
  | [] => 0
  | x :: xs => x + sumQ xs

/-- 任意个 `[-ONE, ONE]` 贡献之和的绝对值不超过 `长度 * ONE`。 -/
theorem sumQ_bounds (xs : List Int) (hx : ∀ x ∈ xs, absLe x ONE) :
    absLe (sumQ xs) (xs.length * ONE) := by
  induction xs with
  | nil =>
    unfold sumQ absLe
    decide
  | cons x xs ih =>
    have hxhead : absLe x ONE := hx x (by simp)
    have hxtail : ∀ y ∈ xs, absLe y ONE := by
      intro y hy
      exact hx y (by simp [hy])
    have h1 : absLe (x + sumQ xs) (ONE + xs.length * ONE) :=
      absLe_add hxhead (ih hxtail)
    have e : ONE + (xs.length : Int) * ONE = ((x :: xs).length : Int) * ONE := by
      show ONE + (xs.length : Int) * ONE = ((xs.length + 1 : Nat) : Int) * ONE
      rw [Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul, Int.add_comm]
    rw [e] at h1
    exact h1

/-- 最多 64 路贡献时，累加器绝对值不超过 `64 * ONE`。 -/
theorem sumQ_fits_64 (xs : List Int) (hlen : xs.length ≤ 64)
    (hx : ∀ x ∈ xs, absLe x ONE) :
    absLe (sumQ xs) (64 * ONE) := by
  have h := sumQ_bounds xs hx
  apply absLe_mono h
  have hlen' : (xs.length : Int) ≤ 64 := by exact_mod_cast hlen
  exact Int.mul_le_mul_of_nonneg_right hlen' (by unfold ONE; decide)

/-- `64 * ONE = 2^36`，与 `i64` 两端都有巨大余量。 -/
theorem mix_i64_headroom :
    -(9223372036854775808 : Int) < -(64 * ONE) ∧
      (64 * ONE) < 9223372036854775808 := by
  unfold ONE
  decide

/-- 最多 64 路贡献时，实际 `i64` 累加器的值严格落在 `i64` 范围内。 -/
theorem sumQ_in_i64 (xs : List Int) (hlen : xs.length ≤ 64)
    (hx : ∀ x ∈ xs, absLe x ONE) :
    -(9223372036854775808 : Int) < sumQ xs ∧
      sumQ xs < 9223372036854775808 := by
  have h := sumQ_fits_64 xs hlen hx
  have hr := mix_i64_headroom
  unfold absLe at h
  omega

end Yue
