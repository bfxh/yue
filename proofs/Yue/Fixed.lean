import Yue.Mix

/-!
`Q31` 饱和加与增益的整数模型：在 `Yue.Mix.satAdd` 的基础上补 `Q31::saturating_add`
的零元、满幅饱和、非结合性见证，并给出 `Q31::gain` 的整数模型 `gainQ` 及其
值域、零增益与单位增益性质。
只覆盖整数运算，不涉及 `f32` 转换、`NaN` 或 Rust 溢出路径。
-/

namespace Yue

/-- 值域内的数经过 `clip` 不变。 -/
theorem clip_eq_self_of_absLe {x : Int} (h : absLe x ONE) : clip x = x := by
  unfold clip
  unfold absLe at h
  by_cases hlt : x < -ONE
  · omega
  · by_cases hgt : x > ONE
    · omega
    · simp [hlt, hgt]

/-- 值域内的样本加零等于自身。 -/
theorem satAdd_zero_of_absLe {a : Int} (h : absLe a ONE) : satAdd a 0 = a := by
  unfold satAdd
  rw [Int.add_zero, clip_eq_self_of_absLe h]

/-- 和达到上满幅时饱和到 `ONE`。 -/
theorem satAdd_eq_one_of_ge {a b : Int} (h : ONE ≤ a + b) : satAdd a b = ONE := by
  have hpos : (0 : Int) < ONE := one_pos
  unfold satAdd clip
  by_cases hgt : a + b > ONE
  · have hnotlt : ¬ a + b < -ONE := by omega
    simp [hnotlt, hgt]
  · have heq : a + b = ONE := by omega
    rw [heq]
    exact clip_one

/-- 和达到下满幅时饱和到 `-ONE`。 -/
theorem satAdd_eq_neg_one_of_le {a b : Int} (h : a + b ≤ -ONE) : satAdd a b = -ONE := by
  have hpos : (0 : Int) < ONE := one_pos
  unfold satAdd clip
  by_cases hlt : a + b < -ONE
  · simp [hlt]
  · have heq : a + b = -ONE := by omega
    rw [heq]
    exact clip_neg_one

/-- 正满幅加正满幅仍是正满幅。 -/
theorem satAdd_max_max : satAdd ONE ONE = ONE := by
  apply satAdd_eq_one_of_ge
  simp only [ONE]
  omega

/-- 负满幅加负满幅仍是负满幅。 -/
theorem satAdd_min_min : satAdd (-ONE) (-ONE) = -ONE := by
  apply satAdd_eq_neg_one_of_le
  simp only [ONE]
  omega

/-- 负满幅加正满幅得到静音。 -/
theorem satAdd_min_max : satAdd (-ONE) ONE = 0 := by
  unfold satAdd clip ONE
  decide

/-- 饱和加不满足结合律：先饱和再加 `-ONE` 会丢失被截掉的幅度。 -/
theorem satAdd_not_assoc :
    satAdd (satAdd ONE ONE) (-ONE) ≠ satAdd ONE (satAdd ONE (-ONE)) := by
  have hleft : satAdd (satAdd ONE ONE) (-ONE) = 0 := by
    rw [satAdd_max_max]
    exact satAdd_min_max
  have hright : satAdd ONE (satAdd ONE (-ONE)) = ONE := by
    have h0 : satAdd ONE (-ONE) = 0 := by
      rw [satAdd_comm]
      exact satAdd_min_max
    rw [h0]
    exact satAdd_zero_of_absLe (by
      unfold absLe
      simp only [ONE]
      omega)
  rw [hleft, hright]
  decide

/-- 四舍五入偏移 `2^29`。 -/
def HALF : Int := 536870912

/-- Q1.30 增益：`clip ((a * g + 2^29) / 2^30)`，整除在 `Int` 中向下取整，
对应 Rust 的算术右移 `>> 30`。 -/
def gainQ (a g : Int) : Int := clip ((a * g + HALF) / ONE)

/-- 增益输出恒在 `[-ONE, ONE]`。 -/
theorem gainQ_bounds (a g : Int) : absLe (gainQ a g) ONE :=
  clip_bounds _

/-- 乘以零增益得到静音。 -/
theorem gainQ_zero_gain (a : Int) : gainQ a 0 = 0 := by
  unfold gainQ
  have hdiv : (a * 0 + HALF) / ONE = 0 := by
    unfold HALF ONE
    rw [Int.mul_zero, Int.zero_add]
    decide
  rw [hdiv]
  unfold clip
  decide

/-- 乘以正满幅（单位增益）在值域内保持原样本。 -/
theorem gainQ_one {a : Int} (h : absLe a ONE) : gainQ a ONE = a := by
  unfold gainQ
  have hdiv : (a * ONE + HALF) / ONE = a := by
    unfold HALF ONE
    rw [Int.add_comm]
    rw [Int.add_mul_ediv_right 536870912 a (by decide : (1073741824 : Int) ≠ 0)]
    rw [show (536870912 : Int) / 1073741824 = 0 by decide]
    rw [Int.zero_add]
  rw [hdiv, clip_eq_self_of_absLe h]

end Yue
