namespace Yue

/-- Q1.30 的 1.0：2^30。 -/
def ONE : Int := 1073741824

/-- `absLe x b` 表示 `-b ≤ x ∧ x ≤ b`。 -/
def absLe (x b : Int) : Prop := -b ≤ x ∧ x ≤ b

theorem one_pos : (0 : Int) < ONE := by decide

/-- 两个有界样本相加，界翻倍。 -/
theorem absLe_add {a b : Int} {A B : Int}
    (ha : absLe a A) (hb : absLe b B) : absLe (a + b) (A + B) := by
  unfold absLe at *
  omega

/-- 三个有界样本相加，界乘三。 -/
theorem absLe_add3 {a b c : Int} {A B C : Int}
    (ha : absLe a A) (hb : absLe b B) (hc : absLe c C) :
    absLe (a + b + c) (A + B + C) := by
  unfold absLe at *
  omega

/-- 硬削波：低于 -ONE 取 -ONE，高于 ONE 取 ONE。 -/
def clip (x : Int) : Int :=
  if x < -ONE then -ONE else if x > ONE then ONE else x

theorem clip_neg_one : clip (-ONE) = -ONE := by decide

theorem clip_one : clip ONE = ONE := by decide

/-- 削波后的样本一定在 `[-ONE, ONE]` 内。 -/
theorem clip_bounds (x : Int) : absLe (clip x) ONE := by
  unfold clip
  split
  · unfold absLe; constructor <;> (simp only [ONE]; omega)
  · split
    · unfold absLe; constructor <;> (simp only [ONE] at *; omega)
    · unfold absLe; constructor <<;> (simp only [ONE] at *; omega)

/-- 削波是幂等的。 -/
theorem clip_idem (x : Int) : clip (clip x) = clip x := by
  by_cases h1 : x < -ONE
  · have hx : clip x = -ONE := by
      unfold clip
      simp [h1]
    rw [hx]
    exact clip_neg_one
  · by_cases h2 : x > ONE
    · have hx : clip x = ONE := by
        unfold clip
        simp [h1, h2]
      rw [hx]
      exact clip_one
    · have hx : clip x = x := by
        unfold clip
        simp [h1, h2]
      rw [hx]
      exact hx

/-- 三值状态。 -/
inductive TriState where
  | active
  | inactive
  | unknown
  deriving DecidableEq, Repr

end Yue
