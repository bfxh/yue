module

public import Fir.M2

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Rust names this format Q31, but its unit is 2^30, not 2^31. -/
def scale : ℝ := 1073741824
def unitErr : ℝ := 1 / (2 * scale)
def decode (z : ℤ) : ℝ := (z : ℝ) / scale
def clip (x : ℝ) := min (max x (-1)) 1
def clampQ (z : ℤ) := min (max z (-1073741824)) 1073741824
def away (x : ℝ) : ℤ := if x < 0 then -⌊-x+1/2⌋ else ⌊x+1/2⌋
def quant (x : ℝ) : ℤ := clampQ (away (x * scale))

theorem clip_lip (x y : ℝ) : |clip x - clip y| ≤ |x-y| := by
  unfold clip
  apply (abs_min_sub_min_le_max _ _ _ _).trans
  rw [sub_self, abs_zero, max_eq_left (abs_nonneg _)]
  exact abs_max_sub_max_le_abs _ _ _

theorem decode_clip (z : ℤ) : decode (clampQ z) = clip (decode z) := by
  have h : Monotone decode := by
    intro x y hxy
    unfold decode scale
    gcongr
  unfold clampQ clip
  rw [h.map_min, h.map_max]
  norm_num [decode, scale]

private theorem half (x : ℝ) : |(⌊x+1/2⌋ : ℝ) - x| ≤ 1/2 := by
  exact abs_le.mpr ⟨by linarith [Int.lt_floor_add_one (x+1/2)],
    by linarith [Int.floor_le (x+1/2)]⟩

/-- Coefficient ties go away from zero, including negative ties. -/
theorem away_half (x : ℝ) : |(away x : ℝ) - x| ≤ 1/2 := by
  unfold away
  split
  · rw [Int.cast_neg, show -(⌊-x+1/2⌋ : ℝ) - x = -((⌊-x+1/2⌋ : ℝ) - -x) by ring, abs_neg]
    exact half (-x)
  · exact half x

/-- If the design tap is in [-1,1], saturation costs no extra error even if
    the computed pre-quantization value is outside the interval. -/
theorem quant_error {x y e : ℝ} (hy : |y| ≤ 1) (hx : |x-y| ≤ e) :
    |decode (quant x) - y| ≤ e + unitErr := by
  have he : |decode (away (x * scale)) - x| ≤ unitErr := by
    have hh := away_half (x * scale)
    unfold unitErr decode
    rw [abs_le] at hh ⊢
    unfold scale at hh ⊢
    constructor <;> linarith
  have hcy : clip y = y := by
    unfold clip
    rw [max_eq_left (abs_le.mp hy).1, min_eq_left (abs_le.mp hy).2]
  rw [quant, decode_clip, ← hcy]
  apply (clip_lip _ _).trans
  linarith [abs_sub_le (decode (away (x * scale))) x y]

/-- The final signed shift rounds half toward +∞, *not* away from zero. -/
def shifted (A : ℤ) : ℤ := (A + 536870912) / 1073741824

/-- Exact integer division, all signs; half an output LSB after decoding. -/
theorem shift_error (A : ℤ) : |decode (shifted A) - (A:ℝ) / scale^2| ≤ unitErr := by
  have hl : -536870912 ≤ shifted A * 1073741824 - A := by unfold shifted; omega
  have hu : shifted A * 1073741824 - A ≤ 536870912 := by unfold shifted; omega
  have hl' : (-536870912:ℝ) ≤ (shifted A:ℝ) * 1073741824 - A := by exact_mod_cast hl
  have hu' : (shifted A:ℝ) * 1073741824 - A ≤ 536870912 := by exact_mod_cast hu
  unfold decode unitErr scale
  rw [abs_le]
  constructor <;> linarith

/-- Error budget for rounded prototype P, window W, and final product. -/
def fpBudget (ep ew em : ℝ) := ep + (1+ep)*ew + em

/-- Absolute input budgets include argument formation, range reduction, and
    the degree-23 polynomial. No claim about an unmodelled platform is needed. -/
theorem raw_error {p w pF wF raw ep ew em : ℝ} (hp : |p| ≤ 1) (hw : |w| ≤ 1)
    (hpF : |pF-p| ≤ ep) (hwF : |wF-w| ≤ ew) (hm : |raw-pF*wF| ≤ em) :
    |raw-p*w| ≤ fpBudget ep ew em := by
  have hpf : |pF| ≤ 1+ep := by linarith [abs_sub_abs_le_abs_sub pF p]
  have h1 : |(pF-p)*w| ≤ ep := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) hw).trans hpF
  have h2 : |pF*(wF-w)| ≤ (1+ep)*ew := by
    rw [abs_mul]
    exact mul_le_mul hpf hwF (abs_nonneg _) ((abs_nonneg _).trans hpf)
  have he : raw-p*w = (pF-p)*w + pF*(wF-w) + (raw-pF*wF) := by ring
  rw [he]
  exact (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add h1 h2)) hm)

/-- Uniform bound needed for saturation and for the floating product rule. -/
theorem proto_bound {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1) (x : ℝ) : |proto β x| ≤ 1 := by
  rw [proto, abs_mul, abs_of_nonneg hb.1]
  exact (mul_le_of_le_one_right hb.1 (Real.abs_sinc_le_one _)).trans hb.2

theorem window_abs (t : ℝ) : |window t| ≤ 1 := by
  rw [abs_of_nonneg (window_bounds t).1]; exact (window_bounds t).2

theorem black_abs {β : ℝ} (hb : β ∈ Set.Icc (0:ℝ) 1) (K : ℕ) (a : ℝ) (j : ℕ) :
    |black K a β j| ≤ 1 := by
  rw [black, abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (window_abs _)).trans (proto_bound hb _)

end Fir
