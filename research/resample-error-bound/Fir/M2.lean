module

public import Fir.M1

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

open Filter Topology

/-- 0 ≤ W ≤ 1 including the two zero extensions. The inner polynomial is
    (1+cos πt)(17+8 cos πt)/50, so cancellation cannot make it negative. -/
theorem window_bounds (t : ℝ) : window t ∈ Set.Icc (0:ℝ) 1 := by
  unfold window
  split
  · unfold inside
    constructor
    · rw [mul_assoc 2 π t, Real.cos_two_mul]
      have hc := Real.neg_one_le_cos (π*t)
      nlinarith [mul_nonneg (show 0 ≤ 1 + Real.cos (π*t) by linarith)
        (show 0 ≤ 17 + 8*Real.cos (π*t) by linarith)]
    · linarith [Real.cos_le_one (π*t), Real.cos_le_one (2*π*t)]
  · exact ⟨le_rfl, zero_le_one⟩

def slopeW (t : ℝ) := -(π/2 * Real.sin (π*t)) - 4*π/25 * Real.sin (2*π*t)

private theorem inside_deriv (t : ℝ) : HasDerivAt inside (slopeW t) t := by
  have h := hasDerivAt_id' t
  convert ((((h.const_mul π).cos.div_const 2).const_add (21/50)).add
    (((h.const_mul (2*π)).cos).const_mul (2/25))) using 1
  · rfl
  · unfold slopeW; ring

private theorem endpoint {t : ℝ} (ht : |t| = 1) : HasDerivAt window 0 t := by
  have zz : inside t = 0 ∧ slopeW t = 0 := by
    rcases eq_or_eq_neg_of_abs_eq (by simpa using ht : |t| = |(1:ℝ)|) with h | h <;>
      rw [h] <;> norm_num [inside, slopeW, Real.cos_two_pi, Real.sin_two_pi]
  have hd := inside_deriv t
  rw [zz.2, hasDerivAt_iff_isLittleO] at hd
  rw [hasDerivAt_iff_isLittleO]
  refine Asymptotics.IsLittleO.of_bound fun c hc => ?_
  filter_upwards [hd.bound hc] with y hy
  have wt : window t = 0 := by simp [window, ht]
  simp only [wt, sub_zero, smul_zero]
  simp only [zz.1, sub_zero, smul_zero] at hy
  unfold window
  split
  · exact hy
  · rw [norm_zero]; exact mul_nonneg hc.le (norm_nonneg _)

/-- Exact derivative on the open support; both junctions also have slope zero. -/
theorem window_deriv (t : ℝ) :
    HasDerivAt window (if |t| < 1 then slopeW t else 0) t := by
  rcases lt_trichotomy |t| 1 with hi | he | ho
  · rw [ite_eq_left hi]
    apply (inside_deriv t).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (gt_mem_nhds hi)] with y hy
    exact ite_eq_left hy
  · rw [ite_eq_right (not_lt.mpr he.ge)]
    exact endpoint he
  · rw [ite_eq_right ho.not_gt]
    apply (hasDerivAt_const t (0:ℝ)).congr_of_eventuallyEq
    filter_upwards [continuous_abs.continuousAt.eventually (lt_mem_nhds ho)] with y hy
    exact ite_eq_right (not_lt.mpr (le_of_lt hy))

/-- Dimensionless window coordinate. Physical slope gains a factor 1/(K+1). -/
theorem slope_bound (t : ℝ) : |deriv window t| ≤ 33*π/50 := by
  rw [(window_deriv t).deriv]
  split
  · unfold slopeW
    refine (abs_sub _ _).trans ?_
    rw [abs_neg, abs_mul, abs_mul, abs_of_pos (show 0 < π/2 by positivity),
      abs_of_pos (show 0 < 4*π/25 by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (π*t)) Real.pi_pos.le,
      mul_le_mul_of_nonneg_left (Real.abs_sin_le_one (2*π*t)) Real.pi_pos.le]
  · rw [abs_zero]; positivity

/-- Absolute ripple (not dB) and stop magnitude on closed cells. -/
theorem blackman_band {K : ℕ} {a β v r ω : ℝ}
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    (Pass β ω → |‖H K a (black K a β) ω‖ - 1| ≤ E K a (black K a β) 1 v r) ∧
    (Stop β ω → ‖H K a (black K a β) ω‖ ≤ E K a (black K a β) 0 v r) := by
  constructor
  · intro _
    simpa only [norm_one] using (abs_norm_sub_norm_le _ _).trans
      (cell_bound (black K a β) 1 ha hr hw)
  · intro _
    simpa only [sub_zero] using cell_bound (black K a β) 0 ha hr hw

/-- Residual log-phase slope in input samples. A strict margin E < 1 excludes zeros. -/
theorem phase_slope {K : ℕ} {a ω e : ℝ} {h : ℕ → ℝ}
    (he : ‖H K a h ω - 1‖ ≤ e) (h1 : e < 1) :
    H K a h ω ≠ 0 ∧ |(D K a h ω / H K a h ω).im| ≤ ‖D K a h ω‖ / (1-e) := by
  have ha := (abs_norm_sub_norm_le _ _).trans he
  rw [norm_one] at ha
  have hb : 1-e ≤ ‖H K a h ω‖ := by linarith [(abs_le.mp ha).1]
  have hpos := sub_pos.mpr h1
  refine ⟨norm_pos_iff.mp (lt_of_lt_of_le hpos hb), (Complex.abs_im_le_norm _).trans ?_⟩
  rw [norm_div]
  exact div_le_div_of_nonneg_left (norm_nonneg _) hpos hb

/-- Angular offsets of the two Blackman cosines. -/
def step (K : ℕ) : ℝ := π / (K + 1 : ℝ)

private theorem cos_pair (t : ℝ) :
    (↑(Real.cos t) : ℂ) = (cis t + cis (-t)) / 2 := by
  rw [Complex.ofReal_cos, Complex.cos, cis, cis, Complex.ofReal_neg]

/-- Exact frequency translation, with both signs of each cosine. -/
theorem translation {K : ℕ} {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (β ω : ℝ) :
    let R := H K a (rect K a β)
    let s := step K
    H K a (black K a β) ω =
      21/50 * R ω + 1/4 * (R (ω+s) + R (ω-s)) + 1/25 * (R (ω+2*s) + R (ω-2*s)) := by
  dsimp only [H]
  simp only [mul_add, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  have ht : |offset K a j / (K+1 : ℝ)| < 1 := by
    rw [abs_div, abs_of_pos (show 0 < (K:ℝ)+1 by positivity), div_lt_one (by positivity)]
    exact offset_lt ha hj
  have t1 : π * (offset K a j / (K + 1 : ℝ)) = step K * offset K a j := by
    unfold step; ring
  have t2 : 2*π * (offset K a j / (K + 1 : ℝ)) = 2*step K * offset K a j := by
    unfold step; ring
  unfold term black window
  rw [ite_eq_left ht, inside, t1, t2]
  simp only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_div,
    Complex.ofReal_ofNat, cos_pair, sub_eq_add_neg, add_mul, neg_mul, cis_add]
  ring

/-- M1 at the five translated cell centres; the same target b is used even
    for shifts near the transition. No regularity or decay assumption. -/
theorem shifted_bound {K : ℕ} {a β v r ω : ℝ} (b : ℂ)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    let F := fun u => E K a (rect K a β) b u r
    let s := step K
    ‖H K a (black K a β) ω - b‖ ≤
      21/50 * F v + 1/4 * (F (v+s) + F (v-s)) + 1/25 * (F (v+2*s) + F (v-2*s)) := by
  let s := step K
  let R := H K a (rect K a β)
  have hb (u z : ℝ) (h : |u-z| ≤ r) := cell_bound (rect K a β) b ha hr h
  have hp (t : ℝ) := hb (ω+t) (v+t) (by rwa [add_sub_add_right_eq_sub])
  have hm (t : ℝ) := hb (ω-t) (v-t) (by rwa [sub_sub_sub_cancel_right])
  have ht : H K a (black K a β) ω - b =
      21/50 * (R ω - b) + 1/4 * ((R (ω+s)-b) + (R (ω-s)-b)) +
        1/25 * ((R (ω+2*s)-b) + (R (ω-2*s)-b)) := by
    rw [translation ha]; dsimp [R, s]; ring
  dsimp only
  rw [ht]
  refine (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans (add_le_add ?_ ?_)) ?_)
  · rw [norm_mul, show ‖(21:ℂ)/50‖ = 21/50 by norm_num [norm_div]]
    exact mul_le_mul_of_nonneg_left (hb ω v hw) (by norm_num)
  · rw [norm_mul, show ‖(1:ℂ)/4‖ = 1/4 by norm_num [norm_div]]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hp s) (hm s)))
      (by norm_num)
  · rw [norm_mul, show ‖(1:ℂ)/25‖ = 1/25 by norm_num [norm_div]]
    exact mul_le_mul_of_nonneg_left ((norm_add_le _ _).trans (add_le_add (hp (2*s)) (hm (2*s))))
      (by norm_num)

/-- Uniform log-phase slope error over a cell in input samples. E < 1 is
    essential to rule out zeros. The factor 2 uses ‖exp z - 1‖ ≤ 2‖z‖ for ‖z‖ ≤ 1. -/
theorem slope_cell {K : ℕ} {a ω v r : ℝ} (h : ℕ → ℝ)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r)
    (he : E K a h 1 v r < 1) :
    |(D K a h ω / H K a h ω).im| ≤
      (‖D K a h v‖ + 2*r*moment K a h) / (1-E K a h 1 v r) := by
  have hD : ‖D K a h ω - D K a h v‖ ≤ 2*r*moment K a h := by
    unfold D moment
    rw [← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    let x := offset K a j
    have hs : |ω-v| * |x| ≤ 1 :=
      (mul_le_mul hw (offset_lt ha hj).le (abs_nonneg _) ((abs_nonneg _).trans hw)).trans hr
    have h1 : ‖cis (ω*x) - cis (v*x)‖ ≤ 2 * (r * |x|) := by
      rw [show ω*x = v*x + (ω-v)*x by ring, cis_add, ← mul_sub_one, norm_mul, norm_cis, one_mul]
      have hz : ‖(↑((ω-v)*x) : ℂ) * Complex.I‖ = |ω-v| * |x| := by
        rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      apply (Complex.norm_exp_sub_one_le (hz.trans_le hs)).trans
      rw [hz]; gcongr
    unfold term
    rw [← sub_mul, ← mul_sub, norm_mul, norm_mul, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (abs_nonneg _))
      (abs_nonneg _)).trans ?_
    change |h j| * (2 * (r * |x|)) * |x| ≤ 2*r*(|h j| * x^2)
    rw [show |h j| * (2 * (r * |x|)) * |x| = 2*r*(|h j| * |x|^2) by ring, sq_abs]
  apply (phase_slope (cell_bound h 1 ha hr hw) he).2.trans
  apply div_le_div_of_nonneg_right _ (sub_pos.mpr he).le
  linarith [norm_sub_norm_le (D K a h ω) (D K a h v)]

end Fir
