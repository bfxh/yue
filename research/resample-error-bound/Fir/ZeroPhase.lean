module

public import Fir.Dirichlet

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

private def tap (β ω x : ℝ) : ℂ := ↑(proto β x) * cis (ω*x)

private theorem pair {β x : ℝ} (hb : 0 < β) (hx : 0 < x) (ω : ℝ) :
    tap β ω x + tap β ω (-x) =
      ↑((Real.sin (x*(π*β+ω))/x + Real.sin (x*(π*β-ω))/x)/π) := by
  have hc : cis (ω*x) + cis (-(ω*x)) = 2 * (Real.cos (ω*x):ℂ) := by
    rw [Complex.ofReal_cos, Complex.cos, cis, cis, Complex.ofReal_neg]; ring
  have hr : proto β x * (2 * Real.cos (ω*x)) =
      (Real.sin (x*(π*β+ω))/x + Real.sin (x*(π*β-ω))/x)/π := by
    rw [proto, Real.sinc_of_ne_zero (by positivity), ← add_div, Real.sin_add_sin,
      show (x*(π*β+ω)+x*(π*β-ω))/2 = π*β*x by ring,
      show (x*(π*β+ω)-x*(π*β-ω))/2 = ω*x by ring]
    field_simp
  unfold tap
  rw [show proto β (-x) = proto β x by simp [proto, mul_neg], mul_neg, ← mul_add, hc, ← hr]
  push_cast
  ring

/-- Exact pairing of the two endpoints, with a removable centre sample β. -/
theorem rect_formula (K : ℕ) {β : ℝ} (hb : 0 < β) (ω : ℝ) :
    H K 0 (rect K 0 β) ω =
      ↑(β + (partialSin K (π*β+ω) + partialSin K (π*β-ω))/π) := by
  change (∑ j ∈ range (2*K+1), tap β ω (offset K 0 j)) = _
  induction K with
  | zero => simp [offset, tap, proto, cis, partialSin]
  | succ K ih =>
    rw [show 2*(K+1)+1 = (2*K+1+1)+1 by omega, sum_range_succ', sum_range_succ]
    have h1 (j : ℕ) : offset (K+1) 0 (j+1) = offset K 0 j := by
      unfold offset; push_cast; ring
    simp only [h1]
    rw [ih, show offset K 0 (2*K+1) = (K:ℝ)+1 by unfold offset; push_cast; ring,
      show offset (K+1) 0 0 = -((K:ℝ)+1) by unfold offset; push_cast; ring,
      add_assoc, pair hb (by positivity), ← Complex.ofReal_add]
    simp only [partialSin, sum_range_succ]
    congr 1; ring

private theorem partial_neg (K : ℕ) (x : ℝ) : partialSin K (-x) = -partialSin K x := by
  simp only [partialSin, mul_neg, Real.sin_neg, neg_div, sum_neg_distrib]

/-- Gap-dependent bound, not a grid maximum. Use strictly separated bands. -/
def truncRate (K : ℕ) (β ω : ℝ) :=
  2 / ((2*(K:ℝ)+1)*π) * (1 / Real.sin ((π*β+|ω|)/2) + 1 / Real.sin ((abs (π*β - |ω|))/2))

/-- Rectangular sinc at phase zero. For 0<β≤1, both pass complex error and
    stop leakage are O(1/(2K+1)) away from either periodic edge. -/
theorem zero_phase_rate (K : ℕ) {β ω : ℝ} (hb : 0 < β) (hb1 : β ≤ 1)
    (hf : |ω| ≤ π) (hne : |ω| ≠ π*β) :
    ‖H K 0 (rect K 0 β) ω - target β ω‖ ≤ truncRate K β ω := by
  have hc := mul_pos Real.pi_pos hb
  have hc1 : π*β ≤ π := mul_le_of_le_one_right Real.pi_pos.le hb1
  have hp : π*β + |ω| < 2*π := by rcases hne.lt_or_gt with h|h <;> linarith
  have hm : 0 < (abs (π*β - |ω|)) := abs_pos.mpr (sub_ne_zero.mpr (Ne.symm hne))
  have hml : (abs (π*β - |ω|)) < 2*π := by
    rw [abs_lt]; constructor <;> linarith [abs_nonneg ω]
  have hplus := sine_tail K (by positivity : 0 < π*β + |ω|) hp
  have hminus := sine_tail K hm hml
  have hsym : partialSin K (π*β+ω) + partialSin K (π*β-ω) =
      partialSin K (π*β+|ω|) + partialSin K (π*β-|ω|) := by
    rcases le_total 0 ω with h|h
    · rw [abs_of_nonneg h]
    · rw [abs_of_nonpos h, ← sub_eq_add_neg, sub_neg_eq_add, add_comm]
  rw [rect_formula K hb, hsym]
  have tr : truncRate K β ω = (2 / ((2*(K:ℝ)+1) * Real.sin ((π*β+|ω|)/2)) +
      2 / ((2*(K:ℝ)+1) * Real.sin ((abs (π*β - |ω|))/2))) / π := by
    unfold truncRate; simp only [div_eq_mul_inv, mul_inv]; ring
  rw [tr]
  rcases hne.lt_or_gt with h|h
  · have ht : β + (partialSin K (π*β+|ω|) + partialSin K (π*β-|ω|))/π - 1 =
        -(tail K (π*β+|ω|) + tail K (abs (π*β - |ω|))) / π := by
      rw [abs_of_pos (sub_pos.mpr h)]
      unfold tail; field_simp; ring
    rw [target, ite_eq_left h, ← Complex.ofReal_one, ← Complex.ofReal_sub, ht,
      Complex.norm_real, Real.norm_eq_abs, abs_div, abs_neg, abs_of_pos Real.pi_pos]
    exact div_le_div_of_nonneg_right ((abs_add_le _ _).trans (add_le_add hplus hminus)) Real.pi_pos.le
  · have ht : β + (partialSin K (π*β+|ω|) + partialSin K (π*β-|ω|))/π =
        (tail K (abs (π*β - |ω|)) - tail K (π*β+|ω|)) / π := by
      rw [abs_of_neg (sub_neg.mpr h)]
      unfold tail; rw [partial_neg]; field_simp; ring
    rw [target, ite_eq_right h.not_gt, sub_zero, ht, Complex.norm_real, Real.norm_eq_abs,
      abs_div, abs_of_pos Real.pi_pos]
    apply div_le_div_of_nonneg_right _ Real.pi_pos.le
    rw [abs_sub_comm]
    exact (abs_sub _ _).trans (add_le_add hplus hminus)

end Fir
