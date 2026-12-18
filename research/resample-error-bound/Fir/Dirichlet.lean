module

public import Fir.M1
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A finite sine sum. No infinite Fourier series, integrability or summability premise. -/
def partialSin (K : ℕ) (t : ℝ) : ℝ :=
  ∑ j ∈ range K, Real.sin (((j:ℝ)+1)*t) / ((j:ℝ)+1)
def tail (K : ℕ) (t : ℝ) := (π-t)/2 - partialSin K t
private def len (K : ℕ) : ℝ := 2*(K:ℝ)+1
private theorem len_pos (K : ℕ) : 0 < len K := by unfold len; positivity

private theorem dirichlet (K : ℕ) (t : ℝ) :
    (1 + 2 * ∑ j ∈ range K, Real.cos (((j:ℝ)+1)*t)) * Real.sin (t/2) =
      Real.sin (len K * t / 2) := by
  induction K with
  | zero => simp [len]
  | succ K ih =>
    rw [sum_range_succ]
    have hs := Real.two_mul_sin_mul_cos (t/2) (((K:ℝ)+1)*t)
    rw [show t/2 - ((K:ℝ)+1)*t = -(len K*t/2) by unfold len; ring, Real.sin_neg,
      show t/2 + ((K:ℝ)+1)*t = len (K+1)*t/2 by unfold len; push_cast; ring] at hs
    linarith

private theorem tail_deriv (K : ℕ) {t : ℝ} (ht : Real.sin (t/2) ≠ 0) :
    HasDerivAt (tail K) (-Real.sin (len K*t/2) / (2*Real.sin (t/2))) t := by
  have h : HasDerivAt (partialSin K) (∑ j ∈ range K, Real.cos (((j:ℝ)+1)*t)) t := by
    unfold partialSin
    refine HasDerivAt.fun_sum (fun j _ => ?_)
    convert (((hasDerivAt_id' t).const_mul ((j:ℝ)+1)).sin.div_const ((j:ℝ)+1)) using 1
    field_simp
  convert ((((hasDerivAt_id' t).const_sub π).div_const 2).sub h) using 1
  · rfl
  · rw [← dirichlet]
    generalize (∑ j ∈ range K, Real.cos (((j:ℝ)+1)*t)) = z
    field_simp
    ring

/-- The two primitive barriers cancel the oscillating part of the derivative. -/
private def barrier (K : ℕ) (b t : ℝ) : ℝ :=
  (Real.cos (len K*t/2) + b) / (len K * Real.sin (t/2)) - tail K t

private theorem barrier_deriv (K : ℕ) (b : ℝ) {t : ℝ} (ht : 0 < Real.sin (t/2)) :
    HasDerivAt (barrier K b) (-(Real.cos (len K*t/2)+b) * Real.cos (t/2) /
      (2 * len K * Real.sin (t/2)^2)) t := by
  have hn := len_pos K
  have z := hasDerivAt_id' t
  have h1 := (((z.const_mul (len K)).div_const 2).cos.add_const b)
  have h2 := ((z.div_const 2).sin.const_mul (len K))
  convert ((h1.div h2 (mul_pos hn ht).ne').sub (tail_deriv K ht.ne')) using 1
  · rfl
  · field_simp
    ring

private theorem tail_pi (K : ℕ) : tail K π = 0 := by
  have hs (j : ℕ) : Real.sin (((j:ℝ)+1)*π) = 0 := by
    simpa using Real.sin_nat_mul_pi (j+1)
  simp [tail, partialSin, hs]

private theorem tail_half (K : ℕ) {t : ℝ} (h0 : 0 < t) (hπ : t ≤ π) :
    |tail K t| ≤ 2 / (len K * Real.sin (t/2)) := by
  have hs (x : ℝ) (hx : x ∈ Set.Icc t π) : 0 < Real.sin (x/2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hx.1]) (by linarith [hx.2, Real.pi_pos])
  have hc (x : ℝ) (hx : x ∈ Set.Icc t π) : 0 ≤ Real.cos (x/2) :=
    Real.cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, Real.pi_pos], by linarith [hx.2]⟩
  have hd (b : ℝ) : DifferentiableOn ℝ (barrier K b) (Set.Icc t π) :=
    fun x hx => (barrier_deriv K b (hs x hx)).differentiableAt.differentiableWithinAt
  have hn := len_pos K
  have mono : MonotoneOn (barrier K (-1)) (Set.Icc t π) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc _ _) (hd _).continuousOn
      ((hd _).mono interior_subset) (fun x hx => ?_)
    have hx' := interior_subset hx
    rw [(barrier_deriv K _ (hs x hx')).deriv]
    exact div_nonneg (mul_nonneg (by linarith [Real.cos_le_one (len K*x/2)]) (hc x hx'))
      (by positivity)
  have anti : AntitoneOn (barrier K 1) (Set.Icc t π) := by
    refine antitoneOn_of_deriv_nonpos (convex_Icc _ _) (hd _).continuousOn
      ((hd _).mono interior_subset) (fun x hx => ?_)
    have hx' := interior_subset hx
    rw [(barrier_deriv K _ (hs x hx')).deriv]
    exact div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg
      (by linarith [Real.neg_one_le_cos (len K*x/2)]) (hc x hx')) (by positivity)
  have hl := mono (Set.left_mem_Icc.mpr hπ) (Set.right_mem_Icc.mpr hπ) hπ
  have hu := anti (Set.left_mem_Icc.mpr hπ) (Set.right_mem_Icc.mpr hπ) hπ
  unfold barrier at hl hu
  rw [tail_pi, sub_zero, Real.sin_pi_div_two, mul_one] at hl hu
  have hp := mul_pos hn (hs t (Set.left_mem_Icc.mpr hπ))
  have hL : (Real.cos (len K*t/2) + -1) / (len K * Real.sin (t/2)) - tail K t ≤ 0 :=
    hl.trans (div_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (len K*π/2)]) hn.le)
  have hU : 0 ≤ (Real.cos (len K*t/2) + 1) / (len K * Real.sin (t/2)) - tail K t :=
    (div_nonneg (by linarith [Real.neg_one_le_cos (len K*π/2)]) hn.le).trans hu
  rw [sub_nonpos] at hL
  rw [sub_nonneg] at hU
  rw [abs_le, ← neg_div]
  exact ⟨(div_le_div_of_nonneg_right (by linarith [Real.neg_one_le_cos (len K*t/2)]) hp.le).trans hL,
    hU.trans (div_le_div_of_nonneg_right (by linarith [Real.cos_le_one (len K*t/2)]) hp.le)⟩

/-- O(1/(2K+1)) off the discontinuities, with the explicit sine-gap constant. -/
theorem sine_tail (K : ℕ) {t : ℝ} (h0 : 0 < t) (h2 : t < 2*π) :
    |tail K t| ≤ 2 / ((2*(K:ℝ)+1) * Real.sin (t/2)) := by
  rcases le_total t π with h | h
  · exact tail_half K h0 h
  have ht : tail K (2*π-t) = -tail K t := by
    have hs (j : ℕ) : Real.sin (((j:ℝ)+1)*(2*π-t)) = -Real.sin (((j:ℝ)+1)*t) := by
      rw [mul_sub]; simpa using Real.sin_nat_mul_two_pi_sub (((j:ℝ)+1)*t) (j+1)
    simp only [tail, partialSin, hs, neg_div, sum_neg_distrib]
    ring
  have hb := tail_half K (t := 2*π-t) (by linarith) (by linarith)
  rw [ht, abs_neg, show (2*π-t)/2 = π-t/2 by ring, Real.sin_pi_sub] at hb
  exact hb

end Fir
