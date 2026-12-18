module

public import Fir.Row
public import Fir.Binary64

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Complex amplitude, absolute ripple, dephased angular derivative and residual
    log-phase slope (in input samples). No unwrapping or phase assumption. -/
def WithinPass (K : ℕ) (a : ℝ) (xs : List ℤ) (ω δ slope err : ℝ) : Prop :=
  let z := H K a (coeff xs) ω
  let v := D K a (coeff xs) ω
  ‖z - 1‖ ≤ err ∧ |‖z‖ - 1| ≤ δ ∧ ‖v‖ ≤ 1/slope ∧ z ≠ 0 ∧
    |(v / z).im| ≤ (1/slope)/(1-err)

private theorem ripple_from_square {x δ r : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hr : 0 < r) (ht : 1 ≤ r * (2*δ-δ^2)) (he : r * |x^2-1| ≤ 1) :
    |x-1| ≤ δ := by
  have h := abs_le.mp (le_of_mul_le_mul_left (he.trans ht) hr)
  rw [abs_le]
  constructor
  · by_contra! hlt
    have ht0 : 0 < 1-δ-x := by linarith
    have ht1 : 0 < 1-δ+x := by linarith
    nlinarith [mul_pos ht0 ht1, h.1]
  · have hs : x ≤ 1+δ := le_of_sq_le_sq (by nlinarith [h.2]) (by positivity)
    linarith

/-- Upgrade the two power tests and the exact integer DC sum to uniform bounds
    on a whole pass interval. Only the cosine range inclusion has to be supplied. -/
theorem row_pass {u K d r s p : ℕ} {xs : List ℤ} {ω A δ err : ℝ}
    (hu : 0 < u) (hr : 0 < (r:ℝ)) (hs : 0 < (s:ℝ)) (hδ : 0 ≤ δ)
    (ht : 1 ≤ (r:ℝ)*(2*δ-δ^2)) (hc : passOK u K d r s p xs = true)
    (hA : A ≤ s*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A → ∃ θ, (d:ℝ)*Real.cos x = 1+((d:ℝ)-1)*Real.cos θ)
    (hw : |ω| ≤ A) : WithinPass K (frac u p) xs ω δ s err := by
  let f := H K (frac u p) (coeff xs)
  let g := D K (frac u p) (coeff xs)
  let I := Set.Icc (-A) A
  have hwin : ω ∈ I := abs_le.mp hw
  have hzero : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans hw)
  have hg (x : ℝ) (hx : x ∈ I) : ‖g x‖ ≤ 1/(s:ℝ) := by
    obtain ⟨θ, hθ⟩ := cover x (abs_le.mpr hx)
    rw [le_div_iff₀ hs, mul_comm]
    exact (pass_power hu hc hθ).2
  have hf (x : ℝ) (_ : x ∈ I) : HasDerivWithinAt f (g x) I x :=
    (response_deriv _ _ _ _).hasDerivWithinAt
  have diff := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le hf hg hzero hwin
  have facts := hc
  simp only [passOK, Bool.and_eq_true, decide_eq_true_eq] at facts
  have dc : f 0 = 1 := row_dc facts.1.1.1 facts.1.1.2 _
  rw [dc, sub_zero, Real.norm_eq_abs] at diff
  have gap : ‖f ω - 1‖ ≤ err := by
    apply diff.trans
    rw [one_div, inv_mul_le_iff₀ hs]
    exact hw.trans hA
  obtain ⟨θ, hθ⟩ := cover ω hw
  have mag := ripple_from_square (norm_nonneg _) hδ hr ht (pass_power hu hc hθ).1
  have hlog := phase_slope gap he
  exact ⟨gap, mag, hg _ hwin, hlog.1, hlog.2.trans
    (div_le_div_of_nonneg_right (hg _ hwin) (sub_pos.mpr he).le)⟩

private theorem box {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1) : ∃ θ, Real.cos θ = x := by
  have h : x ∈ Set.range Real.cos := by rw [Real.range_cos]; exact ⟨lo,hi⟩
  exact h

private theorem abs_cos_arg (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, Real.cos_neg]

/-- Downsampling 48→44.1: all angles through 3π/4 (18 kHz). -/
theorem down_pass_row {p : ℕ} {xs : List ℤ} {ω : ℝ} (hc : downTest p xs)
    (hw : |ω| ≤ 3*π/4) : WithinPass 32 (frac 147 p) xs ω (1/3900) 225 (1/80) := by
  apply row_pass (r := 2000) (s := 225) (d := 8) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc.1
    (by norm_num; linarith [pi_coarse]) (by norm_num) _ hw
  intro x hx
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx
  rw [abs_cos_arg, show 3*π/4 = π-π/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at h
  have hh : Real.sqrt 2 ≤ 3/2 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  obtain ⟨θ,he⟩ := box (x := (8*Real.cos x-1)/7) (by linarith) (by linarith [Real.cos_le_one x])
  exact ⟨θ, by push_cast; linarith⟩

/-- Upsampling 44.1→48: all angles through 5π/6 (18.375 kHz). -/
theorem up_pass_row {p : ℕ} {xs : List ℤ} {ω : ℝ} (hc : upTest p xs)
    (hw : |ω| ≤ 5*π/6) : WithinPass 16 (frac 160 p) xs ω (1/1100) 70 (1/24) := by
  apply row_pass (r := 600) (s := 70) (d := 16) (by decide) (by norm_num)
    (by norm_num) (by norm_num) (by norm_num) hc
    (by norm_num; linarith [pi_coarse]) (by norm_num) _ hw
  intro x hx
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [Real.pi_pos]) hx
  rw [abs_cos_arg, show 5*π/6 = π-π/6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six] at h
  have hh : Real.sqrt 3 ≤ 7/4 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  obtain ⟨θ,he⟩ := box (x := (16*Real.cos x-1)/15) (by linarith) (by linarith [Real.cos_le_one x])
  exact ⟨θ, by push_cast; linarith⟩

/-- Guarded downsampling stop band from 63π/64 to π. This does not assert
    attenuation of the whole alias region starting at 147π/160. -/
theorem down_stop_row {p : ℕ} {xs : List ℤ} {ω : ℝ} (hc : downTest p xs)
    (lo : 63*π/64 ≤ |ω|) (hi : |ω| ≤ π) : ‖H 32 (frac 147 p) (coeff xs) ω‖ ≤ 1/100 := by
  have ht : abs (π-|ω|) ≤ 1/16 := by
    rw [abs_le]; constructor <;> linarith [pi_coarse]
  have h1 := Real.one_sub_sq_div_two_le_cos (x := π-|ω|)
  rw [Real.cos_pi_sub, abs_cos_arg] at h1
  have hx : Real.cos ω ≤ -511/512 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) ht 2
    rw [sq_abs] at hh; linarith
  obtain ⟨θ,hθ⟩ := box (x := 1024*Real.cos ω + 1023) (by linarith [Real.neg_one_le_cos ω]) (by linarith)
  have hn := power_sound (ω := ω) (θ := θ) hc.2 (by push_cast; linarith)
  have hm := hc.1
  simp only [passOK, Bool.and_eq_true, decide_eq_true_eq] at hm
  rw [row_norm hm.1.1.1]
  push_cast at hn
  rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hn
  apply le_of_sq_le_sq _ (by norm_num)
  rw [div_pow]; linarith

end Fir
