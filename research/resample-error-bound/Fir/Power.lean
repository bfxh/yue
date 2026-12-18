module

public import Fir.BankDefs

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Power certificates work without tap symmetry. `series` is unscaled and
    uncentred. Squaring the norm removes both the integer and fractional delays. -/

def series (ω : ℝ) : List ℤ → ℂ
  | [] => 0
  | a :: xs => (a:ℂ) + cis ω * series ω xs

private theorem series_add (ω : ℝ) (xs ys : List ℤ) :
    series ω (combine xs ys) = series ω xs + series ω ys := by
  induction xs generalizing ys with
  | nil => simp [series, combine]
  | cons a xs ih =>
    cases ys with
    | nil => simp [series, combine]
    | cons b ys => rw [combine, series, series, series, ih, Int.cast_add]; ring

private theorem series_scale (ω : ℝ) (k : ℤ) (xs : List ℤ) :
    series ω (times k xs) = k * series ω xs := by
  induction xs with
  | nil => simp [series, times]
  | cons a xs ih => rw [times, series, series, ih, Int.cast_mul]; ring

private theorem series_re (ω : ℝ) (n : ℕ) (xs : List ℤ) :
    (cis (n*ω) * series ω xs).re = waves ω n xs := by
  induction xs generalizing n with
  | nil => simp [series, waves]
  | cons a xs ih =>
    rw [series, waves, mul_add, ← mul_assoc, ← cis_add,
      show (n:ℝ)*ω+ω = ((n+1:ℕ):ℝ)*ω by push_cast; ring, Complex.add_re, ih]
    rw [Complex.mul_re, Complex.intCast_im, Complex.intCast_re, mul_zero, sub_zero,
      cis, Complex.exp_ofReal_mul_I_re, mul_comm]

theorem series_axis (ω : ℝ) (xs : List ℤ) : (series ω xs).re = waves ω 0 xs := by
  simpa [cis] using series_re ω 0 xs

private theorem series_side (ω : ℝ) (xs : List ℤ) :
    (cis ω * series ω xs).re = waves ω 1 xs := by simpa using series_re ω 1 xs

private theorem axis_add (ω : ℝ) (xs ys : List ℤ) :
    waves ω 0 (combine xs ys) = waves ω 0 xs + waves ω 0 ys := by
  simp only [← series_axis, series_add, Complex.add_re]

private theorem axis_scale (ω : ℝ) (k : ℤ) (xs : List ℤ) :
    waves ω 0 (times k xs) = k * waves ω 0 xs := by
  simp [← series_axis, series_scale]

private theorem reflected (θ : ℝ) (p : List ℤ) :
    waves θ 0 (adjacent p) = 2 * Real.cos θ * waves θ 0 p := by
  cases p with
  | nil => simp [adjacent, waves]
  | cons a xs =>
    have h : (cis θ + cis (-θ)) = 2 * (Real.cos θ:ℂ) := by
      rw [Complex.ofReal_cos, Complex.cos, cis, cis, Complex.ofReal_neg]; ring
    have inv : cis (-θ) * cis θ = 1 := by rw [← cis_add, neg_add_cancel]; simp [cis]
    have h1 : (series θ [0,a]).re = (cis (-θ) * a).re := by
      simp only [series, Int.cast_zero, zero_add, mul_zero, add_zero, Complex.mul_re,
        Complex.intCast_im, sub_zero, cis, Complex.exp_ofReal_mul_I_re, Real.cos_neg]
    rw [adjacent, ← series_axis, series_add, series_add, Complex.add_re, Complex.add_re, h1,
      ← series_axis, series, Int.cast_zero, zero_add]
    have h2 : (cis (-θ) * a).re + (series θ xs).re = (cis (-θ) * series θ (a::xs)).re := by
      rw [series, mul_add, ← mul_assoc, inv, one_mul, Complex.add_re]
    rw [h2, ← Complex.add_re, ← add_mul, h,
      show (2:ℂ) * Real.cos θ = ↑(2 * Real.cos θ : ℝ) by rw [Complex.ofReal_mul, Complex.ofReal_ofNat],
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]

/-- Real power of an arbitrary nonsymmetric integer FIR equals the cosine
    series of its aperiodic autocorrelation. All lags > 0 have multiplicity two. -/
theorem autocorrelation (ω : ℝ) (xs : List ℤ) :
    ‖series ω xs‖^2 = (energy0 xs:ℝ) + 2 * waves ω 1 (lags xs) := by
  induction xs with
  | nil => simp [series, lags, energy0, waves]
  | cons a xs ih =>
    have hs : waves ω 1 (lags (a::xs)) = (a:ℝ) * (cis ω * series ω xs).re + waves ω 1 (lags xs) := by
      rw [lags, ← series_side, series_add, series_scale, mul_add,
        show cis ω * (a * series ω xs) = a * (cis ω * series ω xs) by ring,
        Complex.add_re, series_side ω (lags xs)]
      simp
    have h0 (z : ℂ) : ‖(a:ℂ) + z‖^2 = (a:ℝ)^2 + 2*a*z.re + ‖z‖^2 := by
      simp only [Complex.sq_norm, Complex.normSq_apply, Complex.add_re, Complex.add_im,
        Complex.intCast_re, Complex.intCast_im]; ring
    rw [series, h0, norm_mul, norm_cis, one_mul, ih, energy0, hs]
    push_cast; ring

private theorem sweep_correct {b r d : ℤ} {ω θ : ℝ}
    (h : d * Real.cos ω = (b:ℝ) + r * Real.cos θ) (p : List ℤ) :
    waves θ 0 (sweep b r p) = 2 * d * Real.cos ω * waves θ 0 p := by
  rw [sweep, axis_add, axis_scale, axis_scale, reflected]
  push_cast
  linear_combination -2 * waves θ 0 p * h

private theorem backward_correct {b r d : ℤ} {ω θ : ℝ}
    (h : d * Real.cos ω = (b:ℝ) + r * Real.cos θ) (xs : List ℤ) (n : ℕ) :
    let g := backward b r d xs
    g.1 * waves ω (n+1) xs = Real.cos (((n+1:ℕ):ℝ)*ω)*waves θ 0 g.2.1 -
      Real.cos ((n:ℝ)*ω)*waves θ 0 g.2.2 := by
  induction xs generalizing n with
  | nil => simp [backward, waves]
  | cons a as ih =>
    have hi := ih (n+1)
    obtain ⟨s,p,q,he⟩ : ∃ s p q, backward b r d as = (s,p,q) := by
      obtain ⟨s,p,q⟩ := backward b r d as; exact ⟨_,_,_,rfl⟩
    simp only [backward, he, axis_add, axis_scale, sweep_correct h, waves,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, add_zero]
    simp only [he] at hi
    push_cast at hi ⊢
    have ht : 2 * Real.cos ω * Real.cos (((n:ℝ)+1)*ω) =
        Real.cos (((n:ℝ)+1+1)*ω) + Real.cos ((n:ℝ)*ω) := by
      rw [show ((n:ℝ)+1+1)*ω = ((n:ℝ)+1)*ω+ω by ring,
          show (n:ℝ)*ω = ((n:ℝ)+1)*ω-ω by ring, Real.cos_add, Real.cos_sub]; ring
    linear_combination (d:ℝ)*hi - (d:ℝ)*waves θ 0 p*ht

/-- Positive rescaling and one integer ℓ¹ test suffice throughout the
    full affine cosine interval, not just at its endpoints. -/
theorem power_sound {b r d targetP tol den : ℤ} {xs : List ℤ} {ω θ : ℝ}
    (ok : powerOK b r d targetP tol den xs = true)
    (h : d * Real.cos ω = (b:ℝ) + r * Real.cos θ) :
    (den:ℝ) * |‖series ω xs‖^2 - targetP| ≤ tol := by
  let g := backward b r d (lags xs)
  let s := d*g.1
  let w := combine [s*(energy0 xs-targetP)] (combine (sweep b r g.2.1) (times (-2*d) g.2.2))
  have hc : 0 < s ∧ 0 < den ∧ den * mass w ≤ tol * s := of_decide_eq_true ok
  have h0 : (0:ℝ) < s := by exact_mod_cast hc.1
  have hn : (0:ℝ) < den := by exact_mod_cast hc.2.1
  have hx : (den:ℝ) * mass w ≤ (tol:ℝ) * s := by exact_mod_cast hc.2.2
  have hi := backward_correct h (lags xs) 0
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, Real.cos_zero] at hi
  have hw : (s:ℝ)*(‖series ω xs‖^2 - targetP) = waves θ 0 w := by
    simp only [w, s, g, autocorrelation, axis_add, axis_scale, sweep_correct h, waves,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, add_zero]
    push_cast
    linear_combination 2*(d:ℝ)*hi
  apply le_of_mul_le_mul_right _ h0
  rw [mul_assoc, mul_comm _ (s:ℝ), ← abs_of_pos h0, ← abs_mul, hw, abs_of_pos h0]
  exact (mul_le_mul_of_nonneg_left (waves_bound θ w 0) hn.le).trans hx

end Fir
