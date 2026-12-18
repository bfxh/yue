module

public import Fir.Generator

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! The exact real recurrence is the odd part of the exponential sum.
    The rounding model is only queried inside a proven bounded domain. -/

private def powerTerm (z : ℝ) (m : ℕ) : ℂ := ((z:ℂ)*Complex.I)^m / m.factorial

private theorem im_step (z : ℝ) (m : ℕ) :
    (powerTerm z (m+2)).im = -(powerTerm z m).im * (z*z) /
        (((m+1)*(m+2) : ℕ) : ℝ) := by
  have he : powerTerm z (m+2) = powerTerm z m *
      (↑(-(z*z) / (((m+1)*(m+2) : ℕ) : ℝ)) : ℂ) := by
    unfold powerTerm
    rw [pow_add, mul_pow _ _ 2, Complex.I_sq, Nat.factorial_succ, Nat.factorial_succ]
    push_cast
    simp only [div_eq_mul_inv, mul_inv]
    ring
  rw [he, Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re]
  ring

private theorem im_even (z : ℝ) (k : ℕ) : (powerTerm z (2*k)).im = 0 := by
  induction k with
  | zero => simp [powerTerm]
  | succ k ih =>
    rw [show 2*(k+1) = 2*k+2 by omega, im_step, ih]; simp

private theorem exact_rec (z : ℝ) (k : ℕ) :
    (sinLoop id z (z*z) k).1 = (powerTerm z (2*k+1)).im ∧
    (sinLoop id z (z*z) k).2 = (∑ m ∈ range (2*k+3), powerTerm z m).im := by
  induction k with
  | zero =>
    norm_num [sinLoop, sum_range_succ, powerTerm, mul_pow, Complex.I_sq,
      Nat.factorial, div_eq_mul_inv, ← Complex.ofReal_ofNat, ← Complex.ofReal_inv]
    rw [← Complex.ofReal_pow, Complex.ofReal_im]
  | succ k ih =>
    have ho : (powerTerm z (2*(k+1)+1)).im =
        -(sinLoop id z (z*z) k).1 * (z*z) / (((2*(k+1)*(2*(k+1)+1)) : ℕ) : ℝ) := by
      rw [show 2*(k+1)+1 = 2*k+1+2 by omega, im_step, ih.1]
      congr 2
    constructor
    · rw [ho]; rfl
    · rw [show 2*(k+1)+3 = 2*k+3+1+1 by omega, sum_range_succ, sum_range_succ,
        Complex.add_im, Complex.add_im, ← ih.2,
        show 2*k+3+1 = 2*(k+2) by omega, im_even, add_zero,
        show 2*k+3 = 2*(k+1)+1 by omega, ho]
      rfl

/-- No truncation assumption: eleven updates starting at z give precisely the
    imaginary part of the exponential polynomial through order 24. -/
theorem loop_exact (z : ℝ) : (sinLoop id z (z*z) 11).2 = sin23 z :=
  (exact_rec z 11).2

/-- Absolute rounding contract on a finite interval. No format or platform is assumed. -/
def RoundOn (fl : ℝ → ℝ) (B ε : ℝ) := ∀ x : ℝ, |x| ≤ B → |fl x - x| ≤ ε

private theorem exact_size (z : ℝ) (hz : |z| ≤ 2) (k : ℕ) :
    |(sinLoop id z (z*z) k).1| ≤ 2 ∧ |(sinLoop id z (z*z) k).2| ≤ 2*((k:ℝ)+1) := by
  induction k with
  | zero => simpa [sinLoop] using hz
  | succ k ih =>
    have hd : (6:ℝ) ≤ ((2*(k+1)*(2*(k+1)+1) : ℕ) : ℝ) := by
      exact_mod_cast (show 6 ≤ 2*(k+1)*(2*(k+1)+1) from
        Nat.mul_le_mul (show 2 ≤ 2*(k+1) by omega) (show 3 ≤ 2*(k+1)+1 by omega))
    have hp := lt_of_lt_of_le (by norm_num : (0:ℝ) < 6) hd
    have ht : |(sinLoop id z (z*z) (k+1)).1| ≤ 2 := by
      rw [sinLoop, id_eq, abs_div, abs_of_pos hp, div_le_iff₀ hp, id_eq, abs_mul, abs_neg, abs_mul]
      have hh := mul_le_mul ih.1 (mul_self_le_mul_self (abs_nonneg _) hz)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by norm_num)
      linarith
    refine ⟨ht, ?_⟩
    change |(sinLoop id z (z*z) k).2 + (sinLoop id z (z*z) (k+1)).1| ≤ _
    push_cast
    exact (abs_add_le _ _).trans (by linarith [ih.2])

private theorem next_error {fl : ℝ → ℝ} {z t u d ε : ℝ} (hz : |z| ≤ 2)
    (ht : |t| ≤ 2) (hu : |u-t| ≤ 6*ε) (hd : 6 ≤ d)
    (hε : ε ∈ Set.Icc (0:ℝ) (1/128)) (hf : RoundOn fl 32 ε) :
    |fl (fl (-u * fl (z*z)) / d) - -t * (z*z) / d| ≤ 6*ε := by
  have e0 := hε.1
  have es := hε.2
  have hz2 : |z*z| ≤ 4 := by rw [abs_mul]; nlinarith [abs_nonneg z]
  let q := fl (z*z)
  have heq : |q-z*z| ≤ ε := hf _ (by linarith)
  have hq : |q| ≤ 9/2 := by linarith [abs_sub_abs_le_abs_sub q (z*z)]
  have huw : |u| ≤ 3 := by linarith [abs_sub_abs_le_abs_sub u t]
  have hx : |-u*q| ≤ 14 := by
    rw [abs_mul, abs_neg]
    linarith [mul_le_mul huw hq (abs_nonneg _) (by norm_num)]
  let p := fl (-u*q)
  have hp : |p- -u*q| ≤ ε := hf _ (by linarith)
  have hpw : |p| ≤ 15 := by linarith [abs_sub_abs_le_abs_sub p (-u*q)]
  have h1 : |(u-t)*q| ≤ 27*ε := by
    rw [abs_mul]
    linarith [mul_le_mul hu hq (abs_nonneg _) (by positivity)]
  have h2 : |t*(q-z*z)| ≤ 2*ε := by
    rw [abs_mul]
    exact mul_le_mul ht heq (abs_nonneg _) (by norm_num)
  have h3 : |p - -t*(z*z)| ≤ 30*ε := by
    rw [show p - -t*(z*z) = p- -u*q - ((u-t)*q + t*(q-z*z)) by ring]
    exact (abs_sub _ _).trans (by linarith [abs_add_le ((u-t)*q) (t*(q-z*z))])
  have hd0 : 0 < d := by linarith
  have hpdiv : |p/d| ≤ 32 := by
    rw [abs_div, abs_of_pos hd0, div_le_iff₀ hd0]; linarith
  have herr : |p/d - -t*(z*z)/d| ≤ 5*ε := by
    rw [← sub_div, abs_div, abs_of_pos hd0, div_le_iff₀ hd0]
    nlinarith
  exact (abs_sub_le _ (p/d) _).trans ((add_le_add (hf _ hpdiv) herr).trans (by linarith))

/-- Per-operation absolute budget ε on [-32,32]. The term error never exceeds
    6ε; one rounded addition per iteration raises the running-sum budget by 7ε. -/
theorem loop_roundoff {fl : ℝ → ℝ} {z ε : ℝ} (hz : |z| ≤ 2)
    (hε : ε ∈ Set.Icc (0:ℝ) (1/128)) (hf : RoundOn fl 32 ε) (k : ℕ) (hk : k ≤ 11) :
    |(sinLoop fl z (fl (z*z)) k).1 - (sinLoop id z (z*z) k).1| ≤ 6*ε ∧
    |(sinLoop fl z (fl (z*z)) k).2 - (sinLoop id z (z*z) k).2| ≤ 7*k*ε := by
  induction k with
  | zero => simp [sinLoop, hε.1]
  | succ k ih =>
    obtain ⟨ht, hs⟩ := ih (by omega)
    have hd : (6:ℝ) ≤ ((2*(k+1)*(2*(k+1)+1) : ℕ) : ℝ) := by
      exact_mod_cast (show 6 ≤ 2*(k+1)*(2*(k+1)+1) from
        Nat.mul_le_mul (show 2 ≤ 2*(k+1) by omega) (show 3 ≤ 2*(k+1)+1 by omega))
    have hnext : |(sinLoop fl z (fl (z*z)) (k+1)).1 - (sinLoop id z (z*z) (k+1)).1| ≤ 6*ε :=
      next_error hz (exact_size z hz k).1 ht hd hε hf
    refine ⟨hnext, ?_⟩
    let a := (sinLoop fl z (fl (z*z)) k).2 + (sinLoop fl z (fl (z*z)) (k+1)).1
    let b := (sinLoop id z (z*z) (k+1)).2
    have hb : |b| ≤ 24 := by
      have hb0 := (exact_size z hz (k+1)).2
      have hkr : ((k+1:ℕ):ℝ) ≤ 11 := by exact_mod_cast hk
      exact hb0.trans (by linarith)
    have hab : |a-b| ≤ 7*k*ε + 6*ε := by
      unfold a
      change |_ + _ - ((sinLoop id z (z*z) k).2 + (sinLoop id z (z*z) (k+1)).1)| ≤ _
      rw [add_sub_add_comm]
      exact (abs_add_le _ _).trans (add_le_add hs hnext)
    have ha : |a| ≤ 32 := by
      have hkr : (k:ℝ) ≤ 10 := by exact_mod_cast (show k ≤ 10 by omega)
      have hke := mul_le_mul hkr hε.2 hε.1 (by norm_num)
      linarith [abs_sub_abs_le_abs_sub a b, hε.2]
    change |fl a - b| ≤ _
    push_cast
    exact (abs_sub_le _ a _).trans ((add_le_add (hf a ha) hab).trans (by linarith))

/-- Combined degree-23 truncation and 34 rounded operations (one square,
    eleven products, divisions and additions). z is the already reduced angle. -/
theorem rounded_sine {fl : ℝ → ℝ} {z ε : ℝ} (hz : |z| ≤ 2)
    (hε : ε ∈ Set.Icc (0:ℝ) (1/128)) (hf : RoundOn fl 32 ε) :
    |(sinLoop fl z (fl (z*z)) 11).2 - Real.sin z| ≤
      77*ε + |z|^25 / (Nat.factorial 25 : ℝ) * 2 := by
  apply sinLoop_error fl hz
  rw [← loop_exact]
  have h := (loop_roundoff hz hε hf 11 le_rfl).2
  norm_num at h
  exact h

end Fir
