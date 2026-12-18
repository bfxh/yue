module

public import Fir.Mirror

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Rust 24000/48000, K=32: the integer centre and the taps at offsets
    1 through 32. The opposite half is its exact reflection. -/
def halfCenter : ℤ := 536870416
def halfSide : List ℤ :=
  [340514712, 0, -110173265, 0, 62260648, 0, -40617803, 0,
   27951940, 0, -19574824, 0, 13688388, 0, -9442269, 0,
   6364622, 0, -4155604, 0, 2602490, 0, -1542571, 0,
   846794, 0, -412752, 0, 161637, 0, -36439, 0]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1600000 in
/-- `decide +kernel` checks a closed integer statement. This is not a check
    of sampled frequencies, nor does the proof trust an external calculator. -/
theorem halfband_checks :
    checks 1 1 halfCenter halfSide = true ∧ checks (-1) 0 halfCenter halfSide = true := by
  decide +kernel

private theorem edge_cos : 3/8 ≤ Real.cos (3*π/8) := by
  have h0 : 0 ≤ Real.cos (3*π/8) := Real.cos_nonneg_of_mem_Icc
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have h := Real.cos_two_mul (3*π/8)
  rw [show 2*(3*π/8) = π - π/4 by ring, Real.cos_pi_sub, Real.cos_pi_div_four] at h
  have hs : Real.sqrt 2 ≤ 23/16 := by nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  nlinarith

private theorem parametrize {x : ℝ} (hx : 3/8 ≤ x) (h1 : x ≤ 1) :
    ∃ θ : ℝ, 16*x = 11+5*Real.cos θ := by
  have hy : (16*x-11)/5 ∈ Set.range Real.cos := by
    rw [Real.range_cos]; exact ⟨by linarith, by linarith⟩
  obtain ⟨θ, he⟩ := hy
  exact ⟨θ, by linarith⟩

/-- The frozen Q31 table, in the same order as Rust `coeffs`. -/
def halfQ := mirror halfCenter halfSide

private theorem cos_abs_eq (ω : ℝ) : Real.cos |ω| = Real.cos ω := by
  rcases le_total 0 ω with h|h
  · rw [abs_of_nonneg h]
  · rw [abs_of_nonpos h, Real.cos_neg]

private theorem half_eval (ω : ℝ) :
    H 32 0 (decode ∘ halfQ) ω =
      (↑(((halfCenter:ℝ) + 2 * waves ω 1 halfSide) / scale) : ℂ) :=
  mirror_response halfCenter halfSide ω

/-- At 48 kHz: every real frequency from −9 kHz to 9 kHz. Complex gain
    error (therefore also magnitude ripple) ≤ 1/3000. No sampling assumption. -/
theorem halfband_pass {ω : ℝ} (hω : |ω| ≤ 3*π/8) :
    ‖H 32 0 (decode ∘ halfQ) ω - 1‖ ≤ 1/3000 := by
  have hl := edge_cos.trans (Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _)
    (by linarith [Real.pi_pos]) hω)
  rw [cos_abs_eq] at hl
  obtain ⟨θ, he⟩ := parametrize hl (Real.cos_le_one ω)
  have hh := checks_sound (θ := θ) (ω := ω) halfband_checks.1 (by simpa using he)
  rw [half_eval, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Int.cast_one] using hh

/-- At 48 kHz: every frequency with absolute value 15 to 24 kHz. Absolute
    amplitude (not power or dB) ≤ 1/3000 before output quantization. -/
theorem halfband_stop {ω : ℝ} (hlo : 5*π/8 ≤ |ω|) (hi : |ω| ≤ π) :
    ‖H 32 0 (decode ∘ halfQ) ω‖ ≤ 1/3000 := by
  have hc := Real.cos_le_cos_of_nonneg_of_le_pi
    (by linarith [Real.pi_pos] : 0 ≤ 5*π/8) hi hlo
  rw [cos_abs_eq, show 5*π/8 = π-3*π/8 by ring, Real.cos_pi_sub] at hc
  obtain ⟨θ, he⟩ := parametrize (x := -Real.cos ω) (by linarith [edge_cos])
    (by linarith [Real.neg_one_le_cos ω])
  have hh := checks_sound (θ := θ) (ω := ω) halfband_checks.2 (by push_cast; linarith)
  rw [half_eval, Complex.norm_real, Real.norm_eq_abs]
  simpa only [Int.cast_zero, sub_zero] using hh

/-- End-to-end bound for any fixed integer table at zero fractional phase.
    η is the input error per tap; A already includes the time origin. -/
theorem fixed_tone {K : ℕ} {q s : ℕ → ℤ} {A b : ℂ} {ω η e : ℝ}
    (hi : ∀ j ∈ taps K, |decode (s j) - (A * cis (ω*offset K 0 j)).re| ≤ η)
    (he : ‖H K 0 (decode ∘ q) ω - b‖ ≤ e) :
    |decode (output K s q) - clip (A*b).re| ≤
      ‖A‖*e + η * (∑ j ∈ taps K, |decode (q j)|) + unitErr := by
  let h := decode ∘ q
  have hd : |dot K s h - (A * H K 0 h ω).re| ≤ η * (∑ j ∈ taps K, |decode (q j)|) := by
    unfold dot H
    rw [mul_sum, Complex.re_sum, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    let z := cis (ω*offset K 0 j)
    change |decode (s j)*h j - (A*((h j:ℂ)*z)).re| ≤ _
    rw [show A*((h j:ℂ)*z) = (A*z)*↑(h j) by ring, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j hj) (abs_nonneg _)
  have hz : |(A * H K 0 h ω).re - (A*b).re| ≤ ‖A‖ * e := by
    rw [← Complex.sub_re, ← mul_sub]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left he (norm_nonneg _)
  have hr := shift_error (acc K s q)
  rw [acc_exact] at hr
  rw [output, decode_clip]
  apply (clip_lip _ _).trans
  apply (abs_sub_le _ (dot K s h) _).trans
  exact (add_le_add hr ((abs_sub_le _ _ _).trans (add_le_add hd hz))).trans (by linarith)

/-- Certified numerator of the ℓ¹ mass for the fixed 65-entry table. -/
theorem halfband_mass : (∑ j ∈ taps 32, |decode (halfQ j)|) = 1817563932/1073741824 := by
  have hh : (∑ j ∈ taps 32, |halfQ j|) = (1817563932:ℤ) := by decide +kernel
  simp only [decode, scale, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1073741824),
    ← Int.cast_abs]
  simp only [div_eq_mul_inv, ← sum_mul, ← Int.cast_sum, hh]
  norm_num

/-- A is the input amplitude rotated to the output centre q = 2n. For a
    unit tone with input error ≤ half an LSB the two quantization costs are < 3U. -/
theorem halfband_output {s : ℕ → ℤ} {A b : ℂ} {ω η : ℝ}
    (hi : ∀ j ∈ taps 32, |decode (s j) - (A * cis (ω*offset 32 0 j)).re| ≤ η)
    (hb : (|ω| ≤ 3*π/8 ∧ b = 1) ∨ (5*π/8 ≤ |ω| ∧ |ω| ≤ π ∧ b = 0)) :
    |decode (output 32 s halfQ) - clip (A*b).re| ≤
      ‖A‖/3000 + η * (1817563932/1073741824) + unitErr := by
  have he : ‖H 32 0 (decode ∘ halfQ) ω - b‖ ≤ 1/3000 := by
    rcases hb with ⟨h, rfl⟩ | ⟨h, u, rfl⟩
    · exact halfband_pass h
    · rw [sub_zero]; exact halfband_stop h u
  have hh := fixed_tone hi he
  rw [halfband_mass] at hh
  linarith

end Fir
