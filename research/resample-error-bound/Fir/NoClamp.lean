module

public import Fir.Side
public import Fir.Headroom
public import Fir.Lobes
public import Fir.Tail

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

private theorem side_envelope (K : ℕ) {b t : ℝ} (hb : b ∈ Set.Ioc (0:ℝ) 1) (ht : -1 < t) :
    (∑ j ∈ range K, sideTap K b t j) ∈
      Set.Icc (-(1/π)) ((∑ j ∈ range K, tent b t j) + 1/π) := by
  obtain ⟨n,hn,hcut,hmain⟩ := side_split K hb.1 ht
  have ht1 : |∑ j ∈ range (K-n), sideTap K b t (n+j)| ≤ 1/π := by
    rcases hcut with h|h
    · rw [h, Nat.sub_self, range_zero, sum_empty, abs_zero]; positivity
    · exact sinc_tail_bound K n (K-n) hb h
  have hs := sum_range_add (sideTap K b t) n (K-n)
  rw [Nat.add_sub_of_le hn] at hs
  rw [hs, Set.mem_Icc]
  exact ⟨le_add_of_nonneg_of_le hmain.1 (abs_le.mp ht1).1, add_le_add hmain.2 (abs_le.mp ht1).2⟩

/-- For the exact Blackman design, after additive centre correction,
    the centre is in [−1−2/π,1+2/π]. No asymptotic length restriction. -/
theorem real_center_bound (K : ℕ) {a b : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1)
    (hb : b ∈ Set.Ioc (0:ℝ) 1) : |normalized K (black K a b) K| ≤ 5/3 := by
  have h1 := side_envelope K (t := -a) hb (by linarith [ha.2])
  have h2 := side_envelope K (t := a) hb (by linarith [ha.1])
  have h3 : (∑ j ∈ range K, tent b (-a) j) + (∑ j ∈ range K, tent b a j) ≤ 2 := by
    rw [← sum_add_distrib]
    simpa only [tent, sub_eq_add_neg] using lobe_pair_bound K ha ⟨hb.1.le,hb.2⟩
  have hπ : 3 ≤ π := by
    have hs := Real.sin_le (show 0 ≤ π/6 by positivity)
    rw [Real.sin_pi_div_six] at hs; linarith
  have hi : 1/π ≤ 1/3 := one_div_le_one_div_of_le (by norm_num) hπ
  rw [normalized, ite_eq_left rfl, balance, offcenter_identity, abs_le]
  constructor <;> linarith [h1.1,h1.2,h2.1,h2.2]

/-- Parameters for any constructed row after reduction. K = 0 is harmless in
    the mathematical model though Rust requires a positive half length. -/
structure LegalRow (K u d p : ℕ) : Prop where
  phase_lt : p < u
  phases : u ≤ 2048
  down_pos : 0 < d
  down_cap : d ≤ 4294967295
  half_cap : K ≤ 128

/-- All legal ratios, phases and lengths: the corrected centre before clamp
    has magnitude ≤ 7·2^28, strictly below the positive signed-32 maximum. -/
theorem center_margin {K u d p : ℕ} {fl : ℝ → ℝ} (hf : Arithmetic fl)
    (h : LegalRow K u d p) : |adjusted K (productF fl K u d p)| ≤ 1879048192 := by
  have hu : 0 < u := Nat.zero_lt_of_lt h.phase_lt
  have hd := h.down_pos
  have hb : beta u d ∈ Set.Ioc (0:ℝ) 1 :=
    ⟨by unfold beta; positivity, (beta_mem u d).2⟩
  exact adjusted_bound h.half_cap (fun j _ => black_abs (beta_mem u d) K (frac u p) j)
    (concrete_raw hf h.phase_lt h.phases hd h.down_cap h.half_cap)
    (real_center_bound K (frac_mem h.phase_lt) hb)

/-- Removing the clamp loss is unconditional for the nearest-even model. -/
theorem no_center_loss {K u d p : ℕ} (h : LegalRow K u d p) :
    loss K (productF roundEven64 K u d p) = 0 :=
  (table_normalized (center_margin even_arithmetic h)).1

/-- Integer DC sum, with no normalization premise. -/
theorem generated_sum {K u d p : ℕ} {fl : ℝ → ℝ} (hf : Arithmetic fl) (h : LegalRow K u d p) :
    (∑ j ∈ taps K, table K (productF fl K u d p) j) = 1073741824 := by
  let ρ := productF fl K u d p
  have ha : |adjusted K ρ| ≤ 1879048192 := center_margin hf h
  rw [abs_le, adjusted] at ha
  have he : delta K ρ = correction K ρ := by
    rw [delta, clamp32, max_eq_left (by omega : -2147483648 ≤ pre ρ K + correction K ρ),
      min_eq_left (by omega : pre ρ K + correction K ρ ≤ 2147483647), add_sub_cancel_left]
  have mid : K ∈ taps K := mem_range.mpr (by omega)
  change (∑ j ∈ taps K, table K ρ j) = _
  simp only [table, he, sum_add_distrib, sum_ite_eq', mid, ite_true, correction]
  ring

/-- Every steady constant legal Q31 input, both signs and full scale included. -/
theorem generated_dc {K u d p : ℕ} (h : LegalRow K u d p) {x : ℤ} (hx : |x| ≤ 1073741824) :
    output K (fun _ => x) (table K (productF roundEven64 K u d p)) = x := by
  rw [output, acc, ← mul_sum, generated_sum even_arithmetic h, shifted, Int.add_comm,
    Int.add_mul_ediv_right _ _ (by norm_num : (1073741824:ℤ) ≠ 0)]
  norm_num [clampQ, max_eq_left (abs_le.mp hx).1, min_eq_left (abs_le.mp hx).2]

/-- Compared with the DC-corrected *real* row, table error plus output
    rounding is at most 1/4800, without a design-bias term. -/
theorem generated_l1 {K u d p : ℕ} (h : LegalRow K u d p) :
    l1 K (decode ∘ table K (productF roundEven64 K u d p))
      (normalized K (kernel K u d p)) + unitErr ≤ 1/4800 :=
  normalized_l1 h.half_cap (fun j _ => black_abs (beta_mem u d) K (frac u p) j)
    (even_raw h.phase_lt h.phases h.down_pos h.down_cap h.half_cap)
    (center_margin even_arithmetic h)

/-- Absolute output error vs the same clipping of the DC-corrected real dot
    product. The second bound retains the bias for an uncorrected design. -/
theorem corrected_output {K u d p : ℕ} (h : LegalRow K u d p) {s : ℕ → ℤ}
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824) :
    let y := decode (output K s (table K (productF roundEven64 K u d p)))
    |y - clip (dot K s (normalized K (kernel K u d p)))| ≤ 1/4800 ∧
    |y - clip (dot K s (kernel K u d p))| ≤ dcErr K (kernel K u d p) + 1/4800 := by
  constructor
  · rw [output, decode_clip]
    apply (clip_lip _ _).trans
    have hr := shift_error (acc K s (table K (productF roundEven64 K u d p)))
    rw [acc_exact] at hr
    exact (abs_sub_le _ _ _).trans ((add_le_add hr (dot_l1 hs _ _)).trans
      (by rw [add_comm]; exact generated_l1 h))
  · have hr := even_output h.phase_lt h.phases h.down_pos h.down_cap h.half_cap hs
    rw [no_center_loss h, add_zero] at hr
    exact hr

/-- The normalized reference E controls a whole cell for the actual model
    table. The additional 1/4800 is an absolute linear-amplitude allowance. -/
theorem corrected_band {K u d p : ℕ} (h : LegalRow K u d p) {v r ω : ℝ} (b : ℂ)
    (hr : r*((K:ℝ)+1) ≤ 1) (hw : |ω-v| ≤ r) :
    ‖H K (frac u p) (decode ∘ table K (productF roundEven64 K u d p)) ω - b‖ ≤
      1/4800 + E K (frac u p) (normalized K (kernel K u d p)) b v r := by
  have he := generated_l1 h
  have hu : 0 ≤ unitErr := by norm_num [unitErr, scale]
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H K (frac u p) (normalized K (kernel K u d p)) ω) _).trans
    (add_le_add ((response_l1 _ _ _ _ _).trans ((le_add_of_nonneg_right hu).trans he))
      (cell_bound _ _ (frac_mem h.phase_lt) hr hw))

end Fir
