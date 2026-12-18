module

public import Fir.Reduction

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Rounding p/u and then m−a, with the full allowed support. -/
theorem position_error {fl : ℝ → ℝ} (hf : Arithmetic fl) {u p K j : ℕ}
    (hp : p < u) (hk : K ≤ 128) (hj : j ∈ taps K) :
    |xF fl K u p j - offset K (frac u p) j| ≤ 2*fpE ∧ |xF fl K u p j| ≤ 130 := by
  have e : fpE = 1/17592186044416 := rfl
  have ha := frac_mem hp
  have hf1 := hf.rounded (frac u p) (abs_le.mpr ⟨by linarith [ha.1], by linarith [ha.2]⟩)
  have hK : (K:ℝ) ≤ 128 := by exact_mod_cast hk
  have h0 := offset_lt ha hj
  let y := (j:ℝ)-K-fl (frac u p)
  have hy : |y-offset K (frac u p) j| ≤ fpE := by
    rw [show y-offset K (frac u p) j = -(fl (frac u p) - frac u p) by unfold y offset; ring, abs_neg]
    exact hf1
  have hy1 : |y| ≤ 512 := by linarith [abs_sub_abs_le_abs_sub y (offset K (frac u p) j)]
  have he : |xF fl K u p j - offset K (frac u p) j| ≤ 2*fpE :=
    (abs_sub_le _ y _).trans ((add_le_add (hf.rounded y hy1) hy).trans (by linarith))
  exact ⟨he, by linarith [abs_sub_abs_le_abs_sub (xF fl K u p j) (offset K (frac u p) j)]⟩

private theorem sine_as_cos {fl : ℝ → ℝ} (hf : Arithmetic fl) {z t : ℝ}
    (ht : |t| ≤ 2) (hz : |z-(t+1/2)| ≤ 2*fpE) :
    |sinPiF fl z - Real.cos (π*t)| ≤ 97*fpE := by
  have e : fpE = 1/17592186044416 := rfl
  have hb : |z| ≤ 150 := by rw [abs_le] at ht hz ⊢; constructor <;> linarith
  have hh := Real.abs_sin_sub_sin_le (π*z) (π*t+π/2)
  rw [Real.sin_add_pi_div_two, show π*z-(π*t+π/2) = π*(z-(t+1/2)) by ring,
    abs_mul, abs_of_pos Real.pi_pos] at hh
  have h1 := mul_le_mul pi_coarse hz (abs_nonneg _) (by norm_num)
  exact (abs_sub_le _ (Real.sin (π*z)) _).trans ((add_le_add (sinPiF_error hf hb)
    (hh.trans h1)).trans (by linarith))

private theorem inner_window {fl : ℝ → ℝ} (hf : Arithmetic fl) {t : ℝ}
    (ht : -1 ≤ t ∧ t < 1) : |windowF fl t - inside t| ≤ 70*fpE := by
  have e : fpE = 1/17592186044416 := rfl
  have h1 := hf.rounded (t+1/2) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have h2 := hf.rounded (2*t) (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  have hf2 := hf.rounded (fl (2*t)+1/2) (by
    rw [abs_le] at h2 ⊢; constructor <;> linarith [ht.1, ht.2])
  have hz : |fl (fl (2*t)+1/2) - (2*t+1/2)| ≤ 2*fpE := by
    rw [abs_le] at h2 hf2 ⊢; constructor <;> linarith
  let a := sinPiF fl (fl (t+1/2))
  let b := sinPiF fl (fl (fl (2*t)+1/2))
  have ha : |a - Real.cos (π*t)| ≤ 97*fpE := sine_as_cos hf
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) (by linarith)
  have hb : |b - Real.cos (π*(2*t))| ≤ 97*fpE := sine_as_cos hf
    (abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩) hz
  have ha0 : |a| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub a (Real.cos (π*t)), Real.abs_cos_le_one (π*t)]
  have hb0 : |b| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub b (Real.cos (π*(2*t))), Real.abs_cos_le_one (π*(2*t))]
  have hc := hf.rounded (21/50) (by norm_num)
  have hd := hf.rounded (2/25) (by norm_num)
  have he : |(fl (2/25)-2/25)*b| ≤ 2*fpE := by
    rw [abs_mul, mul_comm]; exact mul_le_mul hb0 hd (abs_nonneg _) (by norm_num)
  have hfa := hf.rounded (1/2*a) (by rw [abs_le] at ha0 ⊢; constructor <;> linarith)
  have hfb := hf.rounded (fl (2/25)*b) (by
    rw [abs_le, sub_mul] at he; rw [abs_le] at hb0 ⊢; constructor <;> linarith)
  have hsum := hf.rounded (fl (21/50) + fl (1/2*a)) (by
    rw [abs_le] at hc ha0 hfa ⊢; constructor <;> linarith)
  have hlast := hf.rounded (fl (fl (21/50) + fl (1/2*a)) + fl (fl (2/25)*b)) (by
    rw [abs_le] at hc ha0 hb0 hfa hfb he hsum ⊢; rw [sub_mul] at he; constructor <;> linarith)
  rw [windowF, ite_eq_left ht, inside, show 2*π*t = π*(2*t) by ring]
  change |fl (fl (fl (21/50) + fl (1/2*a)) + fl (fl (2/25)*b)) - _| ≤ _
  rw [abs_le] at ha hb hc he hfa hfb hsum hlast ⊢
  rw [sub_mul] at he
  constructor <;> linarith only [e, ha, hb, hc, he, hfa, hfb, hsum, hlast]

/-- Rust includes −1 but excludes 1; the real formula vanishes at −1. -/
theorem windowF_error {fl : ℝ → ℝ} (hf : Arithmetic fl) (t : ℝ) :
    |windowF fl t - window t| ≤ 70*fpE := by
  by_cases h : -1 ≤ t ∧ t < 1
  · have he : window t = inside t := by
      rcases h.1.eq_or_lt with q|q
      · subst t; norm_num [window, inside, Real.cos_two_pi]
      · exact ite_eq_left (abs_lt.mpr ⟨q,h.2⟩)
    rw [he]; exact inner_window hf h
  · have hh : ¬ |t| < 1 := fun ht => h ⟨(abs_lt.mp ht).1.le, (abs_lt.mp ht).2⟩
    rw [windowF, ite_eq_right h, window, ite_eq_right hh]; norm_num [fpE]

/-- The zero extension is globally Lipschitz, even for a rounded position that
    crosses a support boundary. The 100ε budget includes argument formation. -/
theorem window_budget {fl : ℝ → ℝ} (hf : Arithmetic fl) {u p K j : ℕ}
    (hp : p < u) (hk : K ≤ 128) (hj : j ∈ taps K) :
    |wF fl K u p j - window (offset K (frac u p) j / (K+1:ℝ))| ≤ 100*fpE := by
  obtain ⟨hx,hu⟩ := position_error hf hp hk hj
  let t := offset K (frac u p) j / (K+1:ℝ)
  let y := xF fl K u p j / (K+1:ℝ)
  have e : fpE = 1/17592186044416 := rfl
  have hn : 1 ≤ (K:ℝ)+1 := by simp
  have hy : |y| ≤ 512 := by
    unfold y; rw [abs_div, abs_of_pos (by positivity : 0 < (K:ℝ)+1), div_le_iff₀ (by positivity)]; linarith
  have hyt : |y-t| ≤ 2*fpE := by
    unfold y t; rw [← sub_div, abs_div, abs_of_pos (by positivity : 0 < (K:ℝ)+1)]
    exact (div_le_self (abs_nonneg _) hn).trans hx
  have hft := (abs_sub_le (fl y) y t).trans (add_le_add (hf.rounded _ hy) hyt)
  have hd : ∀ x ∈ (Set.univ : Set ℝ), DifferentiableAt ℝ window x :=
    fun x _ => (window_deriv x).differentiableAt
  have hb : ∀ x ∈ (Set.univ : Set ℝ), ‖deriv window x‖ ≤ 3 := by
    intro x _; rw [Real.norm_eq_abs]; linarith [slope_bound x, pi_coarse]
  have hm := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_deriv_le hd hb
    (Set.mem_univ t) (Set.mem_univ (fl y))
  rw [Real.norm_eq_abs, Real.norm_eq_abs] at hm
  exact (abs_sub_le _ (window (fl y)) _).trans
    ((add_le_add (windowF_error hf (fl y)) hm).trans (by linarith))

end Fir
