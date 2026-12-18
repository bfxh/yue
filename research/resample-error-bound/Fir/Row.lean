module

public import Fir.Power

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A stored integer phase read in chronological order, zero outside the row. -/
def coeff (xs : List ℤ) (j : ℕ) : ℝ := decode (xs[j]?.getD 0)

private theorem series_sum (ω : ℝ) (xs : List ℤ) :
    series ω xs = ∑ j ∈ range xs.length, (xs[j]?.getD 0 : ℂ) * cis (ω*j) := by
  induction xs with
  | nil => simp [series]
  | cons a xs ih =>
    rw [List.length_cons, sum_range_succ', series, ih, mul_sum, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.cast_zero, mul_zero, show cis 0 = 1 by simp [cis], mul_one]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [Nat.cast_add, Nat.cast_one, mul_add, mul_one, cis_add]; ring

private theorem weighted_get (xs : List ℤ) (u w : ℤ) (j : ℕ) :
    (weighted u w xs)[j]?.getD 0 = (w + (j:ℤ)*u) * xs[j]?.getD 0 := by
  induction xs generalizing w j with
  | nil => simp [weighted]
  | cons a xs ih =>
    cases j with
    | zero => simp [weighted]
    | succ j =>
      simp only [weighted, List.getElem?_cons_succ, ih, Nat.cast_succ]
      ring

private theorem weighted_len (xs : List ℤ) (u w : ℤ) : (weighted u w xs).length = xs.length := by
  induction xs generalizing w with
  | nil => rfl
  | cons _ _ ih => simp [weighted, ih]

private theorem row_factor {xs : List ℤ} {K : ℕ} (hlen : xs.length = 2*K+1) (a ω : ℝ) :
    H K a (coeff xs) ω = cis (ω*(-(K:ℝ)-a)) * series ω xs / (scale:ℂ) := by
  rw [series_sum, hlen, H, mul_sum, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl (fun j _ => ?_)
  unfold term coeff decode
  rw [show ω*offset K a j = ω*(-(K:ℝ)-a) + ω*j by unfold offset; ring, cis_add,
    Complex.ofReal_div, Complex.ofReal_intCast]
  ring

theorem row_norm {xs : List ℤ} {K : ℕ} (hlen : xs.length = 2*K+1) (a ω : ℝ) :
    ‖H K a (coeff xs) ω‖ = ‖series ω xs‖ / 1073741824 := by
  rw [row_factor hlen, norm_div, norm_mul, norm_cis, one_mul, Complex.norm_real, Real.norm_eq_abs]
  norm_num [scale]

/-- Exact DC anchor needed for controlling complex error by integrating D. -/
theorem row_dc {xs : List ℤ} {K : ℕ} (hlen : xs.length = 2*K+1)
    (hdc : xs.sum = 1073741824) (a : ℝ) : H K a (coeff xs) 0 = 1 := by
  have hz (ys : List ℤ) : series 0 ys = ys.sum := by
    induction ys with
    | nil => simp [series]
    | cons _ _ ih => simp [series, cis, ih]
  rw [row_factor hlen, hz, hdc]
  norm_num [cis, scale]

/-- Multiply the derivative taps by u to clear the exact fractional delay.
    No approximate phase angles or interpolated rows enter this equality. -/
theorem row_derivative {xs : List ℤ} {K u : ℕ} (hlen : xs.length = 2*K+1)
    (hu : 0 < u) (p : ℕ) (ω : ℝ) :
    ‖D K (frac u p) (coeff xs) ω‖ =
      ‖series ω (weighted u (-((u:ℤ)*K)-p) xs)‖ / (u*1073741824 : ℝ) := by
  have hn : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
  let t := -((u:ℤ)*K)-p
  have he : D K (frac u p) (coeff xs) ω =
      (cis (ω*(-(K:ℝ)-frac u p)) * Complex.I) * series ω (weighted u t xs) /
        ((u:ℂ) * (scale:ℂ)) := by
    rw [D, series_sum, weighted_len, hlen, mul_sum, div_eq_mul_inv, sum_mul]
    refine sum_congr rfl (fun j _ => ?_)
    unfold term coeff decode
    rw [show ω*offset K (frac u p) j = ω*(-(K:ℝ)-frac u p) + ω*j by unfold offset; ring,
      cis_add, weighted_get]
    unfold t offset frac scale
    push_cast
    field_simp
    ring
  rw [he, norm_div, norm_mul, norm_mul, norm_mul, norm_cis, Complex.norm_I,
    Complex.norm_natCast, Complex.norm_real, Real.norm_eq_abs, one_mul, one_mul]
  norm_num [scale, t]

/-- For a checked row, square-amplitude and derivative bounds hold simultaneously
    anywhere in the closed cosine interval covered by (1+(d−1)cos θ)/d. -/
theorem pass_power {u K d ripple slope p : ℕ} {xs : List ℤ} (hu : 0 < u)
    (hc : passOK u K d ripple slope p xs = true) {ω θ : ℝ}
    (hh : (d:ℝ) * Real.cos ω = 1 + ((d:ℝ)-1) * Real.cos θ) :
    (ripple:ℝ)*|‖H K (frac u p) (coeff xs) ω‖^2 - 1| ≤ 1 ∧
    (slope:ℝ)*‖D K (frac u p) (coeff xs) ω‖ ≤ 1 := by
  simp only [passOK, Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,_⟩,hx⟩,hy⟩ := hc
  have eq : (↑(d:ℤ):ℝ)*Real.cos ω = ((1:ℤ):ℝ) + (↑((d:ℤ)-1):ℝ) * Real.cos θ := by
    push_cast; exact hh
  have x := power_sound hx eq
  have y := power_sound hy eq
  rw [row_norm hl, row_derivative hl hu]
  push_cast at x y
  constructor
  · rw [div_pow, div_sub_one (by norm_num : (1073741824:ℝ)^2 ≠ 0), abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 1073741824^2), ← mul_div_assoc,
      div_le_iff₀ (by norm_num : (0:ℝ) < 1073741824^2)]
    norm_num at x ⊢; exact x
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (u:ℝ)*1073741824), one_mul]
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at y
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    nlinarith only [y]

end Fir
