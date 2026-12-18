module

public import Fir.Model

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

@[simp] theorem norm_cis (x : ℝ) : ‖cis x‖ = 1 := Complex.norm_exp_ofReal_mul_I _
theorem cis_add (x y : ℝ) : cis (x+y) = cis x * cis y := by
  simp only [cis, Complex.ofReal_add, add_mul, Complex.exp_add]

/-- Continuity includes the exact centre, without division by zero. -/
theorem continuous_proto (β : ℝ) : Continuous (proto β) := by
  unfold proto
  fun_prop

theorem offset_lt {K j : ℕ} {a : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1) (hj : j ∈ taps K) :
    |offset K a j| < (K:ℝ) + 1 := by
  have hj' : j ≤ 2*K := Nat.le_of_lt_succ (mem_range.mp hj)
  have hjr : (j:ℝ) ≤ 2*(K:ℝ) := by exact_mod_cast hj'
  unfold offset
  exact abs_lt.mpr ⟨by linarith [ha.2, Nat.cast_nonneg (α := ℝ) j], by linarith [ha.1]⟩

/-- Derivative with respect to angular frequency, after removing the ideal phase. -/
theorem response_deriv (K : ℕ) (a : ℝ) (h : ℕ → ℝ) (ω : ℝ) :
    HasDerivAt (H K a h) (D K a h ω) ω := by
  unfold H D term cis
  refine HasDerivAt.fun_sum (fun j _ => ?_)
  convert (((((hasDerivAt_id' ω).mul_const (offset K a j)).ofReal_comp).mul_const
    Complex.I).cexp.const_mul (h j : ℂ)) using 1; simp [mul_assoc]

private theorem remainder (x v ω : ℝ) (c : ℂ) (hs : |ω - v| * |x| ≤ 1) :
    ‖c * cis (ω*x) - c * cis (v*x) - (↑(ω-v) : ℂ) * (c * cis (v*x) * (↑x * Complex.I))‖
      ≤ ‖c‖ * (|ω-v| * |x|)^2 := by
  let z : ℂ := ↑(ω-v) * ↑x * Complex.I
  have hz : ‖z‖ = |ω-v| * |x| := by
    unfold z
    rw [norm_mul, Complex.norm_I, mul_one, norm_mul, Complex.norm_real,
      Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
  have hm : cis (ω*x) = cis (v*x) * Complex.exp z := by
    rw [show ω*x = v*x + (ω-v)*x by ring, cis_add]
    simp only [cis, z, Complex.ofReal_mul]
  rw [hm, show c * (cis (v*x) * Complex.exp z) - c * cis (v*x) -
      (↑(ω-v) : ℂ) * (c * cis (v*x) * (↑x * Complex.I)) =
      c * cis (v*x) * (Complex.exp z - 1 - z) by unfold z; ring,
      norm_mul, norm_mul, norm_cis, mul_one, ← hz]
  exact mul_le_mul_of_nonneg_left (Complex.norm_exp_sub_one_sub_id_le (hz.trans_le hs))
    (norm_nonneg _)

/-- Uniform complex error on one cell. The quadratic remainder has constant 1;
    (K+1)r ≤ 1 puts every exponential increment in the closed unit disk. -/
theorem cell_bound {K : ℕ} {a v r ω : ℝ} (h : ℕ → ℝ) (b : ℂ)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    ‖H K a h ω - b‖ ≤ E K a h b v r := by
  have r0 := (abs_nonneg _).trans hw
  let L : ℂ := ↑(ω-v) * D K a h v
  have ht : ‖H K a h ω - H K a h v - L‖ ≤ r^2 * moment K a h := by
    unfold H L D moment
    rw [← sum_sub_distrib, mul_sum, ← sum_sub_distrib, mul_sum]
    refine (norm_sum_le _ _).trans (sum_le_sum fun j hj => ?_)
    have hs : |ω-v| * |offset K a j| ≤ 1 :=
      (mul_le_mul hw (offset_lt ha hj).le (abs_nonneg _) r0).trans hr
    refine (remainder (offset K a j) v ω (h j) hs).trans ?_
    rw [Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs (offset K a j)]
    calc
      _ ≤ |h j| * (r^2 * offset K a j ^ 2) := by gcongr
      _ = _ := by ring
  have hl : ‖L‖ ≤ r * ‖D K a h v‖ := by
    rw [show L = _ from rfl, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hw (norm_nonneg _)
  unfold E
  calc
    _ = ‖(H K a h v - b + L) + (H K a h ω - H K a h v - L)‖ := by congr 1; ring
    _ ≤ _ := (norm_add_le _ _).trans (add_le_add
      ((norm_add_le _ _).trans (add_le_add le_rfl hl)) ht)

/-- Single-phase ideal sinc truncated to 2K+1 taps: pass target 1, stop target 0.
    The same finite-sum expression works without any infinite-series hypothesis. -/
theorem sinc_truncation {K : ℕ} {a β v r ω : ℝ}
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    (Pass β ω → ‖H K a (rect K a β) ω - 1‖ ≤ E K a (rect K a β) 1 v r) ∧
    (Stop β ω → ‖H K a (rect K a β) ω‖ ≤ E K a (rect K a β) 0 v r) := by
  exact ⟨fun _ => cell_bound _ _ ha hr hw, fun _ => by
    simpa only [sub_zero] using cell_bound (rect K a β) 0 ha hr hw⟩

end Fir
