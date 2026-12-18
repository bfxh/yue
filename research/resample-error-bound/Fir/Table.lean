module

public import Fir.Quantize

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- All sums use the 2K+1 Rust tap indices. Distances use normalized samples. -/
def l1 (K : ℕ) (f g : ℕ → ℝ) : ℝ := ∑ j ∈ taps K, |f j - g j|
def dcErr (K : ℕ) (h : ℕ → ℝ) := |1 - ∑ j ∈ taps K, h j|
def pre (ρ : ℕ → ℝ) (j : ℕ) := quant (ρ j)
def correction (K : ℕ) (ρ : ℕ → ℝ) : ℤ := 1073741824 - ∑ j ∈ taps K, pre ρ j
def clamp32 (z : ℤ) := min (max z (-2147483648)) 2147483647
def delta (K : ℕ) (ρ : ℕ → ℝ) : ℤ :=
  clamp32 (pre ρ K + correction K ρ) - pre ρ K
def table (K : ℕ) (ρ : ℕ → ℝ) (j : ℕ) : ℤ :=
  pre ρ j + if j = K then delta K ρ else 0
def loss (K : ℕ) (ρ : ℕ → ℝ) := |decode (delta K ρ) - decode (correction K ρ)|
def budget (K : ℕ) (ρ h : ℕ → ℝ) (F : ℝ) :=
  2 * ((2*(K:ℝ)+1) * (F + unitErr)) + dcErr K h + loss K ρ

private theorem mid (K : ℕ) : K ∈ taps K := mem_range.mpr (by omega)
private theorem dc_identity (K : ℕ) (ρ : ℕ → ℝ) :
    decode (correction K ρ) = 1 - ∑ j ∈ taps K, decode (pre ρ j) := by
  unfold correction decode scale
  simp only [Int.cast_sub, Int.cast_sum, div_eq_mul_inv, ← sum_mul]
  norm_num
  ring

/-- DC is exact iff the signed i32 clamp loses nothing. Quantization before
    this step need not preserve the sum. -/
theorem dc_loss (K : ℕ) (ρ : ℕ → ℝ) : dcErr K (decode ∘ table K ρ) = loss K ρ := by
  unfold dcErr loss
  rw [dc_identity]
  have he : (∑ j ∈ taps K, (decode ∘ table K ρ) j) =
      (∑ j ∈ taps K, decode (pre ρ j)) + decode (delta K ρ) := by
    simp only [Function.comp_apply, table, decode, Int.cast_add, add_div, sum_add_distrib]
    congr 1
    simp only [div_eq_mul_inv, ← sum_mul, ← Int.cast_sum, sum_ite_eq', mid, ite_true]
  rw [he, abs_sub_comm (decode (delta K ρ))]
  congr 1; ring

theorem no_loss {K : ℕ} {ρ : ℕ → ℝ}
    (lo : -2147483648 ≤ pre ρ K + correction K ρ)
    (hi : pre ρ K + correction K ρ ≤ 2147483647) : loss K ρ = 0 := by
  unfold loss delta clamp32
  rw [max_eq_left lo, min_eq_left hi, add_sub_cancel_left, sub_self, abs_zero]

private theorem pre_error {K : ℕ} {ρ h : ℕ → ℝ} {F : ℝ}
    (hy : ∀ j ∈ taps K, |h j| ≤ 1) (hf : ∀ j ∈ taps K, |ρ j - h j| ≤ F) :
    l1 K (decode ∘ pre ρ) h ≤ (2*(K:ℝ)+1) * (F + unitErr) := by
  unfold l1
  calc
    _ ≤ ∑ _j ∈ taps K, (F + unitErr) := sum_le_sum fun j hj => quant_error (hy j hj) (hf j hj)
    _ = _ := by simp [taps, mul_add]

/-- Table ℓ¹ error in sample units. Factor 2 pays for re-injecting the
    initial rounding residual at the centre. DC bias and i32 clamp loss are explicit. -/
theorem table_error {K : ℕ} {ρ h : ℕ → ℝ} {F : ℝ}
    (hy : ∀ j ∈ taps K, |h j| ≤ 1) (hf : ∀ j ∈ taps K, |ρ j - h j| ≤ F) :
    l1 K (decode ∘ table K ρ) h ≤ budget K ρ h F := by
  let f := decode ∘ pre ρ
  have hpre := pre_error hy hf
  have hsum : |(∑ j ∈ taps K, h j) - ∑ j ∈ taps K, f j| ≤ l1 K f h := by
    rw [abs_sub_comm, ← sum_sub_distrib]
    exact abs_sum_le_sum_abs _ _
  have hdc : |decode (correction K ρ)| ≤ dcErr K h + l1 K f h := by
    rw [dc_identity]
    exact (abs_sub_le 1 (∑ j ∈ taps K, h j) _).trans (add_le_add le_rfl hsum)
  have hdelta : |decode (delta K ρ)| ≤ loss K ρ + |decode (correction K ρ)| := by
    unfold loss
    linarith [abs_sub_abs_le_abs_sub (decode (delta K ρ)) (decode (correction K ρ))]
  have move : l1 K (decode ∘ table K ρ) h ≤ l1 K f h + |decode (delta K ρ)| := by
    unfold l1
    calc
      _ ≤ ∑ j ∈ taps K, (|f j - h j| + if j = K then |decode (delta K ρ)| else 0) := by
        apply sum_le_sum
        intro j _
        by_cases hj : j = K
        · simp only [Function.comp_apply, table, hj, ite_true, f, decode, Int.cast_add, add_div]
          rw [add_sub_right_comm]
          exact abs_add_le _ _
        · simp [table, hj, f]
      _ = _ := by simp only [sum_add_distrib, sum_ite_eq', mid, ite_true]
  unfold budget
  change l1 K f h ≤ _ at hpre
  linarith

/-- Applies to arbitrary real coefficient tables; all complex exponentials
    have unit norm, so no additional factor depending on K or frequency. -/
theorem response_l1 (K : ℕ) (a ω : ℝ) (f g : ℕ → ℝ) :
    ‖H K a f ω - H K a g ω‖ ≤ l1 K f g := by
  unfold H l1
  rw [← sum_sub_distrib]
  refine (norm_sum_le _ _).trans (sum_le_sum fun j _ => ?_)
  unfold term
  rw [← sub_mul, ← Complex.ofReal_sub, norm_mul, norm_cis, mul_one, Complex.norm_real,
    Real.norm_eq_abs]

/-- Linear response of the actual normalized integer table versus the ideal
    complex target: M1/M2 cell bound plus the M4 implementation budget. -/
theorem quantized_band {K : ℕ} {a β v r ω F : ℝ} {ρ : ℕ → ℝ} (b : ℂ)
    (ha : a ∈ Set.Ico (0:ℝ) 1) (hb : β ∈ Set.Icc (0:ℝ) 1)
    (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r)
    (hf : ∀ j ∈ taps K, |ρ j - black K a β j| ≤ F) :
    ‖H K a (decode ∘ table K ρ) ω - b‖ ≤
      budget K ρ (black K a β) F + E K a (black K a β) b v r := by
  exact (norm_sub_le_norm_sub_add_norm_sub _ (H K a (black K a β) ω) _).trans
    (add_le_add ((response_l1 _ _ _ _ _).trans
      (table_error (fun j _ => black_abs hb K a j) hf)) (cell_bound _ _ ha hr hw))

end Fir
