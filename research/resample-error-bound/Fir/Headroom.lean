module

public import Fir.Even

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Compare two centre-corrected filters. The real reference makes exactly
    the same DC correction, without rounding. The correction is not discarded
    when the comparison target is the uncorrected sinc instead. -/

def balance (K : ℕ) (f : ℕ → ℝ) : ℝ := 1 - ∑ j ∈ taps K, f j
def normalized (K : ℕ) (f : ℕ → ℝ) (j : ℕ) := f j + if j = K then balance K f else 0
def before (ρ : ℕ → ℝ) : ℕ → ℝ := decode ∘ pre ρ
def adjusted (K : ℕ) (ρ : ℕ → ℝ) := pre ρ K + correction K ρ

private theorem middle_mem (K : ℕ) : K ∈ taps K := mem_range.mpr (by omega)

/-- Additive normalization has unit DC response; no division by a small sum. -/
theorem normalized_sum (K : ℕ) (f : ℕ → ℝ) : (∑ j ∈ taps K, normalized K f j) = 1 := by
  simp only [normalized, sum_add_distrib, sum_ite_eq', middle_mem, ite_true, balance]
  ring

private theorem decode_plus (x y : ℤ) : decode (x+y) = decode x + decode y := by
  rw [decode, Int.cast_add, add_div]; rfl

private theorem balance_pre (K : ℕ) (ρ : ℕ → ℝ) :
    decode (correction K ρ) = balance K (before ρ) := by
  unfold correction balance before decode scale
  simp only [Function.comp_apply, Int.cast_sub, Int.cast_sum, div_eq_mul_inv, ← sum_mul]
  norm_num; ring

private theorem balance_lip (K : ℕ) (f g : ℕ → ℝ) :
    |balance K f - balance K g| ≤ l1 K f g := by
  unfold balance l1
  rw [sub_sub_sub_cancel_left, abs_sub_comm, ← sum_sub_distrib]
  exact abs_sum_le_sum_abs _ _

/-- A unit perturbation in ℓ¹ can change the centre by one more unit. -/
theorem normalize_lip (K : ℕ) (f g : ℕ → ℝ) :
    l1 K (normalized K f) (normalized K g) ≤ 2 * l1 K f g := by
  calc
    _ ≤ ∑ j ∈ taps K, (|f j - g j| + if j = K then |balance K f - balance K g| else 0) := by
      apply sum_le_sum
      intro j _
      by_cases hj : j = K
      · simp only [normalized, hj, ite_true, add_sub_add_comm]
        exact abs_add_le _ _
      · simp [normalized, hj]
    _ = l1 K f g + |balance K f - balance K g| := by
      simp only [l1, sum_add_distrib, sum_ite_eq', middle_mem, ite_true]
    _ ≤ _ := by linarith [balance_lip K f g]

private theorem pre_total {K : ℕ} {ρ f : ℕ → ℝ} (hk : K ≤ 128)
    (hf : ∀ j ∈ taps K, |f j| ≤ 1) (he : ∀ j ∈ taps K, |ρ j - f j| ≤ 1/2500000) :
    2 * l1 K (before ρ) f + unitErr ≤ 1/4800 := by
  have h : l1 K (before ρ) f ≤ (2*(K:ℝ)+1)*(1/2500000+unitErr) := by
    calc
      _ ≤ ∑ _j ∈ taps K, (1/2500000 + unitErr) :=
        sum_le_sum fun j hj => quant_error (hf j hj) (he j hj)
      _ = _ := by simp [taps, mul_add]
  have hc : (K:ℝ) ≤ 128 := by exact_mod_cast hk
  unfold unitErr scale at h ⊢
  linarith

/-- Sufficient headroom theorem. K≤128 and the uniform pre-quantization error
    1/2500000 move a real centre bounded by 5/3 to within 7/4 of zero. -/
theorem adjusted_bound {K : ℕ} {ρ f : ℕ → ℝ} (hk : K ≤ 128)
    (hf : ∀ j ∈ taps K, |f j| ≤ 1) (he : ∀ j ∈ taps K, |ρ j - f j| ≤ 1/2500000)
    (hc : |normalized K f K| ≤ 5/3) : |adjusted K ρ| ≤ 1879048192 := by
  have ht := pre_total hk hf he
  have hn : |normalized K (before ρ) K - normalized K f K| ≤
      l1 K (normalized K (before ρ)) (normalized K f) :=
    single_le_sum (f := fun j => |normalized K (before ρ) j - normalized K f j|)
      (fun j _ => abs_nonneg _) (middle_mem K)
  have hu : 0 ≤ unitErr := by norm_num [unitErr, scale]
  have hh : |normalized K (before ρ) K| ≤ 7/4 := by
    linarith [abs_sub_abs_le_abs_sub (normalized K (before ρ) K) (normalized K f K),
      normalize_lip K (before ρ) f]
  have hdc : decode (adjusted K ρ) = normalized K (before ρ) K := by
    rw [adjusted, decode_plus, balance_pre, normalized, ite_eq_left rfl]; rfl
  rw [← hdc, decode, scale, abs_div, abs_of_pos (by norm_num : (0:ℝ) < 1073741824)] at hh
  exact_mod_cast (show |(adjusted K ρ:ℝ)| ≤ 1879048192 by linarith)

/-- With the certified margin the i32 clamp is the identity, not merely bounded. -/
theorem table_normalized {K : ℕ} {ρ : ℕ → ℝ} (ha : |adjusted K ρ| ≤ 1879048192) :
    loss K ρ = 0 ∧ (decode ∘ table K ρ) = normalized K (before ρ) := by
  rw [abs_le, adjusted] at ha
  have lo : -2147483648 ≤ pre ρ K + correction K ρ := by omega
  have hi : pre ρ K + correction K ρ ≤ 2147483647 := by omega
  refine ⟨no_loss lo hi, ?_⟩
  have hδ : delta K ρ = correction K ρ := by
    rw [delta, clamp32, max_eq_left lo, min_eq_left hi, add_sub_cancel_left]
  funext j
  simp only [Function.comp_apply, table, decode_plus, hδ, normalized]
  by_cases hj : j = K
  · rw [ite_eq_left hj, ite_eq_left hj, balance_pre]; rfl
  · simp [hj, before, decode]

/-- Total ℓ¹ budget including the final output shift; applies only relative to
    the normalized real row, not to the brick-wall response. -/
theorem normalized_l1 {K : ℕ} {ρ f : ℕ → ℝ} (hk : K ≤ 128)
    (hf : ∀ j ∈ taps K, |f j| ≤ 1) (he : ∀ j ∈ taps K, |ρ j - f j| ≤ 1/2500000)
    (ha : |adjusted K ρ| ≤ 1879048192) :
    l1 K (decode ∘ table K ρ) (normalized K f) + unitErr ≤ 1/4800 := by
  rw [(table_normalized ha).2]
  exact (add_le_add_left (normalize_lip K (before ρ) f) unitErr).trans (pre_total hk hf he)

end Fir
