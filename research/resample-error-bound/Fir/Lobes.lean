module

public import Fir.Model

/-!
# Paired triangular envelopes away from the centre

For `j = 0, …, K-1`, set `x = 1 - b (j+1)` and write `[t]₊ = max 0 t`.
The target is `∑ 2b ([x+ba]₊ + [x-ba]₊) ≤ 2` for `0 ≤ a < 1`, `0 ≤ b ≤ 1`.
The pair is largest at the limiting shift `a = 1`. Its contribution is bounded by
`T(x+b) - T(x)` for `T(t) = 2 [t]₊ (b + [t-b]₊)`. The differences telescope
from `T(1) = 2` to a nonnegative remainder, even when the sum is empty.
-/

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

private def lobeTail (b t : ℝ) : ℝ := 2 * max 0 t * (b + max 0 (t - b))

private theorem lobe_pair_shift {x t b : ℝ} (ht : 0 ≤ t) (htb : t ≤ b) :
    max 0 (x + t) + max 0 (x - t) ≤ max 0 (x + b) + max 0 (x - b) := by
  rcases le_total (x - t) 0 with h | h
  · rw [max_eq_left h, add_zero]
    exact (max_le_max le_rfl (add_le_add le_rfl htb)).trans
      (le_add_of_nonneg_right (le_max_left _ _))
  · rw [max_eq_right h, max_eq_right (show 0 ≤ x + t by linarith only [h, ht])]
    linarith only [le_max_right (0 : ℝ) (x + b), le_max_right (0 : ℝ) (x - b)]

private theorem lobe_step {b : ℝ} (hb : 0 ≤ b) (x : ℝ) :
    2 * b * (max 0 (x + b) + max 0 (x - b)) ≤ lobeTail b (x + b) - lobeTail b x := by
  -- After cancellation the only possible slack is 0, x² or b², up to a factor of 2.
  have h : max 0 (x - b) * (b + max 0 x) ≤ max 0 x * (max 0 (x + b) - b) := by
    rcases le_total x 0 with hx | hx
    · rw [max_eq_left hx, max_eq_left (sub_nonpos.mpr (hx.trans hb))]
      simp
    · rw [max_eq_right hx, max_eq_right (add_nonneg hx hb)]
      rcases le_total (x - b) 0 with hxb | hxb
      · rw [max_eq_left hxb]
        linarith only [sq_nonneg x]
      · rw [max_eq_right hxb]
        linarith only [sq_nonneg b]
  unfold lobeTail
  rw [add_sub_cancel_right]
  linarith only [h]

/-- For any radius `K`, phase `0 ≤ a < 1` and scale `0 ≤ b ≤ 1`, the paired
triangular envelopes at the `2K` noncentral offsets have total mass at most `2`. -/
theorem lobe_pair_bound (K : ℕ) {a b : ℝ} (ha : a ∈ Set.Ico (0:ℝ) 1)
    (hb : b ∈ Set.Icc (0:ℝ) 1) :
    (∑ j ∈ range K, (2*b*max 0 (1-b*((j:ℝ)+1-a)) + 2*b*max 0 (1-b*((j:ℝ)+1+a)))) ≤ 2 := by
  let T (j : ℕ) := lobeTail b (1 - b * j)
  calc
    _ ≤ ∑ j ∈ range K, (T j - T (j+1)) := by
      refine sum_le_sum fun j _ => ?_
      dsimp only [T]
      push_cast
      rw [← mul_add,
        show 1-b*((j:ℝ)+1-a) = 1-b*((j:ℝ)+1) + b*a by ring,
        show 1-b*((j:ℝ)+1+a) = 1-b*((j:ℝ)+1) - b*a by ring,
        show 1-b*(j:ℝ) = 1-b*((j:ℝ)+1) + b by ring]
      have hs := lobe_pair_shift (x := 1-b*((j:ℝ)+1)) (mul_nonneg hb.1 ha.1)
        (mul_le_of_le_one_right hb.1 ha.2.le)
      exact (mul_le_mul_of_nonneg_left hs (mul_nonneg (by norm_num) hb.1)).trans
        (lobe_step hb.1 _)
    _ = T 0 - T K := sum_range_sub' T K
    _ ≤ T 0 := sub_le_self _ (by
      have := hb.1
      unfold T lobeTail
      positivity)
    _ = 2 := by
      simp only [T, lobeTail, Nat.cast_zero, mul_zero, sub_zero, max_eq_right zero_le_one,
        max_eq_right (sub_nonneg.mpr hb.2)]
      ring

end Fir
