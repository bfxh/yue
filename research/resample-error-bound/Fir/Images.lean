module

public import Fir.Scheduled

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- DFT of the actual demodulated response (not the error). -/
def observedBin (rows : List (List ℤ)) (K u d : ℕ) (ω : ℝ) (k : ℕ) : ℂ :=
  imageAt rows K u d ω 0 k

private theorem orthogonal {u k : ℕ} (hk : 0 < k) (hku : k < u) :
    (∑ n ∈ range u, cis (-(2*π*(k:ℤ)*n/u))) = 0 := by
  have hu := hk.trans hku
  have hu0 : 0 < (u:ℝ) := by positivity
  have hk0 : 0 < (k:ℝ) := by positivity
  have hku0 : (k:ℝ) < u := by exact_mod_cast hku
  let t := -(2*π*k/u : ℝ)
  let z := cis t
  have hz : z ≠ 1 := by
    intro h
    have hi : Real.cos t = 1 := by
      have hh := congrArg Complex.re h
      simpa only [z, cis, Complex.exp_ofReal_mul_I_re, Complex.one_re] using hh
    have hlow : -(2*π) < t := by
      unfold t; rw [neg_lt_neg_iff, div_lt_iff₀ hu0]
      exact mul_lt_mul_of_pos_left hku0 (by positivity)
    have hneg : t < 0 := neg_neg_of_pos (by positivity)
    have hzero := (Real.cos_eq_one_iff_of_lt_of_lt hlow (by linarith [Real.pi_pos])).mp hi
    linarith
  have hp (n : ℕ) : cis (-(2*π*(k:ℤ)*n/u)) = z^n := by
    unfold z cis t
    rw [← Complex.exp_nat_mul]
    push_cast; congr 1; ring
  have hn : z^u = 1 := by
    rw [← hp, show -(2*π*(k:ℤ)*u/u : ℝ) = 2*π*((-(k:ℤ) : ℤ):ℝ) by
      push_cast; field_simp]
    unfold cis; push_cast
    convert Complex.exp_int_mul_two_pi_mul_I (-(k:ℤ)) using 2
    push_cast; ring
  simp only [hp]
  have h := sum_range_succ' (fun n => z^n) u
  rw [sum_range_succ, hn, pow_zero] at h
  simp only [pow_succ, ← sum_mul] at h
  exact (mul_eq_zero.mp (show (∑ n ∈ range u, z^n) * (z-1) = 0 by
    rw [mul_sub, mul_one, ← add_right_cancel h, sub_self])).resolve_right (sub_ne_zero.mpr hz)

/-- A nonzero bin receives no contribution from a constant ideal gain.
    This bounds actual passband images as well as folded stopband leakage. -/
theorem noncarrier_bound {rows : List (List ℤ)} {K u d k : ℕ} {ω ε : ℝ} {b : ℂ}
    (h : RateBound rows K u d ω b ε) (hk : 0 < k) (hku : k < u) :
    ‖observedBin rows K u d ω k‖ ≤ ε := by
  have eq : observedBin rows K u d ω k = imageAt rows K u d ω b k := by
    simp only [observedBin, imageAt, sub_zero, sub_mul, sum_sub_distrib, ← mul_sum,
      orthogonal hk hku, mul_zero]
  rw [eq]; exact h.imageError _

/-- The carrier bin is within ε of b, including when b = 0. -/
theorem carrier_bound {rows : List (List ℤ)} {K u d : ℕ} {ω ε : ℝ} {b : ℂ}
    (hu : 0 < u) (h : RateBound rows K u d ω b ε) :
    ‖observedBin rows K u d ω 0 - b‖ ≤ ε := by
  have eq : observedBin rows K u d ω 0 - b = imageAt rows K u d ω b 0 := by
    have h0 : cis 0 = 1 := by simp [cis]
    have hne : (u:ℂ) ≠ 0 := by exact_mod_cast hu.ne'
    simp only [observedBin, imageAt, Int.ofNat_zero, Int.cast_zero, sub_zero, mul_zero, zero_mul,
      zero_div, neg_zero, h0, mul_one, sum_sub_distrib, sum_const, card_range, nsmul_eq_mul]
    field_simp
  rw [eq]; exact h.imageError _

end Fir
