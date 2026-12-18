module

public import Fir.Chebyshev
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Reconstruct 2K+1 signed integer taps from the centre and the K positive offsets. -/
def mirror (c : ℤ) (xs : List ℤ) (j : ℕ) : ℤ :=
  if j = xs.length then c else xs[(j-xs.length)+(xs.length-j)-1]?.getD 0

private theorem symmetric_sum (K : ℕ) (f : ℕ → ℂ) :
    (∑ j ∈ taps K, f j) = f K + ∑ j ∈ range K, (f (K+(j+1)) + f (K-1-j)) := by
  unfold taps
  rw [show 2*K+1 = K+(K+1) by omega, sum_range_add,
    sum_range_succ' (fun i => f (K+i)) K, sum_add_distrib, sum_range_reflect f K]
  simp only [add_zero]; ring

private theorem waves_sum (ω : ℝ) (n : ℕ) (xs : List ℤ) :
    waves ω n xs = ∑ j ∈ range xs.length, (xs[j]?.getD 0:ℝ) * Real.cos (((n+j:ℕ):ℝ)*ω) := by
  induction xs generalizing n with
  | nil => simp [waves]
  | cons a as ih =>
    rw [List.length_cons, sum_range_succ', waves, ih, add_comm]
    simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.getD_some,
      Nat.add_zero, Nat.add_right_comm n 1, Nat.add_assoc]

private theorem mirror_pair (c : ℤ) (xs : List ℤ) (ω : ℝ) (j : ℕ) (hj : j < xs.length) :
    let f := term xs.length 0 (decode ∘ mirror c xs) ω
    f (xs.length+(j+1)) + f (xs.length-1-j) =
      2 * ((↑(xs[j]?.getD 0):ℂ) * (Real.cos (((1+j:ℕ):ℝ)*ω) : ℂ)) / (scale:ℂ) := by
  let K := xs.length
  have hr : mirror c xs (K+(j+1)) = xs[j]?.getD 0 := by
    unfold mirror; rw [ite_eq_right (by unfold K; omega), show
      K+(j+1)-xs.length+(xs.length-(K+(j+1)))-1 = j by unfold K; omega]
  have hl : mirror c xs (K-1-j) = xs[j]?.getD 0 := by
    unfold mirror; rw [ite_eq_right (by unfold K; omega), show
      K-1-j-xs.length+(xs.length-(K-1-j))-1 = j by unfold K; omega]
  have hrw : ω * offset K 0 (K+(j+1)) = ((1+j:ℕ):ℝ)*ω := by
    unfold offset; push_cast; ring
  have hlw : ω * offset K 0 (K-1-j) = -(((1+j:ℕ):ℝ)*ω) := by
    have hn : j < K := hj
    unfold offset
    rw [Nat.cast_sub (by omega : j ≤ K-1), Nat.cast_sub (by omega : 1 ≤ K)]
    push_cast; ring
  dsimp only [term, Function.comp_apply]
  rw [hr, hl, hrw, hlw, Complex.ofReal_cos, Complex.cos, cis, cis, Complex.ofReal_neg,
    decode, Complex.ofReal_div, Complex.ofReal_intCast]
  ring

/-- The same complex transfer function as M1, including the phase convention.
    For reflected integer taps at a = 0 it is exactly real. -/
theorem mirror_response (c : ℤ) (xs : List ℤ) (ω : ℝ) :
    H xs.length 0 (decode ∘ mirror c xs) ω =
      (↑(((c:ℝ)+2*waves ω 1 xs)/scale) : ℂ) := by
  have h0 : term xs.length 0 (decode ∘ mirror c xs) ω xs.length = (c:ℂ)/scale := by
    simp [term, offset, cis, mirror, decode]
  rw [H, symmetric_sum, h0, waves_sum]
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_sum,
    Complex.ofReal_intCast, Complex.ofReal_ofNat, add_div, mul_sum]
  simp only [div_eq_mul_inv, sum_mul]
  congr 1
  refine sum_congr rfl (fun j hj => ?_)
  simpa only [div_eq_mul_inv] using mirror_pair c xs ω j (mem_range.mp hj)

end Fir
