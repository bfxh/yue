module

public import Fir.Even
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Split each side of the prototype at its first zero. Only finitely many
    samples are present. Integer indexing is relative to the centre m = 0,
    not to the largest tap, which may be the next one for a late phase. -/

def sideTap (K : ℕ) (b t : ℝ) (j : ℕ) : ℝ :=
  let x := (j:ℝ)+1+t
  proto b x * window (x/(K+1:ℝ))

def tent (b t : ℝ) (j : ℕ) : ℝ := 2*b*max 0 (1-b*((j:ℝ)+1+t))

private theorem triangle {y : ℝ} (hy : 0 < y) (h : y < 1) :
    Real.sinc (π*y) ∈ Set.Icc (0:ℝ) (2*(1-y)) := by
  have hπ := Real.pi_pos
  have h₀ : 0 < π*y := by positivity
  constructor
  · rw [Real.sinc_of_ne_zero h₀.ne']
    exact div_nonneg (Real.sin_pos_of_pos_of_lt_pi h₀ (by nlinarith)).le h₀.le
  · rcases le_total y (1/2) with h1|h1
    · linarith [Real.sinc_le_one (π*y)]
    have he := Real.sin_le (show 0 ≤ π-π*y by nlinarith)
    rw [Real.sin_pi_sub] at he
    rw [Real.sinc_of_ne_zero h₀.ne', div_le_iff₀ h₀]
    have hz : 0 ≤ (π-π*y)*(2*y-1) := mul_nonneg (by nlinarith) (by linarith)
    linarith

private theorem head_tap (K j : ℕ) {b t : ℝ} (hb : 0 < b) (ht : -1 < t)
    (hi : b*((j:ℝ)+1+t) < 1) : sideTap K b t j ∈ Set.Icc (0:ℝ) (tent b t j) := by
  let x := (j:ℝ)+1+t
  have hx : 0 < x := by unfold x; linarith [Nat.cast_nonneg (α := ℝ) j]
  have h := triangle (mul_pos hb hx) hi
  have hw := window_bounds (x / (K+1:ℝ))
  change b * Real.sinc (π*b*x) * window (x/(K+1:ℝ)) ∈ Set.Icc (0:ℝ) (2*b*max 0 (1-b*x))
  rw [mul_assoc π, max_eq_right (sub_nonneg.mpr hi.le)]
  have hp := mul_nonneg hb.le h.1
  exact ⟨mul_nonneg hp hw.1, (mul_le_of_le_one_right hp hw.2).trans
    (by linarith only [mul_le_mul_of_nonneg_left h.2 hb.le])⟩

/-- Find the positive-lobe prefix and bound it by the full nonnegative tent.
    If n=K there is no tail; no lower bound on b besides strict positivity. -/
theorem side_split (K : ℕ) {b t : ℝ} (hb : 0 < b) (ht : -1 < t) :
    ∃ n ≤ K, (n = K ∨ 1 ≤ b*((n:ℝ)+1+t)) ∧
      (∑ j ∈ range n, sideTap K b t j) ∈ Set.Icc (0:ℝ) (∑ j ∈ range K, tent b t j) := by
  have cut : ∃ n ≤ K, (n = K ∨ 1 ≤ b*((n:ℝ)+1+t)) ∧ ∀ j < n, b*((j:ℝ)+1+t) < 1 := by
    have exists_cut : ∃ i : ℕ, i = K ∨ 1 ≤ b*((i:ℝ)+1+t) := ⟨K,Or.inl rfl⟩
    refine ⟨Nat.find exists_cut, Nat.find_min' exists_cut (Or.inl rfl), Nat.find_spec exists_cut, ?_⟩
    intro j hj
    exact lt_of_not_ge (fun h => Nat.find_min exists_cut hj (Or.inr h))
  obtain ⟨n,hn,hz,hlt⟩ := cut
  refine ⟨n,hn,hz, ?_, ?_⟩
  · exact sum_nonneg fun j hj => (head_tap K j hb ht (hlt j (mem_range.mp hj))).1
  · calc
      _ ≤ ∑ j ∈ range n, tent b t j :=
        sum_le_sum fun j hj => (head_tap K j hb ht (hlt j (mem_range.mp hj))).2
      _ ≤ _ := sum_le_sum_of_subset_of_nonneg (range_mono hn) (fun j _ _ => by
        unfold tent; positivity)

private theorem window_even (t : ℝ) : window (-t) = window t := by
  simp [window, inside, mul_neg]

/-- Both sides use the same positive-distance profile, with shifts −a and +a. -/
theorem offcenter_identity (K : ℕ) (a b : ℝ) :
    (∑ j ∈ taps K, black K a b j) = black K a b K +
      ((∑ j ∈ range K, sideTap K b (-a) j) + ∑ j ∈ range K, sideTap K b a j) := by
  unfold taps
  rw [show 2*K+1 = K+(K+1) by omega, sum_range_add,
    sum_range_succ' (fun j => black K a b (K+j)) K, add_zero,
    ← sum_range_reflect (black K a b) K]
  have hr (j : ℕ) : black K a b (K+(j+1)) = sideTap K b (-a) j := by
    unfold black rect sideTap
    rw [show offset K a (K+(j+1)) = (j:ℝ)+1+ -a by unfold offset; push_cast; ring]
  have hl : (∑ j ∈ range K, black K a b (K-1-j)) = ∑ j ∈ range K, sideTap K b a j := by
    apply sum_congr rfl
    intro j hj
    have hm := mem_range.mp hj
    have ho : offset K a (K-1-j) = -((j:ℝ)+1+a) := by
      unfold offset
      rw [Nat.cast_sub (by omega : j ≤ K-1), Nat.cast_sub (by omega : 1 ≤ K)]
      push_cast; ring
    unfold black rect sideTap proto
    rw [ho, neg_div, window_even, mul_neg, Real.sinc_neg]
  rw [hl]; simp only [hr]; ring

end Fir
