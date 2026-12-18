module

public import Fir.M2

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Exact rational schedule. All positive ratios are allowed, even before reduction. -/
def phase (u d n : ℕ) := n*d % u
def center (u d n : ℕ) := n*d / u
def frac (u p : ℕ) : ℝ := (p : ℝ) / u
def beta (u d : ℕ) : ℝ := min 1 ((u : ℝ) / d)
def kernel (K u d p : ℕ) := black K (frac u p) (beta u d)
def poly (K u d n : ℕ) (ω : ℝ) :=
  H K (frac u (phase u d n)) (kernel K u d (phase u d n)) ω

/-- The uncentred FIR applied to the actual q+m sample times of a steady tone. -/
def tone (K u d n : ℕ) (ω : ℝ) :=
  ∑ j ∈ taps K, (kernel K u d (phase u d n) j : ℂ) *
    cis (ω * ((center u d n : ℝ) + j - K))

/-- Folded angle, in radians per output sample. -/
def fold (u d : ℕ) (ω : ℝ) (k : ℤ) : ℝ := ω*d/u - 2*π*k

theorem frac_mem {u p : ℕ} (hp : p < u) : frac u p ∈ Set.Ico (0:ℝ) 1 := by
  have hu : 0 < (u:ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hp)
  exact ⟨by unfold frac; positivity, (div_lt_one hu).mpr (by exact_mod_cast hp)⟩

theorem schedule {u : ℕ} (hu : 0 < u) (d n : ℕ) :
    (center u d n : ℝ) + frac u (phase u d n) = (n:ℝ)*d/u := by
  have hu' : (u:ℝ) ≠ 0 := by positivity
  have ht : (center u d n : ℝ) * u + phase u d n = (n:ℝ)*d := by
    exact_mod_cast (show center u d n * u + phase u d n = n*d by
      rw [Nat.mul_comm (center u d n)]; exact Nat.div_add_mod _ _)
  unfold frac
  field_simp
  linarith

theorem period (K u d n : ℕ) (ω : ℝ) : poly K u d (n+u) ω = poly K u d n ω := by
  unfold poly phase
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

private theorem cis_turn (k : ℤ) : cis (2*π*k) = 1 := by
  unfold cis
  push_cast
  rw [show 2 * (π:ℂ) * k * Complex.I = (k:ℂ) * (2 * π * Complex.I) by ring]
  exact Complex.exp_int_mul_two_pi_mul_I k

/-- Explicit alias law, with the plus sign dictated by reading q+m. -/
theorem tone_factor {u : ℕ} (hu : 0 < u) (K d n : ℕ) (ω : ℝ) (k : ℤ) :
    tone K u d n ω = cis (n * fold u d ω k) * poly K u d n ω := by
  have hz : cis (ω*((center u d n : ℝ) + frac u (phase u d n))) = cis (n * fold u d ω k) := by
    rw [schedule hu, show ω*((n:ℝ)*d/u) = n * fold u d ω k + 2*π*((n:ℤ)*k : ℤ) by
      unfold fold; push_cast; ring, cis_add, cis_turn, mul_one]
  rw [← hz]
  unfold tone poly H
  rw [mul_sum]
  refine sum_congr rfl (fun j _ => ?_)
  unfold term
  rw [show ω * ((center u d n : ℝ) + j - K) = ω*((center u d n : ℝ) + frac u (phase u d n))
    + ω*offset K (frac u (phase u d n)) j by unfold offset; ring, cis_add]
  ring

/-- A computable finite maximum in the mathematical sense, not a floating maximum. -/
def peak (K u d : ℕ) (hu : 0 < u) (b : ℂ) (v r : ℝ) : ℝ :=
  (range u).sup' ⟨0, mem_range.mpr hu⟩ (fun p => E K (frac u p) (kernel K u d p) b v r)

theorem poly_bound {K u : ℕ} {v r ω : ℝ} (hu : 0 < u) (d n : ℕ) (b : ℂ)
    (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    ‖poly K u d n ω - b‖ ≤ peak K u d hu b v r := by
  have hp : phase u d n < u := Nat.mod_lt _ hu
  exact (cell_bound (kernel K u d (phase u d n)) b (frac_mem hp) hr hw).trans
    (le_sup' (fun p => E K (frac u p) (kernel K u d p) b v r) (mem_range.mpr hp))

/-- Uniform in time, ratio and integer choice of alias representative. Set b=1
    in the passband and b=0 in the stopband; no assertion at the cutoff. -/
theorem tone_bound {K u d : ℕ} {v r ω : ℝ} (hu : 0 < u) (_hd : 0 < d)
    (n : ℕ) (b : ℂ) (k : ℤ) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    ‖tone K u d n ω - cis (n * fold u d ω k) * b‖ ≤ peak K u d hu b v r := by
  rw [tone_factor hu K d n ω k, ← mul_sub, norm_mul, norm_cis, one_mul]
  exact poly_bound hu d n b hr hw

/-- kth sideband after demodulation by the folded carrier, normalized by u. -/
def sideband (K u d : ℕ) (b : ℂ) (ω : ℝ) (k : ℤ) : ℂ :=
  (∑ n ∈ range u, (poly K u d n ω - b) * cis (-(2*π*k*n/u))) / (u:ℂ)

/-- A stopband tone can fold to DC. Each image including DC still obeys the
    same amplitude bound, with no factor u and no assumption of cancellation. -/
theorem sideband_bound {K u : ℕ} {v r ω : ℝ} (hu : 0 < u) (d : ℕ)
    (b : ℂ) (k : ℤ) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    ‖sideband K u d b ω k‖ ≤ peak K u d hu b v r := by
  unfold sideband
  rw [norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (u:ℝ))]
  apply (norm_sum_le _ _).trans
  calc
    _ ≤ ∑ _n ∈ range u, peak K u d hu b v r := by
      apply sum_le_sum
      intro n _
      rw [norm_mul, norm_cis, mul_one]
      exact poly_bound hu d n b hr hw
    _ = _ := by simp [mul_comm]

/-- Take a finite maximum over cells for a whole band B (e.g. Pass or Stop).
    Coverage is purely geometric and independent of H and of all signal values. -/
theorem band_bound {K u d : ℕ} {v : ℕ → ℝ} {r : ℝ} (hu : 0 < u) (hd : 0 < d)
    (B : ℝ → Prop) (b : ℂ) (cells : Finset ℕ) (ne : cells.Nonempty)
    (cover : ∀ ω, B ω → ∃ i ∈ cells, |ω-v i| ≤ r) (hr : r * (K + 1 : ℝ) ≤ 1)
    (n : ℕ) (k : ℤ) {ω : ℝ} (hw : B ω) :
    ‖tone K u d n ω - cis (n * fold u d ω k) * b‖ ≤
      cells.sup' ne (fun i => peak K u d hu b (v i) r) := by
  obtain ⟨i, hi, hiw⟩ := cover ω hw
  exact (tone_bound hu hd n b k hr hiw).trans (le_sup' (fun i => peak K u d hu b (v i) r) hi)

/-- Frequencies above output Nyquist fold. For u<d the exact cutoff is πu/d,
    so every stop tone (regardless of alias representative) is attenuated by peak. -/
theorem alias_stop {K u d : ℕ} {v r ω : ℝ} (hu : 0 < u) (hd : u < d)
    (n : ℕ) (hs : Stop (beta u d) ω) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r) :
    π < |ω * d / u| ∧ ‖tone K u d n ω‖ ≤ peak K u d hu 0 v r := by
  have dd : 0 < d := lt_trans hu hd
  have du : (u:ℝ)/d < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hd)
  have ht := hs.1
  rw [beta, min_eq_right du.le] at ht
  constructor
  · rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < (d:ℝ)),
      abs_of_pos (by positivity : 0 < (u:ℝ)), lt_div_iff₀ (by positivity)]
    rwa [← mul_div_assoc, div_lt_iff₀ (by positivity : 0 < (d:ℝ))] at ht
  · simpa only [mul_zero, sub_zero] using tone_bound hu dd n 0 0 hr hw

end Fir
