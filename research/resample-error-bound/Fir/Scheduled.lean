module

public import Fir.Bands
public import Fir.Halfband

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- The phasor measured relative to the desired sample time; the actual table
    contains signed integers indexed by the Rust remainder (n*d) mod u. -/
def gainAt (rows : List (List ℤ)) (K u d n : ℕ) (ω : ℝ) : ℂ :=
  H K (frac u (phase u d n)) (coeff (rowAt rows (phase u d n))) ω

def toneAt (rows : List (List ℤ)) (K u d n : ℕ) (ω : ℝ) : ℂ :=
  ∑ j ∈ taps K, (coeff (rowAt rows (phase u d n)) j:ℂ) *
    cis (ω*((center u d n:ℝ)+j-K))

/-- kth normalized spectral image of the error, after demodulation. -/
def imageAt (rows : List (List ℤ)) (K u d : ℕ) (ω : ℝ) (b : ℂ) (k : ℤ) : ℂ :=
  (∑ n ∈ range u, (gainAt rows K u d n ω - b) * cis (-(2*π*k*n/u))) / (u:ℂ)

/-- Simultaneous guarantees: every phase, every output time and choice of alias
    representative, and every image of the periodic error. b is 1 or 0. -/
structure RateBound (rows : List (List ℤ)) (K u d : ℕ) (ω : ℝ) (b : ℂ) (ε : ℝ) : Prop where
  phaseError : ∀ p < u, ‖H K (frac u p) (coeff (rowAt rows p)) ω - b‖ ≤ ε
  timeError : ∀ (n : ℕ) (k : ℤ), ‖toneAt rows K u d n ω - cis (n * fold u d ω k) * b‖ ≤ ε
  imageError : ∀ k, ‖imageAt rows K u d ω b k‖ ≤ ε

theorem gain_period (rows : List (List ℤ)) (K u d n : ℕ) (ω : ℝ) :
    gainAt rows K u d (n+u) ω = gainAt rows K u d n ω := by
  unfold gainAt phase
  rw [Nat.add_mul, Nat.add_mul_mod_self_left]

private theorem carrier {u : ℕ} (hu : 0 < u) (d n : ℕ) (ω : ℝ) (k : ℤ) :
    cis (ω*((center u d n:ℝ)+frac u (phase u d n))) = cis (n*fold u d ω k) := by
  have ht (z : ℤ) : cis (2*π*z) = 1 := by
    unfold cis; push_cast
    rw [show 2 * (π:ℂ) * z * Complex.I = (z:ℂ) * (2 * π * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I z
  rw [schedule hu, show ω*((n:ℝ)*d/u) = n * fold u d ω k + 2*π*((n:ℤ)*k : ℤ) by
    unfold fold; push_cast; ring, cis_add, ht, mul_one]

private theorem wave_at {u : ℕ} (hu : 0 < u) (K d n j : ℕ) (ω : ℝ) (k : ℤ) :
    cis (ω*((center u d n:ℝ)+j-K)) = cis (n*fold u d ω k) *
      cis (ω*offset K (frac u (phase u d n)) j) := by
  rw [← carrier hu, ← cis_add]
  congr 1; unfold offset; ring

theorem certify_rate {rows : List (List ℤ)} {K u d : ℕ} {ω ε : ℝ} {b : ℂ} (hu : 0 < u)
    (hp : ∀ p < u, ‖H K (frac u p) (coeff (rowAt rows p)) ω - b‖ ≤ ε) :
    RateBound rows K u d ω b ε := by
  refine ⟨hp, ?_, ?_⟩
  · intro n k
    have he : toneAt rows K u d n ω = cis (n*fold u d ω k) * gainAt rows K u d n ω := by
      unfold toneAt gainAt H term
      rw [mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [wave_at hu K d n j ω k]; ring
    rw [he, ← mul_sub, norm_mul, norm_cis, one_mul]
    exact hp _ (Nat.mod_lt _ hu)
  · intro k
    rw [imageAt, norm_div, Complex.norm_natCast, div_le_iff₀ (by positivity : 0 < (u:ℝ))]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _n ∈ range u, ε := by
        refine sum_le_sum fun n _ => ?_
        rw [norm_mul, norm_cis, mul_one]
        exact hp _ (Nat.mod_lt _ hu)
      _ = _ := by simp [mul_comm]

/-- Lift any frozen-table bound to the signed integer shift and clip, at the
    scheduled q+m taps. At the stream ends η must include the padding mismatch. -/
theorem rate_output {rows : List (List ℤ)} {K u d : ℕ} {ω ε η : ℝ} {b A : ℂ}
    {s : ℕ → ℤ} (hu : 0 < u) (hr : RateBound rows K u d ω b ε) (n : ℕ) (k : ℤ)
    (hi : ∀ j ∈ taps K, |decode (s j) - (A * cis (ω*((center u d n:ℝ)+j-K))).re| ≤ η) :
    let q := fun j => (rowAt rows (phase u d n))[j]?.getD 0
    |decode (output K s q) - clip (A * cis (n*fold u d ω k) * b).re| ≤
      ‖A‖*ε + η * (∑ j ∈ taps K, |decode (q j)|) + unitErr := by
  let q : ℕ → ℤ := fun j => (rowAt rows (phase u d n))[j]?.getD 0
  -- fixed_tone measures relative to the integer centre, not the fractional one.
  have hp := hr.phaseError (phase u d n) (Nat.mod_lt _ hu)
  let a := frac u (phase u d n)
  have hf : H K 0 (decode ∘ q) ω = cis (ω*a) * H K a (decode ∘ q) ω := by
    unfold H term; rw [mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [show ω * offset K 0 j = ω * a + ω * offset K a j by unfold offset; ring, cis_add]; ring
  have hq : ‖H K 0 (decode ∘ q) ω - cis (ω*a) * b‖ ≤ ε := by
    rw [hf, ← mul_sub, norm_mul, norm_cis, one_mul]; exact hp
  let C := cis (ω*(center u d n:ℝ))
  have hsample : ∀ j ∈ taps K, |decode (s j) - (A*C*cis (ω*offset K 0 j)).re| ≤ η := by
    intro j hj
    unfold C
    rw [mul_assoc, ← cis_add, show ω*(center u d n:ℝ)+ω*offset K 0 j =
      ω*((center u d n:ℝ)+j-K) by unfold offset; ring]
    exact hi j hj
  have hres := fixed_tone hsample hq
  have hid : A*C*(cis (ω*a)*b) = A*cis (n*fold u d ω k)*b := by
    rw [← carrier hu, mul_add, cis_add]; unfold C a; ring
  rw [hid, norm_mul, show ‖C‖ = 1 from norm_cis _, mul_one] at hres
  exact hres

end Fir
