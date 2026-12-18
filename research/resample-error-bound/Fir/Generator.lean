module

public import Fir.Quantize

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A finite-valued operation-rounding model. fl is deliberately a parameter,
    not a postulated implementation of IEEE arithmetic. Integers in range, sign
    changes and floor are exact. The order of products mirrors the Rust loop. -/
def sinLoop (fl : ℝ → ℝ) (z z2 : ℝ) : ℕ → ℝ × ℝ
  | 0 => (z, z)
  | k+1 =>
    let prev := sinLoop fl z z2 k
    let t := fl (fl (-prev.1 * z2) / ((2*(k+1)*(2*(k+1)+1) : ℕ) : ℝ))
    (t, fl (prev.2 + t))

def sinPiF (fl : ℝ → ℝ) (x : ℝ) : ℝ :=
  let n := (⌊x⌋ : ℝ)
  let half := fl (n * (1/2))
  let sign : ℝ := if fl (half - ⌊half⌋) = 0 then 1 else -1
  let y := fl (x-n)
  let z := fl (fl π * (if y > 1/2 then fl (1-y) else y))
  sign * (sinLoop fl z (fl (z*z)) 11).2

def sincF (fl : ℝ → ℝ) (z : ℝ) : ℝ :=
  if |z| < fl (1/10^15) then 1 else fl (sinPiF fl z / fl (fl π * z))

def windowF (fl : ℝ → ℝ) (t : ℝ) : ℝ :=
  if -1 ≤ t ∧ t < 1 then
    fl (fl (fl (21/50) + fl (1/2 * sinPiF fl (fl (t+1/2)))) +
      fl (fl (2/25) * sinPiF fl (fl (fl (2*t) + 1/2))))
  else 0

def protoF (fl : ℝ → ℝ) (u d : ℕ) (x : ℝ) : ℝ :=
  let cut := if u ≥ d then 1/2 else fl (fl (1/2 * u) / d)
  let β := fl (2*cut)
  fl (β * sincF fl (fl (β*x)))

def productF (fl : ℝ → ℝ) (K u d p j : ℕ) : ℝ :=
  let x := fl (((j:ℝ) - K) - fl ((p:ℝ)/u))
  fl (protoF fl u d x * windowF fl (fl (x / (K + 1 : ℝ))))

/-- Exact arithmetic reference: imaginary part through degree 24 (even terms
    are real). This is a reference polynomial, not a rounded evaluation. -/
def sin23 (z : ℝ) : ℝ :=
  (∑ m ∈ range 25, ((z:ℂ) * Complex.I) ^ m / m.factorial).im

/-- Absolute truncation remainder ≤ 2 |z|^25 / 25! for |z| ≤ 2. This does not
    charge floating range reduction or the evaluation of sinLoop to truncation. -/
theorem sin23_error {z : ℝ} (hz : |z| ≤ 2) :
    |Real.sin z - sin23 z| ≤ |z|^25 / (Nat.factorial 25 : ℝ) * 2 := by
  have hn : ‖(z:ℂ) * Complex.I‖ = |z| := by simp
  have hx : ‖(z:ℂ) * Complex.I‖ / (Nat.succ 25 : ℝ) ≤ 1/2 := by
    rw [hn]; norm_num; linarith
  have h := (Complex.abs_im_le_norm _).trans (Complex.exp_bound' (n := 25) hx)
  rw [Complex.sub_im, Complex.exp_ofReal_mul_I_im, hn] at h
  exact h

/-- Add the evaluation error of the rounded loop separately from truncation. -/
theorem sinLoop_error (fl : ℝ → ℝ) {z e : ℝ} (hz : |z| ≤ 2)
    (he : |(sinLoop fl z (fl (z*z)) 11).2 - sin23 z| ≤ e) :
    |(sinLoop fl z (fl (z*z)) 11).2 - Real.sin z| ≤
      e + |z|^25 / (Nat.factorial 25 : ℝ) * 2 := by
  apply (abs_sub_le _ (sin23 z) _).trans
  rw [abs_sub_comm (sin23 z)]
  exact add_le_add he (sin23_error hz)

end Fir
