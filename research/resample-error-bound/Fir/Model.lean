module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.Calculus.MeanValue
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.FunProp

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- K on either side of the integer centre; the centre is j = K. -/
abbrev taps (K : ℕ) := range (2 * K + 1)
def offset (K : ℕ) (a : ℝ) (j : ℕ) : ℝ := (j : ℝ) - K - a

/-- β = 2fc; Real.sinc uses radians and has the removable value 1. -/
def proto (β x : ℝ) : ℝ := β * Real.sinc (π * β * x)
def rect (K : ℕ) (a β : ℝ) (j : ℕ) : ℝ := proto β (offset K a j)
def inside (t : ℝ) : ℝ := 21/50 + Real.cos (π*t)/2 + 2/25 * Real.cos (2*π*t)
def window (t : ℝ) : ℝ := if |t| < 1 then inside t else 0
def black (K : ℕ) (a β : ℝ) (j : ℕ) : ℝ :=
  rect K a β j * window (offset K a j / (K + 1 : ℝ))

/-- The forward sample convention is q+m. Remove exp(iωa) before measuring error. -/
def cis (t : ℝ) : ℂ := Complex.exp (↑t * Complex.I)
def term (K : ℕ) (a : ℝ) (h : ℕ → ℝ) (ω : ℝ) (j : ℕ) : ℂ :=
  ↑(h j) * cis (ω * offset K a j)
def H (K : ℕ) (a : ℝ) (h : ℕ → ℝ) (ω : ℝ) : ℂ := ∑ j ∈ taps K, term K a h ω j
def D (K : ℕ) (a : ℝ) (h : ℕ → ℝ) (ω : ℝ) : ℂ :=
  ∑ j ∈ taps K, term K a h ω j * (↑(offset K a j) * Complex.I)
def moment (K : ℕ) (a : ℝ) (h : ℕ → ℝ) : ℝ :=
  ∑ j ∈ taps K, |h j| * offset K a j ^ 2

/-- Envelope for a closed frequency cell [v-r,v+r], b = 0 or 1. -/
def E (K : ℕ) (a : ℝ) (h : ℕ → ℝ) (b : ℂ) (v r : ℝ) : ℝ :=
  ‖H K a h v - b‖ + r * ‖D K a h v‖ + r^2 * moment K a h
def Pass (β ω : ℝ) : Prop := |ω| < π * β
def Stop (β ω : ℝ) : Prop := π * β < |ω| ∧ |ω| ≤ π
def target (β ω : ℝ) : ℂ := if |ω| < π * β then 1 else 0

end Fir
