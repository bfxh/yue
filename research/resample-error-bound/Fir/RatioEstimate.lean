module

public import Fir.RatioMaximize

@[expose] public section

noncomputable section

open Real Finset

namespace Fir

/-- Maximum of a finite list of real numbers together with the initial `0`. -/
def max0List : List ℝ → ℝ
  | [] => 0
  | a :: as => max a (max0List as)

theorem zero_le_max0List (xs : List ℝ) : 0 ≤ max0List xs := by
  induction xs with
  | nil => simp [max0List]
  | cons a as ih => exact le_trans ih (le_max_right _ _)

/-- Ideal-real model of the `estimate_band` grid scan.  Rust evaluates the same
    sample grid and response/derivative magnitudes in `f64`; this model keeps
    the grid definition and the maximum-aggregation structure in exact real
    arithmetic, while `f64` rounding is not modeled here. -/
def estimateBand (u half grid : ℕ) (rows : List (List ℤ))
    (start finish target : ℝ) : ℝ × ℝ :=
  let freqs : List ℝ := (List.range grid).map fun i =>
    2 * Real.pi * (start + (finish - start) * (i : ℝ) /
      ((grid - 1 : ℕ) : ℝ))
  let gains : List ℝ := List.flatten <| freqs.map fun ω =>
    (List.range u).map fun p =>
      |‖H half (frac u p) (coeff (rowAt rows p)) ω‖ - target|
  let derivs : List ℝ := List.flatten <| freqs.map fun ω =>
    (List.range u).map fun p =>
      ‖D half (frac u p) (coeff (rowAt rows p)) ω‖
  (max0List gains, max0List derivs)

theorem estimateBand_gain_nonneg (u half grid : ℕ) (rows : List (List ℤ))
    (start finish target : ℝ) :
    0 ≤ (estimateBand u half grid rows start finish target).1 := by
  unfold estimateBand
  exact zero_le_max0List _

theorem estimateBand_deriv_nonneg (u half grid : ℕ) (rows : List (List ℤ))
    (start finish target : ℝ) :
    0 ≤ (estimateBand u half grid rows start finish target).2 := by
  unfold estimateBand
  exact zero_le_max0List _

/-- Rust `initial_ripple` formula after `estimate_band`: compute
    `max_r2 = r*(2+r)` and clamp `floor(1/(2*max_r2))` into `[2, MAX]`.
    Non-positive `max_r2` falls back to `MAX`. -/
def initialRippleEstimate (maxRipple : ℝ) : ℕ :=
  let maxR2 := maxRipple * (2 + maxRipple)
  if maxR2 ≤ 0 then maxGainDenNat
  else
    max 2 (min maxGainDenNat
      (Int.toNat ⌊(1 : ℝ) / (2 * maxR2)⌋))

/-- Rust `initial_slope` formula after `estimate_band`: clamp
    `floor(1/(2*max_deriv))` into `[slopeMin, MAX]`; non-positive derivative
    falls back to `MAX`. -/
def initialSlopeEstimate (slopeMin : ℕ) (maxDeriv : ℝ) : ℕ :=
  if maxDeriv ≤ 0 then maxGainDenNat
  else
    max slopeMin (min maxGainDenNat
      (Int.toNat ⌊(1 : ℝ) / (2 * maxDeriv)⌋))

/-- The clamped ripple start always lies in `[2, MAX_GAIN_DEN]`. -/
theorem initialRippleEstimate_bounds (maxRipple : ℝ) :
    2 ≤ initialRippleEstimate maxRipple ∧
      initialRippleEstimate maxRipple ≤ maxGainDenNat := by
  unfold initialRippleEstimate
  dsimp only
  by_cases h : maxRipple * (2 + maxRipple) ≤ 0
  · rw [if_pos h]
    exact ⟨by norm_num [maxGainDenNat], le_refl _⟩
  · rw [if_neg h]
    constructor
    · exact le_max_left _ _
    · exact max_le (by norm_num [maxGainDenNat]) (min_le_left _ _)

/-- The clamped slope start lies in `[slopeMin, MAX_GAIN_DEN]` whenever
    `slopeMin ≤ MAX_GAIN_DEN`. -/
theorem initialSlopeEstimate_bounds {slopeMin : ℕ}
    (hmin : slopeMin ≤ maxGainDenNat) (maxDeriv : ℝ) :
    slopeMin ≤ initialSlopeEstimate slopeMin maxDeriv ∧
      initialSlopeEstimate slopeMin maxDeriv ≤ maxGainDenNat := by
  unfold initialSlopeEstimate
  by_cases h : maxDeriv ≤ 0
  · rw [if_pos h]
    exact ⟨hmin, le_refl _⟩
  · rw [if_neg h]
    constructor
    · exact le_max_left _ _
    · exact max_le hmin (min_le_left _ _)

/-- The passband initial ripple obtained from the `estimateBand` model stays in
    the clamp interval used by `maximizeFeasible`. -/
theorem estimatedPassInitialBounds (u half grid : ℕ) (rows : List (List ℤ))
    (start finish : ℝ) :
    2 ≤ initialRippleEstimate
        (estimateBand u half grid rows start finish 1).1 ∧
      initialRippleEstimate
        (estimateBand u half grid rows start finish 1).1 ≤ maxGainDenNat :=
  initialRippleEstimate_bounds _

/-- The stopband initial denominator obtained from the `estimateBand` model
    stays in `[1, MAX_GAIN_DEN]`. -/
theorem estimatedStopInitialBounds (u half grid : ℕ) (rows : List (List ℤ))
    (start finish : ℝ) :
    1 ≤ initialSlopeEstimate 1
        (estimateBand u half grid rows start finish 0).2 ∧
      initialSlopeEstimate 1
        (estimateBand u half grid rows start finish 0).2 ≤ maxGainDenNat :=
  initialSlopeEstimate_bounds (by norm_num [maxGainDenNat]) _

end Fir
