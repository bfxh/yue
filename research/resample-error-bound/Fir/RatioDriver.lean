module

public import Fir.RatioRows
public import Fir.RatioEstimate

@[expose] public section

noncomputable section

namespace Fir

/-- High-level deterministic `certify_with_mode` driver on concrete coefficient
    rows: compute `estimate_band` grid maxima for passband and stopband, turn
    them into clamped `initial_ripple`/`initial_slope`/`initial_q`, and run the
    three `maximize_feasible` searches with the concrete phase predicates. -/
def certifyWithModeRowsEstimate
    (u K n r d stopR stopD : ℕ)
    (rows : List (List ℤ)) (passEnd stopStart : ℝ) (grid : ℕ) :
    Option CoreResult :=
  let passEst := estimateBand u K grid rows 0 passEnd 1
  let rippleInit := initialRippleEstimate passEst.1
  let slopeMin := minimumSlope n
  let slopeInit := initialSlopeEstimate slopeMin passEst.2
  let stopEst := estimateBand u K grid rows stopStart (1 / 2) 0
  let stopInit := initialSlopeEstimate 1 stopEst.1
  certifyWithModeCore
    (passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    (passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    1 rippleInit slopeMin slopeInit n
    (some (stopQRowsOK u rows
      ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
    stopInit

/-- Complete driver theorem: if the row-level `certify_with_mode` driver
    succeeds on quantized rational pass/stop bands, then its chosen ripple,
    slope, and error numerator yield a whole-bank `WithinPass` certificate on
    the rational request band, and its chosen stop denominator yields the
    stopband amplitude bound `1/q`. -/
theorem certifyWithModeRowsEstimate_certificate
    {u K num den n r d stopN stopR stopD q : ℕ}
    {rows : List (List ℤ)} {δ : ℝ} {ω : ℝ}
    {passEnd stopStart : ℝ} {grid : ℕ} {res : CoreResult}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hδ : 0 ≤ δ)
    (hrows : rows.length = u)
    (hres : certifyWithModeRowsEstimate u K n r d stopR stopD
      rows passEnd stopStart grid = some res)
    (ht : 1 ≤ (res.ripple : ℝ) * (2 * δ - δ ^ 2))
    (hqStop : quantizeStopFloor num den = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hstopRes : res.stopQ = some q)
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ res.slope
        ((res.errNum : ℝ) / (errorScaleNat : ℝ))) ∧
    (∀ p < u, ∀ a : ℝ,
      ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ)) := by
  have hSLo : minimumSlope n ≤ maxGainDenNat := by
    have hnlt := ((quantizePassCeil_eq_some_iff hv).mp hq).2.2
    exact minimumSlope_le_maxGainDenNat hnlt
  exact certifyWithModeRows_certificate
    (rippleLo := 1) (rippleInit := initialRippleEstimate
      ((estimateBand u K grid rows 0 passEnd 1).1))
    (slopeLo := minimumSlope n) (slopeInit := initialSlopeEstimate (minimumSlope n)
      ((estimateBand u K grid rows 0 passEnd 1).2))
    (passN := n) (stopInit := initialSlopeEstimate 1
      ((estimateBand u K grid rows stopStart (1 / 2) 0).1))
    hu hv hq hpick rfl hδ hrows
    (by norm_num [maxGainDenNat]) hSLo hres ht hqStop hpickStop hstopRes hreq hpi

end Fir
