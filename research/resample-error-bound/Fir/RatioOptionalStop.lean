module

public import Fir.RatioDriver

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

namespace Fir

/-- Optional-stopband version of the top-level row driver: when
    `stopBand = none`, no stop quantization, estimate, phase preparation or
    `maximize_feasible` search is performed and the core returns `stopQ = none`;
    when `stopBand = some (stopR, stopD)`, it is exactly the existing
    `certifyWithModeRowsEstimate` path. -/
def certifyWithModeRowsEstimateOptional
    (u K n r d : Nat) (stopBand : Option (Nat × Nat))
    (rows : List (List ℤ)) (passEnd stopStart : ℝ) (grid : Nat) :
    Option CoreResult :=
  let passEst := estimateBand u K grid rows 0 passEnd 1
  let rippleInit := initialRippleEstimate passEst.1
  let slopeMin := minimumSlope n
  let slopeInit := initialSlopeEstimate slopeMin passEst.2
  match stopBand with
  | none =>
      certifyWithModeCore
        (passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        1 rippleInit slopeMin slopeInit n none 0
  | some (stopR, stopD) =>
      let stopEst := estimateBand u K grid rows stopStart (1 / 2) 0
      let stopInit := initialSlopeEstimate 1 stopEst.1
      certifyWithModeCore
        (passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        1 rippleInit slopeMin slopeInit n
        (some (stopQRowsOK u rows
          ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
        stopInit

/-- The `some` stopband branch is definitionally the original driver. -/
theorem certifyWithModeRowsEstimateOptional_some_eq
    (u K n r d stopR stopD : Nat) (rows : List (List ℤ))
    (passEnd stopStart : ℝ) (grid : Nat) :
    certifyWithModeRowsEstimateOptional u K n r d (some (stopR, stopD))
        rows passEnd stopStart grid =
      certifyWithModeRowsEstimate u K n r d stopR stopD
        rows passEnd stopStart grid := rfl

/-- `certifyWithModeCore` with no stop predicate returns `stopQ = none`. -/
theorem certifyWithModeCore_stopQ_none_of_none_ok
    {okRipple okSlope : Nat → Bool}
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : Nat}
    {res : CoreResult}
    (hres : certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN none stopInit = some res) :
    res.stopQ = none := by
  unfold certifyWithModeCore at hres
  cases hR : maximizeFeasible okRipple rippleLo rippleInit with
  | none => simp [hR] at hres
  | some ripple =>
      simp only [hR] at hres
      cases hS : maximizeFeasible okSlope slopeLo slopeInit with
      | none => simp [hS] at hres
      | some slope =>
          simp only [hS] at hres
          cases hE : errorBoundNum passN slope with
          | none => simp [hE] at hres
          | some e =>
              simp only [hE, Option.some.injEq] at hres
              subst res
              rfl

/-- `certifyWithModeCore` with a stop predicate can only return `stopQ = some`. -/
theorem certifyWithModeCore_stopQ_some_of_some_ok
    {okRipple okSlope okq : Nat → Bool}
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : Nat}
    {res : CoreResult}
    (hres : certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN (some okq) stopInit = some res) :
    ∃ q, res.stopQ = some q := by
  unfold certifyWithModeCore at hres
  cases hR : maximizeFeasible okRipple rippleLo rippleInit with
  | none => simp [hR] at hres
  | some ripple =>
      simp only [hR] at hres
      cases hS : maximizeFeasible okSlope slopeLo slopeInit with
      | none => simp [hS] at hres
      | some slope =>
          simp only [hS] at hres
          cases hE : errorBoundNum passN slope with
          | none => simp [hE] at hres
          | some e =>
              simp only [hE] at hres
              cases hQ : maximizeFeasible okq 1 stopInit with
              | none => simp [hQ] at hres
              | some q =>
                  simp only [hQ, Option.some.injEq] at hres
                  subst res
                  exact ⟨q, rfl⟩

/-- On the no-stopband branch the optional row driver returns `stopQ = none`. -/
theorem certifyWithModeRowsEstimateOptional_none_stopQ
    {u K n r d : Nat} {rows : List (List ℤ)}
    {passEnd stopStart : ℝ} {grid : Nat} {res : CoreResult}
    (hres : certifyWithModeRowsEstimateOptional u K n r d none
      rows passEnd stopStart grid = some res) :
    res.stopQ = none := by
  unfold certifyWithModeRowsEstimateOptional at hres
  exact certifyWithModeCore_stopQ_none_of_none_ok hres

/-- Complete optional-stopband driver theorem: a successful result yields the
    whole-bank `WithinPass` certificate on the rational request band; on
    `stopBand = none` it also proves `stopQ = none` (no stopband certificate),
    while on `stopBand = some (stopR, stopD)` every returned stop denominator
    `q` gives the whole-bank stopband amplitude bound `1/q`. -/
theorem certifyWithModeRowsEstimateOptional_certificate
    {u K num den n r d stopN : Nat}
    {stopBand : Option (Nat × Nat)}
    {rows : List (List ℤ)} {δ : ℝ} {ω : ℝ}
    {passEnd stopStart : ℝ} {grid : Nat} {res : CoreResult}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hδ : 0 ≤ δ) (hrows : rows.length = u)
    (hres : certifyWithModeRowsEstimateOptional u K n r d stopBand
      rows passEnd stopStart grid = some res)
    (ht : 1 ≤ (res.ripple : ℝ) * (2 * δ - δ ^ 2))
    (hstopConds : ∀ stopR stopD, stopBand = some (stopR, stopD) →
      quantizeStopFloor num den = some stopN ∧
        stopPickRatio stopN = some (stopR, stopD))
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ res.slope
        ((res.errNum : ℝ) / (errorScaleNat : ℝ))) ∧
    (match stopBand with
     | none => res.stopQ = none
     | some _ => ∀ q, res.stopQ = some q →
         ∀ p < u, ∀ a : ℝ,
           ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ)) := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by have := hcover.1; omega
  have hSLo : minimumSlope n ≤ maxGainDenNat :=
    minimumSlope_le_maxGainDenNat hnlt
  cases stopBand with
  | none =>
      refine ⟨?_, ?_⟩
      · unfold certifyWithModeRowsEstimateOptional at hres
        have hspec := certifyWithModeCore_spec
          (okRipple := passRippleRowsOK u K rows
            ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
          (okSlope := passSlopeRowsOK u K rows
            ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
          (hRdown := passRippleRowsOK_down hdPass)
          (hSdown := passSlopeRowsOK_down hdPass)
          (rippleLo := 1)
          (rippleInit := initialRippleEstimate
            ((estimateBand u K grid rows 0 passEnd 1).1))
          (slopeLo := minimumSlope n)
          (slopeInit := initialSlopeEstimate (minimumSlope n)
            ((estimateBand u K grid rows 0 passEnd 1).2))
          (passN := n) (stopInit := 0)
          (hRLo := by norm_num [maxGainDenNat]) (hSLo := hSLo)
          (okStop := none) (hQdown := by intro okq hk; simp at hk)
          (hres := hres)
        obtain ⟨hRok, hR1, _hRM, _hRmax, hSok, hS1, _hSM, _hSmax,
          hE, _hstopPart⟩ := hspec
        have hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1 := by
          intro p hp
          obtain ⟨_pp, _hp, hlenp, _hsum, _hrip⟩ :=
            passRippleRowsOK_phase hp hRok
          exact hlenp
        have hsum : ∀ p < u, (rowAt rows p).sum = (1073741824 : ℤ) := by
          intro p hp
          obtain ⟨_pp, _hp, _hlen, hsum_p, _hrip⟩ :=
            passRippleRowsOK_phase hp hRok
          exact hsum_p
        have hprep : ∀ p < u, ∃ pp : PreparedPassPhase,
            preparePassPhase u K p (rowAt rows p)
                ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) = some pp ∧
            pp.ripple.ok
                ((1073741824 : ℤ) * (1073741824 : ℤ))
                ((1073741824 : ℤ) * (1073741824 : ℤ)) (res.ripple : ℤ) = true ∧
            pp.slope.ok 0
                (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
                ((res.slope : ℤ) * (res.slope : ℤ)) = true := by
          intro p hp
          obtain ⟨pp1, hprep1, _hlen', _hsum', hrip⟩ :=
            passRippleRowsOK_phase hp hRok
          obtain ⟨pp2, hprep2, hslp⟩ := passSlopeRowsOK_phase hp hSok
          have hpp : pp2 = pp1 := by
            have : some pp2 = some pp1 := hprep2.symm.trans hprep1
            exact Option.some.inj this
          refine ⟨pp1, hprep1, hrip, ?_⟩
          rwa [hpp] at hslp
        intro p hp ω hω
        exact certificate_pass_rows_at_rated_band_prepared
          (u := u) (K := K) (num := num) (den := den) (n := n)
          (r := r) (d := d) (ripple := res.ripple) (slope := res.slope)
          (e := res.errNum) (rows := rows) (δ := δ)
          hu hv hq hpick (by exact_mod_cast hR1) hδ ht hrows
          hlen hsum hprep hE p hp ω hω
      · exact certifyWithModeRowsEstimateOptional_none_stopQ hres
  | some pair =>
      rcases pair with ⟨stopR, stopD⟩
      have hstop := hstopConds stopR stopD rfl
      obtain ⟨hqStop, hpickStop⟩ := hstop
      have hresOld : certifyWithModeRowsEstimate u K n r d stopR stopD
          rows passEnd stopStart grid = some res := by
        rw [← certifyWithModeRowsEstimateOptional_some_eq]
        exact hres
      have hresCore := hres
      unfold certifyWithModeRowsEstimateOptional at hresCore
      have hQexists := certifyWithModeCore_stopQ_some_of_some_ok hresCore
      obtain ⟨q, hqRes⟩ := hQexists
      have hold := certifyWithModeRowsEstimate_certificate
        (u := u) (K := K) (num := num) (den := den) (n := n)
        (r := r) (d := d) (stopN := stopN) (stopR := stopR)
        (stopD := stopD) (q := q) (rows := rows) (δ := δ) (ω := ω)
        (passEnd := passEnd) (stopStart := stopStart) (grid := grid)
        (res := res) hu hv hq hpick hδ hrows hresOld ht hqStop hpickStop
        hqRes hreq hpi
      refine ⟨hold.1, ?_⟩
      intro q' hq'
      have hqeq : q' = q := by
        have : some q' = some q := hq'.symm.trans hqRes
        exact Option.some.inj this
      subst q'
      exact hold.2

end Fir
