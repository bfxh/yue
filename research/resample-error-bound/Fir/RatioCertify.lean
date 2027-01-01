module

public import Fir.RatioPreparedPower

@[expose] public section

noncomputable section

namespace Fir

/-- High-level result of the `certify_with_mode` parameter choices:
    the maximized passband ripple/slope denominators, the resulting error
    numerator, and the optional maximized stopband denominator. -/
structure CoreResult where
  ripple : Nat
  slope : Nat
  errNum : Nat
  stopQ : Option Nat
  deriving Repr, DecidableEq

/-- High-level model of `certify_with_mode` after band quantization and phase
    preparation.  `okRipple`, `okSlope`, and the optional `okStop` abstract
    the per-phase integer predicates; the model runs the same three
    `maximize_feasible` searches and the `error_bound_num` gate as Rust. -/
def certifyWithModeCore
    (okRipple okSlope : Nat → Bool)
    (rippleLo rippleInit slopeLo slopeInit : Nat)
    (passN : Nat)
    (okStop : Option (Nat → Bool))
    (stopInit : Nat) : Option CoreResult :=
  match maximizeFeasible okRipple rippleLo rippleInit with
  | none => none
  | some ripple =>
    match maximizeFeasible okSlope slopeLo slopeInit with
    | none => none
    | some slope =>
      match errorBoundNum passN slope with
      | none => none
      | some e =>
        match okStop with
        | none => some ⟨ripple, slope, e, none⟩
        | some okq =>
          match maximizeFeasible okq 1 stopInit with
          | none => none
          | some q => some ⟨ripple, slope, e, some q⟩

/-- Correctness of the high-level `certify_with_mode` model: every returned
    ripple, slope, and optional stop denominator is feasible and maximal in its
    domain, and the stored numerator is exactly `error_bound_num`. -/
theorem certifyWithModeCore_spec
    (okRipple okSlope : Nat → Bool)
    (hRdown : ∀ a b, 0 < a → a ≤ b → okRipple b = true → okRipple a = true)
    (hSdown : ∀ a b, 0 < a → a ≤ b → okSlope b = true → okSlope a = true)
    (rippleLo rippleInit slopeLo slopeInit passN stopInit : Nat)
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat)
    (okStop : Option (Nat → Bool))
    (hQdown : ∀ okq, okStop = some okq →
      ∀ a b, 0 < a → a ≤ b → okq b = true → okq a = true)
    {res : CoreResult}
    (hres : certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN okStop stopInit = some res) :
    okRipple res.ripple = true ∧ 1 ≤ res.ripple ∧
      res.ripple ≤ maxGainDenNat ∧
      (∀ y, y ≤ maxGainDenNat → okRipple y = true → y ≤ res.ripple) ∧
    okSlope res.slope = true ∧ 1 ≤ res.slope ∧
      res.slope ≤ maxGainDenNat ∧
      (∀ y, y ≤ maxGainDenNat → okSlope y = true → y ≤ res.slope) ∧
    errorBoundNum passN res.slope = some res.errNum ∧
    match res.stopQ with
    | none => okStop = none
    | some q =>
        ∃ okq, okStop = some okq ∧ okq q = true ∧ 1 ≤ q ∧ q ≤ maxGainDenNat ∧
          (∀ y, y ≤ maxGainDenNat → okq y = true → y ≤ q) := by
  unfold certifyWithModeCore at hres
  cases hR : maximizeFeasible okRipple rippleLo rippleInit with
  | none =>
      simp only [hR] at hres
      simp at hres
  | some ripple =>
      simp only [hR] at hres
      have hRspec := maximizeFeasible_some_spec okRipple hRdown hRLo hR
      obtain ⟨hRok, hR1, hRM, hRmax⟩ := hRspec
      cases hS : maximizeFeasible okSlope slopeLo slopeInit with
      | none =>
          simp only [hS] at hres
          simp at hres
      | some slope =>
          simp only [hS] at hres
          have hSspec := maximizeFeasible_some_spec okSlope hSdown hSLo hS
          obtain ⟨hSok, hS1, hSM, hSmax⟩ := hSspec
          cases hE : errorBoundNum passN slope with
          | none =>
              simp only [hE] at hres
              simp at hres
          | some e =>
              simp only [hE] at hres
              cases hStop : okStop with
              | none =>
                  simp only [hStop] at hres
                  simp only [Option.some.injEq] at hres
                  subst hres
                  exact ⟨hRok, hR1, hRM, hRmax, hSok, hS1, hSM, hSmax, hE, rfl⟩
              | some okq =>
                  simp only [hStop] at hres
                  cases hQ : maximizeFeasible okq 1 stopInit with
                  | none =>
                      simp only [hQ] at hres
                      simp at hres
                  | some q =>
                      simp only [hQ] at hres
                      have hQspec := maximizeFeasible_some_spec okq
                        (hQdown okq hStop) (by norm_num [maxGainDenNat]) hQ
                      obtain ⟨hQok, hQ1, hQM, hQmax⟩ := hQspec
                      simp only [Option.some.injEq] at hres
                      subst hres
                      refine ⟨hRok, hR1, hRM, hRmax, hSok, hS1, hSM, hSmax, hE, ?_⟩
                      exact ⟨okq, rfl, hQok, hQ1, hQM, hQmax⟩

/-- Exact failure characterization of the high-level `certify_with_mode`
    model: it returns `none` iff the ripple search fails, or the slope search
    fails after ripple succeeds, or `error_bound_num` fails after both succeed,
    or a requested stopband search fails. -/
theorem certifyWithModeCore_none_iff
    (okRipple okSlope : Nat → Bool)
    (rippleLo rippleInit slopeLo slopeInit passN stopInit : Nat)
    (okStop : Option (Nat → Bool)) :
    certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN okStop stopInit = none ↔
      (maximizeFeasible okRipple rippleLo rippleInit = none) ∨
      (∃ ripple,
        maximizeFeasible okRipple rippleLo rippleInit = some ripple ∧
        maximizeFeasible okSlope slopeLo slopeInit = none) ∨
      (∃ ripple slope,
        maximizeFeasible okRipple rippleLo rippleInit = some ripple ∧
        maximizeFeasible okSlope slopeLo slopeInit = some slope ∧
        errorBoundNum passN slope = none) ∨
      (∃ ripple slope e okq,
        maximizeFeasible okRipple rippleLo rippleInit = some ripple ∧
        maximizeFeasible okSlope slopeLo slopeInit = some slope ∧
        errorBoundNum passN slope = some e ∧
        okStop = some okq ∧
        maximizeFeasible okq 1 stopInit = none) := by
  unfold certifyWithModeCore
  cases hR : maximizeFeasible okRipple rippleLo rippleInit with
  | none => simp [hR]
  | some ripple =>
      cases hS : maximizeFeasible okSlope slopeLo slopeInit with
      | none => simp [hR, hS]
      | some slope =>
          cases hE : errorBoundNum passN slope with
          | none => simp [hR, hS, hE]
          | some e =>
              cases hStop : okStop with
              | none => simp [hR, hS, hE, hStop]
              | some okq =>
                  cases hQ : maximizeFeasible okq 1 stopInit with
                  | none => simp [hR, hS, hE, hStop, hQ]
                  | some q => simp [hR, hS, hE, hStop, hQ]

/-- End-to-end continuous certificate assembled from the high-level
    `certify_with_mode` model without any abstract `hok : passOKG/stopOKG`
    assumption.  The passband and stopband rows are checked through the
    concrete `prepare_pass_phase` / `prepare_stop_phase` coefficient-level
    `PreparedPower` predicates; once the model succeeds and the rational request
    bands are quantized, the result is a whole-bank `WithinPass` certificate
    plus the corresponding stopband amplitude bound. -/
theorem certifyWithModeCore_certificate
    {u K num den n r d stopN stopR stopD q : Nat}
    {rows : List (List ℤ)} {δ : ℝ} {ω : ℝ}
    {okRipple okSlope : Nat → Bool}
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : Nat}
    {okStop : Option (Nat → Bool)} {res : CoreResult}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hpassN : passN = n)
    (hδ : 0 ≤ δ)
    (hrows : rows.length = u)
    (hRdown : ∀ a b, 0 < a → a ≤ b → okRipple b = true → okRipple a = true)
    (hSdown : ∀ a b, 0 < a → a ≤ b → okSlope b = true → okSlope a = true)
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat)
    (hQdown : ∀ okq, okStop = some okq →
      ∀ a b, 0 < a → a ≤ b → okq b = true → okq a = true)
    (hres : certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN okStop stopInit = some res)
    (ht : 1 ≤ (res.ripple : ℝ) * (2 * δ - δ ^ 2))
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hsum : ∀ p < u, (rowAt rows p).sum = (1073741824 : ℤ))
    (hprep : ∀ p < u, ∃ pp : PreparedPassPhase,
      preparePassPhase u K p (rowAt rows p)
          ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) = some pp ∧
      pp.ripple.ok
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((1073741824 : ℤ) * (1073741824 : ℤ)) (res.ripple : ℤ) = true ∧
      pp.slope.ok 0
          (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
          ((res.slope : ℤ) * (res.slope : ℤ)) = true)
    (hqStop : quantizeStopFloor num den = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hstopRes : res.stopQ = some q)
    (hprepStop : ∀ p < u, ∃ pp : PreparedPower,
      prepareStopPhase (rowAt rows p)
          ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) = some pp ∧
      pp.ok 0
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((q : ℤ) * (q : ℤ)) = true)
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ res.slope
        ((res.errNum : ℝ) / (errorScaleNat : ℝ))) ∧
    (∀ p < u, ∀ a : ℝ,
      ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ)) := by
  have hspec := certifyWithModeCore_spec okRipple okSlope hRdown hSdown
    rippleLo rippleInit slopeLo slopeInit passN stopInit hRLo hSLo okStop
    hQdown hres
  obtain ⟨_hRok, hR1, _hRM, _hRmax, _hSok, _hS1, _hSM, _hSmax, hE, hstopPart⟩ := hspec
  rw [hpassN] at hE
  have hr : 0 < (res.ripple : ℝ) := by exact_mod_cast hR1
  have hpass := certificate_pass_rows_at_rated_band_prepared
    (u := u) (K := K) (num := num) (den := den) (n := n) (r := r) (d := d)
    (ripple := res.ripple) (slope := res.slope) (e := res.errNum)
    (rows := rows) (δ := δ) hu hv hq hpick hr hδ ht hrows hlen hsum hprep hE
  have hqpos : 0 < q := by
    rw [hstopRes] at hstopPart
    obtain ⟨_okq, _hStop, _hQok, hQ1, _hQM, _hQmax⟩ := hstopPart
    omega
  have hstop := certificate_stop_rows_at_rated_band_prepared
    (u := u) (K := K) (num := num) (den := den) (n := stopN) (r := stopR)
    (d := stopD) (q := q) (rows := rows) (ω := ω)
    hv hqStop hpickStop hrows hqpos hlen hprepStop hreq hpi
  exact ⟨hpass, hstop⟩

end Fir
