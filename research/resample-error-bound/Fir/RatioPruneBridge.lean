module

public import Fir.RatioPrune
public import Fir.RatioDriver

set_option maxRecDepth 20000

@[expose] public section

noncomputable section

namespace Fir

/-- If the concrete row-level `certify_with_mode` driver succeeds on a design
    and the chosen `ripple`/`slope`/stop parameters meet the requested binary64
    tolerances, then the design is `PruneFeasible` for the corresponding
    `PruneSpec`. -/
theorem pruneFeasible_of_rowsEstimate_some
    {u K num den n r d stopN stopR stopD : ℕ}
    {rows : List (List ℤ)} {passEnd stopStart : ℝ} {grid : ℕ}
    {res : CoreResult} {spec : PruneSpec}
    (hu : 0 < u) (hK : 0 < K) (huMax : u ≤ 2048) (hKMax : K ≤ 128)
    (hrows : rows.length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hres : certifyWithModeRowsEstimate u K n r d stopR stopD
      rows passEnd stopStart grid = some res)
    (hRippleOK : RippleOK res.ripple spec.rippleTol.scaled (2 ^ 1074))
    (hcomplex : ∀ limit, spec.complexTol = some limit →
      if symmetricRow u K rows then
        RippleOK res.ripple limit.scaled (2 ^ 1074)
      else
        SlopeOK n limit.scaled (2 ^ 1074) res.slope)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD))
    (hstopTol : ∀ st, spec.stop = some st →
      ∀ q, res.stopQ = some q →
      StopOK q st.gainTol.scaled (2 ^ 1074)) :
    PruneFeasible u K rows spec := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by have := hcover.1; omega
  have hqStopLt : ∀ st, spec.stop = some st → 0 < stopN ∧ stopN < bandHalfNat := by
    intro st hst
    obtain ⟨hvb, hqs, hpks⟩ := hstopQuant st hst
    have hqiff2 := (quantizeStopFloor_eq_some_iff hvb).mp hqs
    exact ⟨by omega, hqiff2.2.2⟩
  have hstop0 : ∀ st, spec.stop = some st → 0 < stopN := by
    intro st hst
    exact (hqStopLt st hst).1
  have hstop2 : ∀ st, spec.stop = some st → 2 * stopN < bandScaleNat := by
    intro st hst
    have hlt := (hqStopLt st hst).2
    dsimp [bandHalfNat, bandScaleNat] at hlt ⊢
    omega
  have hSLo : minimumSlope n ≤ maxGainDenNat :=
    minimumSlope_le_maxGainDenNat hnlt
  have hres' := hres
  unfold certifyWithModeRowsEstimate at hres'
  have hcore := certifyWithModeCore_spec
    (okRipple := passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    (okSlope := passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    (hRdown := passRippleRowsOK_down hdPass)
    (hSdown := passSlopeRowsOK_down hdPass)
    (rippleLo := 1)
    (rippleInit := initialRippleEstimate
      (estimateBand u K grid rows 0 passEnd 1).1)
    (slopeLo := minimumSlope n)
    (slopeInit := initialSlopeEstimate (minimumSlope n)
      (estimateBand u K grid rows 0 passEnd 1).2)
    (passN := n)
    (stopInit := initialSlopeEstimate 1
      (estimateBand u K grid rows stopStart (1 / 2) 0).1)
    (hRLo := by norm_num [maxGainDenNat])
    (hSLo := hSLo)
    (okStop := some (stopQRowsOK u rows
      ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
    (hQdown := by
      intro okq hokq
      simp only [Option.some.injEq] at hokq
      subst okq
      intro a b ha hab hb
      exact stopQRowsOK_down hdStop a b ha hab hb)
    (hres := hres')
  obtain ⟨hRok, hR1, hRM, _hRmax, hSok, hS1, hSM, _hSmax, _hE, hstopPart⟩ := hcore
  refine ⟨hu, hK, huMax, hKMax, hrows, hspecWF, ?_, n, r, d, res.ripple, res.slope,
    (by simpa [hspecPass.1, hspecPass.2] using hq), hpick, ?_, hRM, hRok, ?_, ?_⟩
  · simpa [hspecPass.1, hspecPass.2] using hv
  · exact hRippleOK
  · cases hcomp : spec.complexTol with
    | none => simp
    | some limit =>
        simp only
        by_cases hsym : symmetricRow u K rows = true
        · rw [if_pos hsym]
          have hthis := hcomplex limit hcomp
          simpa only [hsym, ↓reduceIte] using hthis
        · rw [if_neg hsym]
          have hthis := hcomplex limit hcomp
          have hslope : SlopeOK n limit.scaled (2 ^ 1074) res.slope := by
            simpa only [hsym, Bool.false_eq_true, ↓reduceIte] using hthis
          exact ⟨hslope, hSM, hSok⟩
  · -- Stopband obligation of `PruneFeasible`.
    cases hstop : spec.stop with
    | none => simp
    | some st =>
        have hdat := hstopQuant st hstop
        obtain ⟨hvb, hqs, hpks⟩ := hdat
        -- The core-spec result gives `res.stopQ = some q` and the stop predicate.
        cases hsq : res.stopQ with
        | none =>
            simp [hsq] at hstopPart
        | some q =>
            simp only [hsq] at hstopPart
            obtain ⟨okq, hEq, hPred, _hq1, hqM, _hqMax⟩ := hstopPart
            simp only [Option.some.injEq] at hEq
            subst okq
            have hTol := hstopTol st hstop q hsq
            exact ⟨hvb, q, hTol, hqM,
              stopN, stopR, stopD, hqs, hpks, hPred⟩

/-- Direct pruning corollary: a successful concrete row driver at requested
    binary64 tolerances cannot be rejected by `phases_can_meet_spec`. -/
theorem phasesCanMeetSpecModel_true_of_rowsEstimate_some
    {u K num den n r d stopN stopR stopD : ℕ}
    {rows : List (List ℤ)} {passEnd stopStart : ℝ} {grid : ℕ}
    {res : CoreResult} {spec : PruneSpec}
    (hu : 0 < u) (hK : 0 < K) (huMax : u ≤ 2048) (hKMax : K ≤ 128)
    (hrows : rows.length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hres : certifyWithModeRowsEstimate u K n r d stopR stopD
      rows passEnd stopStart grid = some res)
    (hRippleOK : RippleOK res.ripple spec.rippleTol.scaled (2 ^ 1074))
    (hcomplex : ∀ limit, spec.complexTol = some limit →
      if symmetricRow u K rows then
        RippleOK res.ripple limit.scaled (2 ^ 1074)
      else
        SlopeOK n limit.scaled (2 ^ 1074) res.slope)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD))
    (hstopTol : ∀ st, spec.stop = some st →
      ∀ q, res.stopQ = some q →
      StopOK q st.gainTol.scaled (2 ^ 1074)) :
    phasesCanMeetSpecModel u K rows spec = true :=
  phasesCanMeetSpecModel_true_of_feasible
    (pruneFeasible_of_rowsEstimate_some hu hK huMax hKMax hrows hv hq hpick hdStop
      hspecPass hspecWF hres hRippleOK hcomplex hstopQuant hstopTol)

end Fir
