module

public import Fir.RatioHalfSearch

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

namespace Fir

/-- Model of the per-candidate acceptance step in
    `DesignSpec::min_verified_half_len`: run the concrete row driver
    `certifyWithModeRowsEstimate` for this `half_len`, and require the
    resulting certificate bounds to pass every modelled `check_spec` field. -/
def specAcceptModel
    (u n r d stopN stopR stopD : Nat)
    (rowsOf : Nat → List (List ℤ)) (spec : PruneSpec)
    (passEnd stopStart : ℝ) (grid : Nat) (K : Nat) : Bool :=
  match certifyWithModeRowsEstimate u K n r d stopR stopD
      (rowsOf K) passEnd stopStart grid with
  | some res => specCheckOK u K n r d stopN stopR stopD (rowsOf K) res spec
  | none => false

/-- Exact witness characterization of `specAcceptModel`. -/
theorem specAcceptModel_eq_true_iff
    (u n r d stopN stopR stopD : Nat)
    (rowsOf : Nat → List (List ℤ)) (spec : PruneSpec)
    (passEnd stopStart : ℝ) (grid : Nat) (K : Nat) :
    specAcceptModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid K = true ↔
      ∃ res, certifyWithModeRowsEstimate u K n r d stopR stopD
          (rowsOf K) passEnd stopStart grid = some res ∧
        specCheckOK u K n r d stopN stopR stopD (rowsOf K) res spec = true := by
  unfold specAcceptModel
  cases h : certifyWithModeRowsEstimate u K n r d stopR stopD
      (rowsOf K) passEnd stopStart grid with
  | none => simp [h]
  | some res => simp [h]

/-- A candidate accepted by `specAcceptModel` always passes the
    `phases_can_meet_spec` pruning model, provided the row geometry, quantized
    bands and specification well-formedness preconditions of
    `phasesCanMeetSpecModel_true_of_specCheck` hold at this `K`. -/
theorem specAcceptModel_true_imp_phasesCanMeetSpec
    {u num den n r d stopN stopR stopD K : Nat}
    {rowsOf : Nat → List (List ℤ)} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (hu : 0 < u) (hK : 0 < K) (huMax : u ≤ 2048) (hKMax : K ≤ 128)
    (hrows : (rowsOf K).length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD))
    (hacc : specAcceptModel u n r d stopN stopR stopD rowsOf spec
      passEnd stopStart grid K = true) :
    phasesCanMeetSpecModel u K (rowsOf K) spec = true := by
  rw [specAcceptModel_eq_true_iff] at hacc
  obtain ⟨res, hres, hcheck⟩ := hacc
  exact phasesCanMeetSpecModel_true_of_specCheck hu hK huMax hKMax hrows
    hv hq hpick hdStop hspecPass hspecWF hres hcheck hstopQuant

/-- Concrete `min_verified_half_len` scan: at each `K` in `1..=128`, first
    check `phasesCanMeetSpecModel`, then `specAcceptModel`, and return the
    first accepted candidate. -/
def minVerifiedHalfSpecModel
    (u n r d stopN stopR stopD : Nat)
    (rowsOf : Nat → List (List ℤ)) (spec : PruneSpec)
    (passEnd stopStart : ℝ) (grid : Nat) : Option Nat :=
  minVerifiedHalfModel
    (fun K => phasesCanMeetSpecModel u K (rowsOf K) spec)
    (specAcceptModel u n r d stopN stopR stopD rowsOf spec
      passEnd stopStart grid)

/-- Successful outcome of the concrete verified-half-length scan: the returned
    `K` is in `1..=128`, there is a row-driver result for `K` whose certificate
    bounds pass all modelled `check_spec` fields, and no smaller `j` in
    `1..=K-1` has such an accepted result. -/
theorem minVerifiedHalfSpecModel_some_spec
    {u num den n r d stopN stopR stopD : Nat}
    {rowsOf : Nat → List (List ℤ)} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hrowsAll : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD))
    {K : Nat}
    (h : minVerifiedHalfSpecModel u n r d stopN stopR stopD rowsOf spec
      passEnd stopStart grid = some K) :
    1 ≤ K ∧ K ≤ 128 ∧
      phasesCanMeetSpecModel u K (rowsOf K) spec = true ∧
      specAcceptModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid K = true ∧
      (∃ res, certifyWithModeRowsEstimate u K n r d stopR stopD
          (rowsOf K) passEnd stopStart grid = some res ∧
        specCheckOK u K n r d stopN stopR stopD (rowsOf K) res spec = true) ∧
      ∀ j, 1 ≤ j → j < K →
        specAcceptModel u n r d stopN stopR stopD rowsOf spec
          passEnd stopStart grid j ≠ true := by
  have hspec := minVerifiedHalfModel_some_spec
    (fun K => phasesCanMeetSpecModel u K (rowsOf K) spec)
    (specAcceptModel u n r d stopN stopR stopD rowsOf spec
      passEnd stopStart grid) h
  obtain ⟨h1, h2, hprune, hacc, hfirst⟩ := hspec
  have hw := (specAcceptModel_eq_true_iff u n r d stopN stopR stopD rowsOf spec
    passEnd stopStart grid K).mp hacc
  refine ⟨h1, h2, hprune, hacc, hw, ?_⟩
  intro j hj1 hjlt haccj
  have hprunej : phasesCanMeetSpecModel u j (rowsOf j) spec = true :=
    specAcceptModel_true_imp_phasesCanMeetSpec hu (by omega) huMax
      (by omega) (hrowsAll j hj1 (by omega)) hv hq hpick hdStop
      hspecPass hspecWF hstopQuant haccj
  exact hfirst j hj1 hjlt ⟨hprunej, haccj⟩

/-- Exact failure characterization of the concrete verified-half-length scan:
    it returns `none` iff no `K` in `1..=128` has a row-driver result whose
    certificate bounds pass all modelled `check_spec` fields. -/
theorem minVerifiedHalfSpecModel_none_iff
    {u num den n r d stopN stopR stopD : Nat}
    {rowsOf : Nat → List (List ℤ)} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hrowsAll : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD)) :
    minVerifiedHalfSpecModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid = none ↔
      ∀ K, 1 ≤ K → K ≤ 128 →
        ¬ ∃ res, certifyWithModeRowsEstimate u K n r d stopR stopD
            (rowsOf K) passEnd stopStart grid = some res ∧
          specCheckOK u K n r d stopN stopR stopD (rowsOf K) res spec = true := by
  unfold minVerifiedHalfSpecModel minVerifiedHalfModel
  rw [halfSearchModel_none_iff]
  constructor
  · intro h K h1 h2 hwit
    have hKlt : K < 1 + 128 := by omega
    obtain ⟨res, hres, hck⟩ := hwit
    have hacc : specAcceptModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid K = true :=
      (specAcceptModel_eq_true_iff u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid K).mpr ⟨res, hres, hck⟩
    have hprune : phasesCanMeetSpecModel u K (rowsOf K) spec = true :=
      specAcceptModel_true_imp_phasesCanMeetSpec hu (by omega) huMax h2
        (hrowsAll K h1 h2) hv hq hpick hdStop hspecPass hspecWF
        hstopQuant hacc
    exact h K h1 hKlt ⟨hprune, hacc⟩
  · intro hno K h1 hKlt hp
    have h2 : K ≤ 128 := by omega
    have hacc : specAcceptModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid K = true := hp.2
    rw [specAcceptModel_eq_true_iff] at hacc
    exact hno K h1 h2 hacc

/-- Under the same per-candidate soundness preconditions, pruning does not
    change the concrete `min_verified_half_len` result: the pruned scan equals
    the unpruned scan over all candidates in `1..=128`. -/
theorem minVerifiedHalfSpecModel_eq_unpruned
    {u num den n r d stopN stopR stopD : Nat}
    {rowsOf : Nat → List (List ℤ)} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hrowsAll : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hdStop : 0 < ((stopD : ℤ)))
    (hspecPass : spec.passNum = num ∧ spec.passDen = den)
    (hspecWF : spec.WellFormed)
    (hstopQuant : ∀ st, spec.stop = some st →
      validBand st.cyclesNum st.cyclesDen ∧
      quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
      stopPickRatio stopN = some (stopR, stopD)) :
    minVerifiedHalfSpecModel u n r d stopN stopR stopD rowsOf spec
        passEnd stopStart grid =
      minVerifiedHalfModel (fun _ => true)
        (specAcceptModel u n r d stopN stopR stopD rowsOf spec
          passEnd stopStart grid) := by
  apply minVerifiedHalfModel_eq_unpruned_of_sound
  intro K h1 h2 hacc
  exact specAcceptModel_true_imp_phasesCanMeetSpec hu (by omega) huMax h2
    (hrowsAll K h1 h2) hv hq hpick hdStop hspecPass hspecWF
    hstopQuant hacc

end Fir
