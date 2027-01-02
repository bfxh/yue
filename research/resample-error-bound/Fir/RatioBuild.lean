module

public import Fir.RatioMinHalf

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

namespace Fir

/-- Rust `MAX_COEFFICIENTS = 1 << 20`. -/
def maxCoefficientsNat : Nat := 2 ^ 20

/-- Number of coefficients for `up` phases and half-length `K`:
    `up * (2*K + 1)`. -/
def coeffCountModel (u K : Nat) : Nat :=
  u * (2 * K + 1)

/-- Model of `validate_count`: check `up * (2*K+1) ≤ MAX_COEFFICIENTS` and
    return the coefficient count, or `none` for `CoefficientsTooLarge`. -/
def validateCountModel (u K : Nat) : Option Nat :=
  if coeffCountModel u K ≤ maxCoefficientsNat then
    some (coeffCountModel u K)
  else
    none

/-- The `Err(ResampleError::CoefficientsTooLarge { .. }) => continue` branch
    predicate in `min_verified_half_len`. -/
def coefficientsTooLarge (u K : Nat) : Bool :=
  decide (maxCoefficientsNat < coeffCountModel u K)

theorem validateCountModel_eq_some_iff (u K : Nat) :
    validateCountModel u K = some (coeffCountModel u K) ↔
      coeffCountModel u K ≤ maxCoefficientsNat := by
  unfold validateCountModel
  by_cases h : coeffCountModel u K ≤ maxCoefficientsNat
  · simp [h]
  · simp [h]

theorem validateCountModel_eq_none_iff (u K : Nat) :
    validateCountModel u K = none ↔
      maxCoefficientsNat < coeffCountModel u K := by
  unfold validateCountModel
  by_cases h : coeffCountModel u K ≤ maxCoefficientsNat
  · have hnot : ¬ maxCoefficientsNat < coeffCountModel u K := Nat.not_lt.mpr h
    simp [h, hnot]
  · have hgt : maxCoefficientsNat < coeffCountModel u K := Nat.lt_of_not_ge h
    simp [h, hgt]

theorem coefficientsTooLarge_eq_true_iff (u K : Nat) :
    coefficientsTooLarge u K = true ↔
      maxCoefficientsNat < coeffCountModel u K := by
  unfold coefficientsTooLarge
  simp [decide_eq_true_eq]

/-- Within the accepted phase/half-length window, the coefficient count never
    exceeds `MAX_COEFFICIENTS`: `2048 * 257 = 526336 < 1048576 = 2^20`. -/
theorem coeffCountModel_le_maxCoefficients {u K : Nat}
    (hu : u ≤ 2048) (hK : K ≤ 128) :
    coeffCountModel u K ≤ maxCoefficientsNat := by
  have htaps : 2 * K + 1 ≤ 257 := by omega
  calc
    coeffCountModel u K = u * (2 * K + 1) := rfl
    _ ≤ 2048 * 257 := Nat.mul_le_mul hu htaps
    _ ≤ 2 ^ 20 := by norm_num [maxCoefficientsNat]

theorem coefficientsTooLarge_eq_false_of_bounds {u K : Nat}
    (hu : u ≤ 2048) (hK : K ≤ 128) :
    coefficientsTooLarge u K = false := by
  unfold coefficientsTooLarge
  have hle := coeffCountModel_le_maxCoefficients hu hK
  have hnot : ¬ maxCoefficientsNat < coeffCountModel u K := Nat.not_lt.mpr hle
  simp [hnot]

/-- Flattened Rust `coeffs` sliced into `u` phase rows of length `2*K+1`. -/
def rowsOfFlat (u K : Nat) (flat : List ℤ) : List (List ℤ) :=
  (List.range u).map (fun p =>
    (flat.drop (p * (2 * K + 1))).take (2 * K + 1))

theorem rowsOfFlat_length (u K : Nat) (flat : List ℤ) :
    (rowsOfFlat u K flat).length = u := by
  simp [rowsOfFlat]

theorem rowsOfFlat_rowAt {u K : Nat} {flat : List ℤ} {p : Nat} (hp : p < u) :
    rowAt (rowsOfFlat u K flat) p =
      (flat.drop (p * (2 * K + 1))).take (2 * K + 1) := by
  unfold rowAt rowsOfFlat
  have hlen : p < (List.range u).length := by simpa using hp
  simp [List.getElem?_map, List.getElem?_range, hp]

theorem rowsOfFlat_row_length {u K : Nat} {flat : List ℤ}
    (hlen : flat.length = u * (2 * K + 1)) {p : Nat} (hp : p < u) :
    (rowAt (rowsOfFlat u K flat) p).length = 2 * K + 1 := by
  rw [rowsOfFlat_rowAt hp, List.length_take, List.length_drop, hlen]
  have hle : 2 * K + 1 ≤ u * (2 * K + 1) - p * (2 * K + 1) := by
    have hp1 : p + 1 ≤ u := Nat.succ_le_of_lt hp
    have hmul : (p + 1) * (2 * K + 1) ≤ u * (2 * K + 1) :=
      Nat.mul_le_mul_right (2 * K + 1) hp1
    rw [Nat.succ_mul] at hmul
    omega
  exact Nat.min_eq_left hle

/-- Model of `with_half_len_reduced`'s coefficient table allocation: first the
    `validate_count` size guard, then a flat table whose length must equal the
    computed count; the result is sliced into phase rows. -/
def withHalfLenRowsModel (u K : Nat) (flat : List ℤ) : Option (List (List ℤ)) :=
  match validateCountModel u K with
  | none => none
  | some count =>
      if flat.length = count then some (rowsOfFlat u K flat) else none

theorem withHalfLenRowsModel_eq_some_of_flat {u K : Nat} {flat : List ℤ}
    (hu : u ≤ 2048) (hK : K ≤ 128)
    (hflat : flat.length = coeffCountModel u K) :
    withHalfLenRowsModel u K flat = some (rowsOfFlat u K flat) := by
  have hle := coeffCountModel_le_maxCoefficients hu hK
  unfold withHalfLenRowsModel validateCountModel
  simp [hle, hflat]

/-- Scan loop with the `CoefficientsTooLarge => continue` skip checked before
    pruning and verification, matching `min_verified_half_len`. -/
def halfSearchWithSkip (skip prune accept : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, start =>
      if skip start then
        halfSearchWithSkip skip prune accept fuel (start + 1)
      else if prune start then
        if accept start then some start
        else halfSearchWithSkip skip prune accept fuel (start + 1)
      else halfSearchWithSkip skip prune accept fuel (start + 1)

/-- If every candidate in the search window is buildable (skip is false), the
    skip-aware scan coincides with the plain pruned scan. -/
theorem halfSearchWithSkip_eq_of_skip_false
    (skip prune accept : Nat → Bool) (fuel start : Nat)
    (hskip : ∀ K, start ≤ K → K < start + fuel → skip K = false) :
    halfSearchWithSkip skip prune accept fuel start =
      halfSearchModel prune accept fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
      have hs : skip start = false := hskip start le_rfl (by omega)
      unfold halfSearchWithSkip halfSearchModel
      simp only [hs, Bool.false_eq_true, ↓reduceIte]
      by_cases hp : prune start = true
      · by_cases ha : accept start = true
        · simp [hp, ha]
        · have ha' : accept start = false := by
            cases h : accept start <;> simp_all
          simp only [hp, ha', Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1)]
          intro K h1 h2
          exact hskip K (by omega) (by omega)
      · have hp' : prune start = false := by
          cases h : prune start <;> simp_all
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        rw [ih (start + 1)]
        intro K h1 h2
        exact hskip K (by omega) (by omega)

/-- Concrete flat-coefficient version of the verified half-length scan:
    at each `K` in `1..=128`, skip if the `CoefficientsTooLarge` guard fires,
    otherwise run `phasesCanMeetSpecModel` and then `specAcceptModel` on the
    sliced phase rows `rowsOfFlat u K (flatOf K)`. -/
def minVerifiedHalfFlatModel
    (u n r d stopN stopR stopD : Nat)
    (flatOf : Nat → List ℤ) (spec : PruneSpec)
    (passEnd stopStart : ℝ) (grid : Nat) : Option Nat :=
  let rowsOf := fun K => rowsOfFlat u K (flatOf K)
  halfSearchWithSkip
    (fun K => coefficientsTooLarge u K)
    (fun K => phasesCanMeetSpecModel u K (rowsOf K) spec)
    (specAcceptModel u n r d stopN stopR stopD rowsOf spec
      passEnd stopStart grid)
    128 1

/-- In the legal phase/half-length window the `CoefficientsTooLarge` skip is
    never taken, so `minVerifiedHalfFlatModel` equals the pruned scan over
    `minVerifiedHalfSpecModel` with rows sliced from the flat table. -/
theorem minVerifiedHalfFlatModel_eq_minVerifiedHalfSpecModel
    {u n r d stopN stopR stopD : Nat}
    {flatOf : Nat → List ℤ} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (huMax : u ≤ 2048) :
    minVerifiedHalfFlatModel u n r d stopN stopR stopD flatOf spec
        passEnd stopStart grid =
      minVerifiedHalfSpecModel u n r d stopN stopR stopD
        (fun K => rowsOfFlat u K (flatOf K)) spec passEnd stopStart grid := by
  unfold minVerifiedHalfFlatModel minVerifiedHalfSpecModel
  apply halfSearchWithSkip_eq_of_skip_false
  intro K h1 h2
  have hK : K ≤ 128 := by omega
  exact coefficientsTooLarge_eq_false_of_bounds huMax hK

/-- Successful outcome of the flat-table scan: the returned `K` is the first
    `1..=128` candidate whose phase rows pass pruning and whose row-driver
    result passes all modelled `check_spec` fields; the `CoefficientsTooLarge`
    skip is never taken in this window. -/
theorem minVerifiedHalfFlatModel_some_spec
    {u num den n r d stopN stopR stopD : Nat}
    {flatOf : Nat → List ℤ} {spec : PruneSpec}
    {passEnd stopStart : ℝ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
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
    (h : minVerifiedHalfFlatModel u n r d stopN stopR stopD flatOf spec
      passEnd stopStart grid = some K) :
    1 ≤ K ∧ K ≤ 128 ∧
      coefficientsTooLarge u K = false ∧
      phasesCanMeetSpecModel u K (rowsOfFlat u K (flatOf K)) spec = true ∧
      specAcceptModel u n r d stopN stopR stopD
        (fun j => rowsOfFlat u j (flatOf j)) spec
        passEnd stopStart grid K = true ∧
      (∃ res, certifyWithModeRowsEstimate u K n r d stopR stopD
          (rowsOfFlat u K (flatOf K)) passEnd stopStart grid = some res ∧
        specCheckOK u K n r d stopN stopR stopD
          (rowsOfFlat u K (flatOf K)) res spec = true) ∧
      ∀ j, 1 ≤ j → j < K →
        specAcceptModel u n r d stopN stopR stopD
          (fun j => rowsOfFlat u j (flatOf j)) spec
          passEnd stopStart grid j ≠ true := by
  have heq := minVerifiedHalfFlatModel_eq_minVerifiedHalfSpecModel
    (flatOf := flatOf) (spec := spec) (passEnd := passEnd)
    (stopStart := stopStart) (grid := grid) (n := n) (r := r) (d := d)
    (stopN := stopN) (stopR := stopR) (stopD := stopD) (u := u) huMax
  rw [heq] at h
  have hspec := minVerifiedHalfSpecModel_some_spec
    (rowsOf := fun K => rowsOfFlat u K (flatOf K))
    hu huMax
    (fun K _ _ => rowsOfFlat_length u K (flatOf K))
    hv hq hpick hdStop hspecPass hspecWF hstopQuant h
  obtain ⟨h1, h2, hprune, hacc, hw, hfirst⟩ := hspec
  refine ⟨h1, h2, ?_, hprune, hacc, hw, hfirst⟩
  exact coefficientsTooLarge_eq_false_of_bounds huMax h2

end Fir
