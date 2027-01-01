module

public import Fir.RatioMaximize

@[expose] public section

noncomputable section

namespace Fir

/-- Integer state of Rust `PreparedPower`: `ds = s*d`, the head `first` of the
    combined power series, the absolute tail mass, and the row energy `energy`. -/
structure PreparedPower where
  ds : ℤ
  first : ℤ
  tailMass : ℤ
  energy : ℤ
  deriving Repr, DecidableEq

/-- Model of `PreparedPower::prepare`: reject non-positive `d`, then build `ds`,
    the head and absolute tail mass of `combine (sweep b r p) (-2*d*q)`. -/
def preparePower (b r d : ℤ) (xs : List ℤ) : Option PreparedPower :=
  if 0 < d then
    let (s, p, q) := backward b r d (lags xs)
    let ds := s * d
    let inner := combine (sweep b r p) (times (-2 * d) q)
    let first := inner.headD 0
    let tailMass := mass inner.tail
    some ⟨ds, first, tailMass, energy0 xs⟩
  else
    none

/-- Model of `PreparedPower::ok`: exact integer `ℓ¹` inequality. -/
def PreparedPower.ok (pp : PreparedPower) (goal tolerance den : ℤ) : Bool :=
  decide (0 < pp.ds ∧ 0 < den ∧
    den * (|pp.ds * (pp.energy - goal) + pp.first| + pp.tailMass)
      ≤ tolerance * pp.ds)

/-- The two `PreparedPower` states built by Rust `prepare_pass_phase`. -/
structure PreparedPassPhase where
  ripple : PreparedPower
  slope : PreparedPower

/-- Rust `prepare_pass_phase` builds both the ripple and the weighted-slope
    `PreparedPower` states from the same coefficient row. -/
def preparePassPhase (u half phase : ℕ) (row : List ℤ) (b r d : ℤ) :
    Option PreparedPassPhase :=
  match preparePower b r d row with
  | none => none
  | some ripple =>
    match preparePower b r d
        (weighted (u : ℤ) (-((u : ℤ) * (half : ℤ)) - (phase : ℤ)) row) with
    | none => none
    | some slope => some ⟨ripple, slope⟩

/-- Rust `prepare_stop_phase` prepares the unweighted row. -/
def prepareStopPhase (row : List ℤ) (b r d : ℤ) : Option PreparedPower :=
  preparePower b r d row

private theorem mass_combine_singleton_cons (t : ℤ) (inner : List ℤ) :
    mass (combine [t] inner) =
      |t + inner.headD 0| + mass inner.tail := by
  cases inner with
  | nil => simp [combine, mass, List.headD, List.tail]
  | cons a as =>
      cases as with
      | nil => simp [combine, mass, List.headD, List.tail]
      | cons b bs => simp [combine, mass, List.headD, List.tail]

/-- The cached `PreparedPower::ok` predicate computes exactly `powerOK` from the
    same coefficient row, whenever `d > 0` (the precondition under which
    `prepare` returns `some`). -/
theorem preparePower_ok_eq_powerOK
    {b r d goal tolerance den : ℤ} {xs : List ℤ} {pp : PreparedPower}
    (hd : 0 < d) (hprep : preparePower b r d xs = some pp) :
    pp.ok goal tolerance den = powerOK b r d goal tolerance den xs := by
  unfold preparePower at hprep
  rw [if_pos hd] at hprep
  simp only [Option.some.injEq] at hprep
  subst hprep
  unfold PreparedPower.ok powerOK
  let g := backward b r d (lags xs)
  let s := g.1
  let p := g.2.1
  let q := g.2.2
  let inner := combine (sweep b r p) (times (-2 * d) q)
  have hmass : mass (combine [d * s * (energy0 xs - goal)] inner) =
      |s * d * (energy0 xs - goal) + inner.headD 0| + mass inner.tail := by
    rw [mass_combine_singleton_cons]
    rw [show d * s * (energy0 xs - goal) =
      s * d * (energy0 xs - goal) by ring]
  have hcond : (0 < s * d ∧ 0 < den ∧
      den * (|s * d * (energy0 xs - goal) + inner.headD 0| + mass inner.tail)
        ≤ tolerance * (s * d)) ↔
      (0 < d * s ∧ 0 < den ∧
        den * mass (combine [d * s * (energy0 xs - goal)] inner)
          ≤ tolerance * (d * s)) := by
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, ?_⟩
      · rw [mul_comm]; exact h1
      · rw [hmass]
        rw [show tolerance * (d * s) = tolerance * (s * d) by rw [mul_comm d s]]
        exact h3
    · rintro ⟨h1, h2, h3⟩
      refine ⟨?_, h2, ?_⟩
      · rw [mul_comm s d]; exact h1
      · rw [hmass] at h3
        rw [show tolerance * (d * s) = tolerance * (s * d) by rw [mul_comm d s]] at h3
        exact h3
  have hbool : decide (0 < s * d ∧ 0 < den ∧
      den * (|s * d * (energy0 xs - goal) + inner.headD 0| + mass inner.tail)
        ≤ tolerance * (s * d)) =
      decide (0 < d * s ∧ 0 < den ∧
        den * mass (combine [d * s * (energy0 xs - goal)] inner)
          ≤ tolerance * (d * s)) := by
    exact decide_eq_decide.mpr hcond
  -- Discharge the definitional lets on both sides.
  dsimp only [g, s, p, q, inner]
  exact hbool

/-- Exact decomposition of a successful `preparePassPhase`. -/
theorem preparePassPhase_eq_some_iff
    {u half phase : ℕ} {row : List ℤ} {b r d : ℤ}
    {pp : PreparedPassPhase} :
    preparePassPhase u half phase row b r d = some pp ↔
      preparePower b r d row = some pp.ripple ∧
      preparePower b r d
        (weighted (u : ℤ) (-((u : ℤ) * (half : ℤ)) - (phase : ℤ)) row)
        = some pp.slope := by
  unfold preparePassPhase
  cases h1 : preparePower b r d row with
  | none => simp [h1]
  | some ripple =>
      cases h2 : preparePower b r d
          (weighted (u : ℤ) (-((u : ℤ) * (half : ℤ)) - (phase : ℤ)) row) with
      | none => simp [h1, h2]
      | some slope =>
          simp only [h1, h2, Option.some.injEq, PreparedPassPhase.mk.injEq]
          constructor
          · rintro rfl
            exact ⟨rfl, rfl⟩
          · rintro ⟨h1', h2'⟩
            subst h1'
            subst h2'
            rfl

/-- Per-phase `PreparedPower` checks imply the `passOKG` coefficient predicate. -/
theorem preparePassPhase_passOKG
    {u half phase ripple slope : ℕ} {row : List ℤ} {b r d : ℤ}
    {pp : PreparedPassPhase}
    (hd : 0 < d)
    (hlen : row.length = 2 * half + 1)
    (hsum : row.sum = (1073741824 : ℤ))
    (hprep : preparePassPhase u half phase row b r d = some pp)
    (hrip : pp.ripple.ok
      ((1073741824 : ℤ) * (1073741824 : ℤ))
      ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) = true)
    (hslp : pp.slope.ok 0
      (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
      ((slope : ℤ) * (slope : ℤ)) = true) :
    passOKG u half b r d ripple slope phase row = true := by
  obtain ⟨hrp, hsp⟩ := (preparePassPhase_eq_some_iff (u := u) (half := half)
    (phase := phase) (row := row) (b := b) (r := r) (d := d) (pp := pp)).mp hprep
  have hrip' : powerOK b r d
      ((1073741824 : ℤ) * (1073741824 : ℤ))
      ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) row = true := by
    rw [← preparePower_ok_eq_powerOK hd hrp]
    exact hrip
  have hslp' : powerOK b r d 0
      (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
      ((slope : ℤ) * (slope : ℤ))
      (weighted (u : ℤ) (-((u : ℤ) * (half : ℤ)) - (phase : ℤ)) row) = true := by
    rw [← preparePower_ok_eq_powerOK hd hsp]
    exact hslp
  simp [passOKG, hlen, hsum, hslp']
  simpa using hrip'

/-- Per-phase `PreparedPower` check implies the `stopOKG` coefficient predicate. -/
theorem prepareStopPhase_stopOKG
    {row : List ℤ} {b r d : ℤ} {q : ℕ} {pp : PreparedPower}
    (hd : 0 < d)
    (hprep : prepareStopPhase row b r d = some pp)
    (hok : pp.ok 0
      ((1073741824 : ℤ) * (1073741824 : ℤ))
      ((q : ℤ) * (q : ℤ)) = true) :
    stopOKG b r d q row = true := by
  have h' : powerOK b r d 0
      ((1073741824 : ℤ) * (1073741824 : ℤ)) ((q : ℤ) * (q : ℤ)) row = true := by
    rw [← preparePower_ok_eq_powerOK hd hprep]
    exact hok
  simp [stopOKG]
  simpa using h'

/-- Passband end-to-end certificate replacing the abstract `hok : passOKG`
    hypothesis by concrete `prepare_pass_phase` coefficient-level checks. -/
theorem certificate_pass_rows_at_rated_band_prepared
    {u K num den n r d ripple slope e : ℕ}
    {rows : List (List ℤ)} {δ : ℝ}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hr : 0 < (ripple : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ) * (2 * δ - δ ^ 2))
    (hrows : rows.length = u)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hsum : ∀ p < u, (rowAt rows p).sum = (1073741824 : ℤ))
    (hprep : ∀ p < u, ∃ pp : PreparedPassPhase,
      preparePassPhase u K p (rowAt rows p)
          ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) = some pp ∧
      pp.ripple.ok
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) = true ∧
      pp.slope.ok 0
        (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
        ((slope : ℤ) * (slope : ℤ)) = true)
    (herror : errorBoundNum n slope = some e) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope
        ((e : ℝ) / (errorScaleNat : ℝ)) := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := passPickRatio_cover hn0 hn2 hpick
  have hd : 0 < (d : ℤ) := by have := hcover.1; omega
  have hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) ripple slope p
        (rowAt rows p) = true := by
    intro p hp
    obtain ⟨pp, hprep', hrip, hslp⟩ := hprep p hp
    exact preparePassPhase_passOKG hd (hlen p hp) (hsum p hp) hprep' hrip hslp
  exact certificate_pass_rows_at_rated_band_error_bound
    hu hv hq hpick hr hδ ht hrows hok herror

/-- Stopband end-to-end amplitude certificate replacing the abstract
    `hok : stopOKG` hypothesis by concrete `prepare_stop_phase` checks. -/
theorem certificate_stop_rows_at_rated_band_prepared
    {u K num den n r d q : ℕ}
    {rows : List (List ℤ)} {ω : ℝ}
    (hv : validBand num den)
    (hq : quantizeStopFloor num den = some n)
    (hpick : stopPickRatio n = some (r, d))
    (hrows : rows.length = u)
    (hqpos : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hprep : ∀ p < u, ∃ pp : PreparedPower,
      prepareStopPhase (rowAt rows p) ((r : ℤ) - (d : ℤ)) (r : ℤ) (d : ℤ)
        = some pp ∧
      pp.ok 0
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((q : ℤ) * (q : ℤ)) = true)
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    ∀ p < u, ∀ a : ℝ,
      ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
  have hqiff := (quantizeStopFloor_eq_some_iff hv).mp hq
  have hn0 : 0 < n := by omega
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := stopPickRatio_cover hn0 hn2 hpick
  have hd : 0 < (d : ℤ) := by have := hcover.1; omega
  have hok : ∀ p < u,
      stopOKG ((r : ℤ) - (d : ℤ)) (r : ℤ) (d : ℤ) q
        (rowAt rows p) = true := by
    intro p hp
    obtain ⟨pp, hprep', hokp⟩ := hprep p hp
    exact prepareStopPhase_stopOKG hd hprep' hokp
  exact certificate_stop_rows_at_rated_band hv hq hpick hrows hqpos hlen hok hreq hpi

end Fir
