module

public import Fir.RatioCertify
public import Fir.Prune

@[expose] public section

noncomputable section

namespace Fir

private theorem all_range_eq_true_iff {u : ℕ} {f : ℕ → Bool} :
    (List.range u).all f = true ↔ ∀ p < u, f p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact h p (List.mem_range.mpr hp)
  · intro h p hp
    exact h p (List.mem_range.mp hp)

/-- Concrete passband ripple predicate over the coefficient rows: every phase
    has a well-formed DC row and a successful `prepare_pass_phase` whose
    `PreparedPower::ok` ripple check passes for the candidate denominator. -/
def passRippleRowsOK (u K : ℕ) (rows : List (List ℤ)) (b r d : ℤ)
    (ripple : ℕ) : Bool :=
  (List.range u).all fun phase =>
    let row := rowAt rows phase
    decide (row.length = 2 * K + 1 ∧ row.sum = (1073741824 : ℤ)) &&
      match preparePassPhase u K phase row b r d with
      | none => false
      | some pp => pp.ripple.ok
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ)

/-- Concrete passband slope predicate over the coefficient rows, using the
    prepared weighted-slope `PreparedPower::ok` check on every phase. -/
def passSlopeRowsOK (u K : ℕ) (rows : List (List ℤ)) (b r d : ℤ)
    (slope : ℕ) : Bool :=
  (List.range u).all fun phase =>
    match preparePassPhase u K phase (rowAt rows phase) b r d with
    | none => false
    | some pp => pp.slope.ok 0
        (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
        ((slope : ℤ) * (slope : ℤ))

/-- Concrete stopband predicate over the coefficient rows, using the prepared
    unweighted `PreparedPower::ok` check on every phase. -/
def stopQRowsOK (u : ℕ) (rows : List (List ℤ)) (b r d : ℤ)
    (q : ℕ) : Bool :=
  (List.range u).all fun phase =>
    match prepareStopPhase (rowAt rows phase) b r d with
    | none => false
    | some pp => pp.ok 0
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((q : ℤ) * (q : ℤ))

private theorem preparePassPhase_ripple_ok_eq_powerOK
    {u K phase : ℕ} {row : List ℤ} {b r d : ℤ}
    {pp : PreparedPassPhase} {ripple : ℕ}
    (hd : 0 < d)
    (hprep : preparePassPhase u K phase row b r d = some pp) :
    pp.ripple.ok
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) =
      powerOK b r d
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) row := by
  have hrp := (preparePassPhase_eq_some_iff (u := u) (half := K)
    (phase := phase) (row := row) (b := b) (r := r) (d := d)
    (pp := pp)).mp hprep |>.1
  exact preparePower_ok_eq_powerOK hd hrp

private theorem preparePassPhase_slope_ok_eq_powerOK
    {u K phase : ℕ} {row : List ℤ} {b r d : ℤ}
    {pp : PreparedPassPhase} {slope : ℕ}
    (hd : 0 < d)
    (hprep : preparePassPhase u K phase row b r d = some pp) :
    pp.slope.ok 0
        (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
        ((slope : ℤ) * (slope : ℤ)) =
      powerOK b r d 0
        (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
        ((slope : ℤ) * (slope : ℤ))
        (weighted (u : ℤ) (-((u : ℤ) * (K : ℤ)) - (phase : ℤ)) row) := by
  have hsp := (preparePassPhase_eq_some_iff (u := u) (half := K)
    (phase := phase) (row := row) (b := b) (r := r) (d := d)
    (pp := pp)).mp hprep |>.2
  exact preparePower_ok_eq_powerOK hd hsp

/-- Concrete ripple predicate is downward closed on positive candidates. -/
theorem passRippleRowsOK_down {u K : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} (hd : 0 < d) :
    ∀ a c : ℕ, 0 < a → a ≤ c →
      passRippleRowsOK u K rows b r d c = true →
      passRippleRowsOK u K rows b r d a = true := by
  intro a c ha hac hc
  unfold passRippleRowsOK at hc ⊢
  rw [all_range_eq_true_iff] at hc ⊢
  intro p hp
  have hpc := hc p hp
  dsimp only at hpc
  rw [Bool.and_eq_true] at hpc
  obtain ⟨hhead, hbody⟩ := hpc
  cases hprep : preparePassPhase u K p (rowAt rows p) b r d with
  | none => simp [hprep] at hbody
  | some pp =>
      have hok : pp.ripple.ok
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((1073741824 : ℤ) * (1073741824 : ℤ)) (c : ℤ) = true := by
        simpa [hprep] using hbody
      have hpw : powerOK b r d
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((1073741824 : ℤ) * (1073741824 : ℤ)) (c : ℤ)
          (rowAt rows p) = true := by
        rwa [preparePassPhase_ripple_ok_eq_powerOK hd hprep] at hok
      have ha0 : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hale : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
      have hpa := powerOK_den_mono hpw ha0 hale
      have hoka : pp.ripple.ok
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((1073741824 : ℤ) * (1073741824 : ℤ)) (a : ℤ) = true := by
        rw [preparePassPhase_ripple_ok_eq_powerOK hd hprep]
        exact hpa
      simp [hprep, hhead]
      simpa using hoka

/-- Concrete slope predicate is downward closed on positive candidates. -/
theorem passSlopeRowsOK_down {u K : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} (hd : 0 < d) :
    ∀ a c : ℕ, 0 < a → a ≤ c →
      passSlopeRowsOK u K rows b r d c = true →
      passSlopeRowsOK u K rows b r d a = true := by
  intro a c ha hac hc
  unfold passSlopeRowsOK at hc ⊢
  rw [all_range_eq_true_iff] at hc ⊢
  intro p hp
  have hpc := hc p hp
  cases hprep : preparePassPhase u K p (rowAt rows p) b r d with
  | none => simp [hprep] at hpc
  | some pp =>
      have hok : pp.slope.ok 0
          (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
          ((c : ℤ) * (c : ℤ)) = true := by
        simpa [hprep] using hpc
      have hpw : powerOK b r d 0
          (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
          ((c : ℤ) * (c : ℤ))
          (weighted (u : ℤ) (-((u : ℤ) * (K : ℤ)) - (p : ℤ))
            (rowAt rows p)) = true := by
        rwa [preparePassPhase_slope_ok_eq_powerOK hd hprep] at hok
      have ha0 : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hale : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
      have hsq0 : (0 : ℤ) < (a : ℤ) * (a : ℤ) := by nlinarith
      have hsle : (a : ℤ) * (a : ℤ) ≤ (c : ℤ) * (c : ℤ) := by nlinarith
      have hpowa := powerOK_den_mono hpw hsq0 hsle
      have hoka : pp.slope.ok 0
          (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
          ((a : ℤ) * (a : ℤ)) = true := by
        rw [preparePassPhase_slope_ok_eq_powerOK hd hprep]
        exact hpowa
      simpa [hprep] using hoka

/-- Concrete stopband predicate is downward closed on positive candidates. -/
theorem stopQRowsOK_down {u : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} (hd : 0 < d) :
    ∀ a c : ℕ, 0 < a → a ≤ c →
      stopQRowsOK u rows b r d c = true →
      stopQRowsOK u rows b r d a = true := by
  intro a c ha hac hc
  unfold stopQRowsOK at hc ⊢
  rw [all_range_eq_true_iff] at hc ⊢
  intro p hp
  have hpc := hc p hp
  cases hprep : prepareStopPhase (rowAt rows p) b r d with
  | none => simp [hprep] at hpc
  | some pp =>
      have hok : pp.ok 0
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((c : ℤ) * (c : ℤ)) = true := by
        simpa [hprep] using hpc
      have hprepP : preparePower b r d (rowAt rows p) = some pp := hprep
      have hpw : powerOK b r d 0
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((c : ℤ) * (c : ℤ)) (rowAt rows p) = true := by
        rwa [preparePower_ok_eq_powerOK hd hprepP] at hok
      have ha0 : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
      have hale : (a : ℤ) ≤ (c : ℤ) := by exact_mod_cast hac
      have hsq0 : (0 : ℤ) < (a : ℤ) * (a : ℤ) := by nlinarith
      have hsle : (a : ℤ) * (a : ℤ) ≤ (c : ℤ) * (c : ℤ) := by nlinarith
      have hpowa := powerOK_den_mono hpw hsq0 hsle
      have hoka : pp.ok 0
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((a : ℤ) * (a : ℤ)) = true := by
        rw [preparePower_ok_eq_powerOK hd hprepP]
        exact hpowa
      simpa [hprep] using hoka

/-- Extract the per-phase prepared ripple check and the DC/length invariant
    from a successful concrete ripple predicate. -/
theorem passRippleRowsOK_phase {u K : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} {ripple : ℕ} {p : ℕ} (hp : p < u)
    (h : passRippleRowsOK u K rows b r d ripple = true) :
    ∃ pp : PreparedPassPhase,
      preparePassPhase u K p (rowAt rows p) b r d = some pp ∧
      (rowAt rows p).length = 2 * K + 1 ∧
      (rowAt rows p).sum = (1073741824 : ℤ) ∧
      pp.ripple.ok
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((1073741824 : ℤ) * (1073741824 : ℤ)) (ripple : ℤ) = true := by
  unfold passRippleRowsOK at h
  rw [all_range_eq_true_iff] at h
  have hp' := h p hp
  dsimp only at hp'
  rw [Bool.and_eq_true] at hp'
  obtain ⟨hhead, hbody⟩ := hp'
  rw [decide_eq_true_eq] at hhead
  cases hprep : preparePassPhase u K p (rowAt rows p) b r d with
  | none => simp [hprep] at hbody
  | some pp =>
      exact ⟨pp, rfl, hhead.1, hhead.2,
        by simpa [hprep] using hbody⟩

/-- Extract the per-phase prepared slope check from a successful concrete
    slope predicate. -/
theorem passSlopeRowsOK_phase {u K : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} {slope : ℕ} {p : ℕ} (hp : p < u)
    (h : passSlopeRowsOK u K rows b r d slope = true) :
    ∃ pp : PreparedPassPhase,
      preparePassPhase u K p (rowAt rows p) b r d = some pp ∧
      pp.slope.ok 0
        (((u : ℤ) * (1073741824 : ℤ)) * ((u : ℤ) * (1073741824 : ℤ)))
        ((slope : ℤ) * (slope : ℤ)) = true := by
  unfold passSlopeRowsOK at h
  rw [all_range_eq_true_iff] at h
  have hp' := h p hp
  cases hprep : preparePassPhase u K p (rowAt rows p) b r d with
  | none => simp [hprep] at hp'
  | some pp =>
      exact ⟨pp, rfl, by simpa [hprep] using hp'⟩

/-- Extract the per-phase prepared stopband check from a successful concrete
    stop predicate. -/
theorem stopQRowsOK_phase {u : ℕ} {rows : List (List ℤ)}
    {b r d : ℤ} {q : ℕ} {p : ℕ} (hp : p < u)
    (h : stopQRowsOK u rows b r d q = true) :
    ∃ pp : PreparedPower,
      prepareStopPhase (rowAt rows p) b r d = some pp ∧
      pp.ok 0
        ((1073741824 : ℤ) * (1073741824 : ℤ))
        ((q : ℤ) * (q : ℤ)) = true := by
  unfold stopQRowsOK at h
  rw [all_range_eq_true_iff] at h
  have hp' := h p hp
  cases hprep : prepareStopPhase (rowAt rows p) b r d with
  | none => simp [hprep] at hp'
  | some pp =>
      exact ⟨pp, rfl, by simpa [hprep] using hp'⟩

/-- Instantiated `certify_with_mode` correctness on the concrete row
    predicates: the returned ripple/slope/stop thresholds pass the per-phase
    prepared checks and the stored numerator is exactly `error_bound_num`. -/
theorem certifyWithModeRows_spec
    {u K : ℕ} {rows : List (List ℤ)}
    {passB passR passD stopB stopR stopD : ℤ}
    (hdPass : 0 < passD) (hdStop : 0 < stopD)
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : ℕ}
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat)
    {res : CoreResult}
    (hres : certifyWithModeCore
      (passRippleRowsOK u K rows passB passR passD)
      (passSlopeRowsOK u K rows passB passR passD)
      rippleLo rippleInit slopeLo slopeInit passN
      (some (stopQRowsOK u rows stopB stopR stopD)) stopInit = some res) :
    passRippleRowsOK u K rows passB passR passD res.ripple = true ∧
    1 ≤ res.ripple ∧ res.ripple ≤ maxGainDenNat ∧
    passSlopeRowsOK u K rows passB passR passD res.slope = true ∧
    1 ≤ res.slope ∧ res.slope ≤ maxGainDenNat ∧
    errorBoundNum passN res.slope = some res.errNum ∧
    match res.stopQ with
    | none => False
    | some q => stopQRowsOK u rows stopB stopR stopD q = true ∧
        1 ≤ q ∧ q ≤ maxGainDenNat := by
  have hQdown : ∀ okq, some (stopQRowsOK u rows stopB stopR stopD) = some okq →
      ∀ a b, 0 < a → a ≤ b → okq b = true → okq a = true := by
    intro okq hk a b ha hab hb
    have hk' : stopQRowsOK u rows stopB stopR stopD = okq :=
      Option.some.inj hk
    rw [← hk'] at hb ⊢
    exact stopQRowsOK_down hdStop a b ha hab hb
  have hspec := certifyWithModeCore_spec
    (passRippleRowsOK u K rows passB passR passD)
    (passSlopeRowsOK u K rows passB passR passD)
    (passRippleRowsOK_down hdPass) (passSlopeRowsOK_down hdPass)
    rippleLo rippleInit slopeLo slopeInit passN stopInit hRLo hSLo
    (some (stopQRowsOK u rows stopB stopR stopD)) hQdown hres
  obtain ⟨hRok, hR1, hRM, _hRmax, hSok, hS1, hSM, _hSmax, hE, hstopPart⟩ := hspec
  refine ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, ?_⟩
  cases hstop : res.stopQ with
  | none =>
      rw [hstop] at hstopPart
      simp at hstopPart
  | some q =>
      rw [hstop] at hstopPart
      obtain ⟨okq, hokEq, hokq, hq1, hqM, _⟩ := hstopPart
      have hkeq : stopQRowsOK u rows stopB stopR stopD = okq :=
        Option.some.inj hokEq
      have hqok : stopQRowsOK u rows stopB stopR stopD q = true := by
        rw [hkeq]
        exact hokq
      exact ⟨hqok, hq1, hqM⟩

/-- Exact `none` branch for the concrete row predicates: because the
    maximization searches start from `1`, `minimumSlope n`, and `1`, failure is
    equivalent to a concrete row predicate failing at those lower bounds, plus
    the downstream `errorBoundNum` failure branch. -/
theorem certifyWithModeRows_none_iff
    {u K : ℕ} {rows : List (List ℤ)}
    {passB passR passD stopB stopR stopD : ℤ}
    (hdPass : 0 < passD) (hdStop : 0 < stopD)
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : ℕ}
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat) :
    certifyWithModeCore
      (passRippleRowsOK u K rows passB passR passD)
      (passSlopeRowsOK u K rows passB passR passD)
      rippleLo rippleInit slopeLo slopeInit passN
      (some (stopQRowsOK u rows stopB stopR stopD)) stopInit = none ↔
      (passRippleRowsOK u K rows passB passR passD (max rippleLo 1) = false) ∨
      (∃ ripple,
        maximizeFeasible (passRippleRowsOK u K rows passB passR passD)
          rippleLo rippleInit = some ripple ∧
        (passSlopeRowsOK u K rows passB passR passD (max slopeLo 1) = false ∨
         ∃ slope,
           maximizeFeasible (passSlopeRowsOK u K rows passB passR passD)
             slopeLo slopeInit = some slope ∧
           (errorBoundNum passN slope = none ∨
            ∃ e, errorBoundNum passN slope = some e ∧
              stopQRowsOK u rows stopB stopR stopD 1 = false))) := by
  have hQdown : ∀ okq, some (stopQRowsOK u rows stopB stopR stopD) = some okq →
      ∀ a b, 0 < a → a ≤ b → okq b = true → okq a = true := by
    intro okq hk a b ha hab hb
    have hk' : stopQRowsOK u rows stopB stopR stopD = okq := Option.some.inj hk
    rw [← hk'] at hb ⊢
    exact stopQRowsOK_down hdStop a b ha hab hb
  have hRnone :
      maximizeFeasible (passRippleRowsOK u K rows passB passR passD)
        rippleLo rippleInit = none ↔
      passRippleRowsOK u K rows passB passR passD (max rippleLo 1) = false :=
    maximizeFeasible_none_iff _ (passRippleRowsOK_down hdPass) hRLo
  have hSnone :
      maximizeFeasible (passSlopeRowsOK u K rows passB passR passD)
        slopeLo slopeInit = none ↔
      passSlopeRowsOK u K rows passB passR passD (max slopeLo 1) = false :=
    maximizeFeasible_none_iff _ (passSlopeRowsOK_down hdPass) hSLo
  have hQnone :
      maximizeFeasible (stopQRowsOK u rows stopB stopR stopD) 1 stopInit = none ↔
      stopQRowsOK u rows stopB stopR stopD 1 = false := by
    have h := maximizeFeasible_none_iff (lo := 1) (initial := stopInit)
      (stopQRowsOK u rows stopB stopR stopD)
      (stopQRowsOK_down hdStop) (by norm_num [maxGainDenNat])
    simpa using h
  rw [certifyWithModeCore_none_iff]
  simp only [hRnone, hSnone]
  constructor
  · rintro (h | ⟨r, hR, hS⟩ | ⟨r, s, hR, hS, hE⟩ |
      ⟨r, s, e, okq, hR, hS, hE, hStop, hQ⟩)
    · exact Or.inl h
    · exact Or.inr ⟨r, hR, Or.inl hS⟩
    · exact Or.inr ⟨r, hR, Or.inr ⟨s, hS, Or.inl hE⟩⟩
    · have hk : stopQRowsOK u rows stopB stopR stopD = okq :=
        Option.some.inj hStop
      have hfalse : stopQRowsOK u rows stopB stopR stopD 1 = false := by
        apply hQnone.mp
        rw [hk]
        exact hQ
      exact Or.inr ⟨r, hR, Or.inr ⟨s, hS, Or.inr ⟨e, hE, hfalse⟩⟩⟩
  · rintro (h | ⟨r, hR, hS⟩)
    · exact Or.inl h
    · rcases hS with hSlope | ⟨s, hS, hRest⟩
      · exact Or.inr (Or.inl ⟨r, hR, hSlope⟩)
      · rcases hRest with hE | ⟨e, hE, hQ⟩
        · exact Or.inr (Or.inr (Or.inl ⟨r, s, hR, hS, hE⟩))
        · refine Or.inr (Or.inr (Or.inr ?_))
          exact ⟨r, s, e, stopQRowsOK u rows stopB stopR stopD, hR, hS, hE,
            rfl, hQnone.mpr hQ⟩

/-- Full row-to-certificate theorem: instantiate `certify_with_mode` with the
    concrete per-phase `PreparedPower` predicates, and assume only quantized
    pass/stop rational bands plus the required stop frequency window.  Neither
    abstract `passOKG`/`stopOKG` nor separate prepared/pass-row hypotheses are
    needed. -/
theorem certifyWithModeRows_certificate
    {u K num den n r d stopN stopR stopD q : ℕ}
    {rows : List (List ℤ)} {δ : ℝ} {ω : ℝ}
    {rippleLo rippleInit slopeLo slopeInit passN stopInit : ℕ}
    {res : CoreResult}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hpassN : passN = n)
    (hδ : 0 ≤ δ)
    (hrows : rows.length = u)
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat)
    (hres : certifyWithModeCore
      (passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
      (passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
      rippleLo rippleInit slopeLo slopeInit passN
      (some (stopQRowsOK u rows
        ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
      stopInit = some res)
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
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by have := hcover.1; omega
  have hqiff2 := (quantizeStopFloor_eq_some_iff hv).mp hqStop
  have hn0s : 0 < stopN := by omega
  have hnlts : stopN < bandHalfNat := hqiff2.2.2
  have hn2s : 2 * stopN < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlts ⊢
    omega
  have hcover2 := stopPickRatio_cover hn0s hn2s hpickStop
  have hdStop : 0 < ((stopD : ℤ)) := by have := hcover2.1; omega
  have hspec := certifyWithModeRows_spec hdPass hdStop hRLo hSLo hres
  obtain ⟨hRok, _hR1, _hRM, hSok, _hS1, _hSM, _hE, hstopPart⟩ := hspec
  have hstopQ : stopQRowsOK u rows
      ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) q = true := by
    rw [hstopRes] at hstopPart
    exact hstopPart.1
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
  have hprepStop : ∀ p < u, ∃ pp : PreparedPower,
      prepareStopPhase (rowAt rows p)
          ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) = some pp ∧
      pp.ok 0
          ((1073741824 : ℤ) * (1073741824 : ℤ))
          ((q : ℤ) * (q : ℤ)) = true := by
    intro p hp
    exact stopQRowsOK_phase hp hstopQ
  exact certifyWithModeCore_certificate
    (okRipple := passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    (okSlope := passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
    (okStop := some (stopQRowsOK u rows
      ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
    (res := res)
    hu hv hq hpick hpassN hδ hrows
    (passRippleRowsOK_down hdPass) (passSlopeRowsOK_down hdPass)
    hRLo hSLo
    (by
      intro okq hk a b ha hab hb
      have hk' : stopQRowsOK u rows
          ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) = okq :=
        Option.some.inj hk
      rw [← hk'] at hb ⊢
      exact stopQRowsOK_down hdStop a b ha hab hb)
    hres ht hlen hsum hprep hqStop hpickStop hstopRes hprepStop hreq hpi

end Fir
