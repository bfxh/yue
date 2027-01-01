module

public import Fir.RatioRows
public import Fir.RatioFloatThreshold

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

namespace Fir

/-- Requested stopband of the pruning predicate: rational band `cyclesNum/cyclesDen`
    and binary64 amplitude tolerance bits. -/
structure PruneStopRequest where
  cyclesNum : Nat
  cyclesDen : Nat
  gainTol : F64Bits
  deriving Repr, DecidableEq

/-- Inputs to Rust `phases_can_meet_spec`: passband rational frequency,
    binary64 ripple tolerance, optional binary64 complex-error tolerance and
    optional stopband request. -/
structure PruneSpec where
  passNum : Nat
  passDen : Nat
  rippleTol : F64Bits
  complexTol : Option F64Bits
  stop : Option PruneStopRequest
  deriving Repr, DecidableEq

/-- The binary64 tolerance fields of a `PruneSpec` are well-formed finite
    nonnegative bit patterns. -/
def PruneSpec.WellFormed (spec : PruneSpec) : Prop :=
  spec.rippleTol.WellFormed ∧
  (∀ b, spec.complexTol = some b → b.WellFormed) ∧
  (∀ st, spec.stop = some st → st.gainTol.WellFormed)

/-- Rust's center-symmetry row check `up == 1 && ∀ j ≤ half, coeffs[j] = coeffs[2*half-j]`
    on the first concrete coefficient row. -/
def symmetricRow (up half : Nat) (rows : List (List ℤ)) : Bool :=
  (up == 1) &&
    (List.range (half + 1)).all fun j =>
      decide ((rowAt rows 0).getD j 0 = (rowAt rows 0).getD (2 * half - j) 0)

/-- Per-phase trim checks of `phases_can_meet_spec`: DC row shape, prepared
    ripple test at `rReq`, optional prepared slope test at `sReq`, and optional
    stopband test at `stopP`. -/
def phasePruneOK (up half phase : Nat) (row : List ℤ) (b r d : ℤ)
    (rReq : Nat) (sReq : Option Nat) (stopP : Option (ℤ × ℤ × ℤ × Nat)) : Bool :=
  decide (row.length = 2 * half + 1 ∧ row.sum = gateH) &&
    match preparePassPhase up half phase row b r d with
    | none => false
    | some pp =>
      pp.ripple.ok (gateH * gateH) (gateH * gateH) (rReq : ℤ) &&
        (match sReq with
         | none => true
         | some s =>
           pp.slope.ok 0
             (((up : ℤ) * gateH) * ((up : ℤ) * gateH))
             ((s : ℤ) * s)) &&
        (match stopP with
         | none => true
         | some stop =>
           match prepareStopPhase row stop.1 stop.2.1 stop.2.2.1 with
           | none => false
           | some sp =>
             sp.ok 0 (gateH * gateH) ((stop.2.2.2 : ℤ) * (stop.2.2.2 : ℤ)))

/-- All-phase row loop of `phases_can_meet_spec` under already-resolved
    thresholds. -/
def pruneRowsOK (up half : Nat) (rows : List (List ℤ)) (b r d : ℤ)
    (rReq : Nat) (sReq : Option Nat) (stopP : Option (ℤ × ℤ × ℤ × Nat)) : Bool :=
  (List.range up).all fun phase =>
    phasePruneOK up half phase (rowAt rows phase) b r d rReq sReq stopP

/-- Resolve the optional stopband into its model thresholds. The outer `none`
    means a required subcomputation failed (pruning returns false); `some none`
    means there is no stopband request; `some (some ...)` carries
    `(stop_b, stop_r, stop_d, q_req)`. -/
def pruneStopSelect (spec : PruneSpec) : Option (Option (ℤ × ℤ × ℤ × Nat)) :=
  match spec.stop with
  | none => some none
  | some st =>
    match quantizeStopFloor st.cyclesNum st.cyclesDen with
    | none => none
    | some stopN =>
      match stopPickRatio stopN with
      | none => none
      | some pick =>
        match requiredStopDenF64Model st.gainTol with
        | none => none
        | some qReq =>
          some (some ((pick.1 : ℤ) - (pick.2 : ℤ), (pick.1 : ℤ),
            (pick.2 : ℤ), qReq))

/-- Computable model of Rust `phases_can_meet_spec`. All early-return guards
    and option branches mirror the source function; the final loop checks
    length, DC sum, prepared pass ripple/slope and optional stopband rows. -/
def phasesCanMeetSpecModel (up half : Nat) (rows : List (List ℤ))
    (spec : PruneSpec) : Bool :=
  if up = 0 ∨ half = 0 ∨ up > 2048 ∨ half > 128 ∨ rows.length ≠ up then
    false
  else
    match quantizePassCeil spec.passNum spec.passDen with
    | none => false
    | some passN =>
      match passPickRatio passN with
      | none => false
      | some pick =>
        let b : ℤ := (pick.2 : ℤ) - (pick.1 : ℤ)
        let r : ℤ := (pick.1 : ℤ)
        let d : ℤ := (pick.2 : ℤ)
        match requiredRippleDenF64Model spec.rippleTol with
        | none => false
        | some r0 =>
          let go (rReq : Nat) (sReq : Option Nat) : Bool :=
            match pruneStopSelect spec with
            | none => false
            | some stopP => pruneRowsOK up half rows b r d rReq sReq stopP
          match spec.complexTol with
          | none => go r0 none
          | some limit =>
            if symmetricRow up half rows then
              match requiredRippleDenF64Model limit with
              | none => false
              | some r2 => go (max r0 r2) none
            else
              match requiredSlopeF64Model passN limit with
              | none => false
              | some sReq => go r0 (some sReq)

/-- Feasibility of a design at `half`: there are integer certificate
    parameters passing the per-phase row predicates at the requested
    tolerances, and the frequency/gain requests are well-formed. -/
def PruneFeasible (up half : Nat) (rows : List (List ℤ))
    (spec : PruneSpec) : Prop :=
  0 < up ∧ 0 < half ∧ up ≤ 2048 ∧ half ≤ 128 ∧ rows.length = up ∧
  spec.WellFormed ∧ validBand spec.passNum spec.passDen ∧
  ∃ passN pr pd ripple slope,
    quantizePassCeil spec.passNum spec.passDen = some passN ∧
    passPickRatio passN = some (pr, pd) ∧
    RippleOK ripple spec.rippleTol.scaled (2 ^ 1074) ∧
    ripple ≤ maxGainDenNat ∧
    passRippleRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ) (pd : ℤ)
      ripple = true ∧
    (match spec.complexTol with
     | none => True
     | some limit =>
       if symmetricRow up half rows then
         RippleOK ripple limit.scaled (2 ^ 1074)
       else
         SlopeOK passN limit.scaled (2 ^ 1074) slope ∧
         slope ≤ maxGainDenNat ∧
         passSlopeRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ)
           (pd : ℤ) slope = true) ∧
    (match spec.stop with
     | none => True
     | some st =>
       validBand st.cyclesNum st.cyclesDen ∧
       ∃ q, StopOK q st.gainTol.scaled (2 ^ 1074) ∧ q ≤ maxGainDenNat ∧
         ∃ stopN sr sd,
           quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
           stopPickRatio stopN = some (sr, sd) ∧
           stopQRowsOK up rows ((sr : ℤ) - (sd : ℤ)) (sr : ℤ) (sd : ℤ) q = true)

end Fir

namespace Fir

private theorem prune_all_range_eq_true_iff {u : ℕ} {f : ℕ → Bool} :
    (List.range u).all f = true ↔ ∀ p < u, f p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact h p (List.mem_range.mpr hp)
  · intro h p hp
    exact h p (List.mem_range.mp hp)

private theorem phasePruneOK_of_rows
    {up half phase : ℕ} {rows : List (List ℤ)} {b r d : ℤ}
    {rReq : ℕ} {sReq : Option ℕ} {stopP : Option (ℤ × ℤ × ℤ × ℕ)}
    (hp : phase < up)
    (hrip : passRippleRowsOK up half rows b r d rReq = true)
    (hslp : ∀ s, sReq = some s →
      passSlopeRowsOK up half rows b r d s = true)
    (hstop : ∀ sb sr sd qr, stopP = some (sb, sr, sd, qr) →
      stopQRowsOK up rows sb sr sd qr = true) :
    phasePruneOK up half phase (rowAt rows phase) b r d rReq sReq stopP = true := by
  obtain ⟨pp, hprep, hlen, hsum, hripOK⟩ :=
    passRippleRowsOK_phase hp hrip
  have hdec : decide ((rowAt rows phase).length = 2 * half + 1 ∧
      (rowAt rows phase).sum = gateH) = true :=
    decide_eq_true_eq.mpr ⟨hlen, hsum⟩
  unfold phasePruneOK
  rw [hprep]
  dsimp only
  cases sReq with
  | none =>
      cases stopP with
      | none =>
          dsimp only
          simp only [gateH, hlen, hsum, Bool.and_eq_true, decide_eq_true_eq, hripOK,
            true_and, and_true]
      | some stop =>
          rcases stop with ⟨sb, sr, sd, qr⟩
          obtain ⟨sp, hprepS, hspOK⟩ :=
            stopQRowsOK_phase hp (hstop sb sr sd qr rfl)
          dsimp only
          rw [hprepS]
          simp only [gateH, hlen, hsum, Bool.and_eq_true, decide_eq_true_eq, hripOK, hspOK,
            true_and, and_true]
  | some s =>
      obtain ⟨pp2, hprep2, hslOK⟩ :=
        passSlopeRowsOK_phase hp (hslp s rfl)
      have hsame : pp2 = pp := by
        rw [hprep] at hprep2
        exact (Option.some.inj hprep2).symm
      subst hsame
      cases stopP with
      | none =>
          dsimp only
          simp only [gateH, hlen, hsum, Bool.and_eq_true, decide_eq_true_eq, hripOK, hslOK,
            true_and, and_true]
      | some stop =>
          rcases stop with ⟨sb, sr, sd, qr⟩
          obtain ⟨sp, hprepS, hspOK⟩ :=
            stopQRowsOK_phase hp (hstop sb sr sd qr rfl)
          dsimp only
          rw [hprepS]
          simp only [gateH, hlen, hsum, Bool.and_eq_true, decide_eq_true_eq, hripOK, hslOK,
            hspOK, true_and, and_true]

private theorem pruneRowsOK_of_rows
    {up half : ℕ} {rows : List (List ℤ)} {b r d : ℤ}
    {rReq : ℕ} {sReq : Option ℕ} {stopP : Option (ℤ × ℤ × ℤ × ℕ)}
    (hrip : passRippleRowsOK up half rows b r d rReq = true)
    (hslp : ∀ s, sReq = some s →
      passSlopeRowsOK up half rows b r d s = true)
    (hstop : ∀ sb sr sd qr, stopP = some (sb, sr, sd, qr) →
      stopQRowsOK up rows sb sr sd qr = true) :
    pruneRowsOK up half rows b r d rReq sReq stopP = true := by
  unfold pruneRowsOK
  rw [prune_all_range_eq_true_iff]
  intro phase hp
  exact phasePruneOK_of_rows hp hrip hslp hstop

private theorem slopeOKB_mono_to_SlopeOK {passN Ln Ld s S : ℕ}
    (hn : 0 < passN) (hle : s ≤ S) (h : SlopeOK passN Ln Ld s) :
    SlopeOK passN Ln Ld S := by
  rw [← slopeOKB_eq_true] at h ⊢
  exact slopeOKB_mono hn s S hle h

private theorem RippleOK_pos {r Ln Ld : ℕ} (hLd : 0 < Ld)
    (h : RippleOK r Ln Ld) : 0 < r := by
  by_contra h0
  have hr : r = 0 := by omega
  subst hr
  unfold RippleOK ratioLe at h
  simp only [Nat.mul_zero] at h
  omega

private theorem StopOK_pos {q Ln Ld : ℕ} (hLd : 0 < Ld)
    (h : StopOK q Ln Ld) : 0 < q := by
  by_contra h0
  have hq : q = 0 := by omega
  subst hq
  unfold StopOK ratioLe at h
  simp only [Nat.mul_zero] at h
  omega

private theorem SlopeOK_pos {passN Ln Ld s : ℕ}
    (h : SlopeOK passN Ln Ld s) : 0 < s := by
  obtain ⟨e, he, _⟩ := h
  by_contra h0
  have hs : s = 0 := by omega
  subst hs
  simp [errorBoundNum] at he

private theorem requiredRipple_model_le {b : F64Bits} {rReq ripple : ℕ}
    (hb : b.WellFormed)
    (hm : requiredRippleDenF64Model b = some rReq)
    (hOK : RippleOK ripple b.scaled (2 ^ 1074))
    (hmax : ripple ≤ maxGainDenNat) :
    rReq ≤ ripple ∧ 0 < rReq := by
  have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
  have hr1 : 1 ≤ ripple := by
    have := RippleOK_pos hLd hOK
    omega
  have hmaxOK : RippleOK maxGainDenNat b.scaled (2 ^ 1074) :=
    RippleOK_mono_up hr1 hmax hOK
  have hhi : rippleOKBF64 maxGainDenNat b = true :=
    (rippleOKBF64_eq_true_iff (r := maxGainDenNat)
      (b := b) (by norm_num [maxGainDenNat]) (le_refl _) hb).mpr hmaxOK
  obtain ⟨r0, hm0, hleast⟩ := requiredRippleDenF64Model_leastOK hb hhi
  have heq : r0 = rReq := by
    rw [hm0] at hm
    exact Option.some.inj hm
  have hle0 : r0 ≤ ripple := hleast.2 ripple hOK
  have hpos0 : 0 < r0 := RippleOK_pos hLd hleast.1
  exact ⟨by omega, by omega⟩

private theorem requiredSlope_model_le {passN : ℕ} {b : F64Bits}
    {sReq slope : ℕ} (hn : 0 < passN) (hb : b.WellFormed)
    (hm : requiredSlopeF64Model passN b = some sReq)
    (hOK : SlopeOK passN b.scaled (2 ^ 1074) slope)
    (hmax : slope ≤ maxGainDenNat) :
    sReq ≤ slope ∧ 0 < sReq := by
  have hmaxOK : SlopeOK passN b.scaled (2 ^ 1074) maxGainDenNat :=
    slopeOKB_mono_to_SlopeOK hn hmax hOK
  have hhi : slopeOKBF64 passN maxGainDenNat b = true :=
    (slopeOKBF64_eq_true_iff (passN := passN) (slope := maxGainDenNat)
      (b := b) hb).mpr hmaxOK
  obtain ⟨s0, hm0, hleast⟩ := requiredSlopeF64Model_leastOK hn hb hhi
  have heq : s0 = sReq := by
    rw [hm0] at hm
    exact Option.some.inj hm
  have hle0 : s0 ≤ slope := hleast.2 slope hOK
  have hpos0 : 0 < s0 := SlopeOK_pos hleast.1
  exact ⟨by omega, by omega⟩

private theorem requiredStop_model_le {b : F64Bits} {qReq q : ℕ}
    (hb : b.WellFormed)
    (hm : requiredStopDenF64Model b = some qReq)
    (hOK : StopOK q b.scaled (2 ^ 1074))
    (hmax : q ≤ maxGainDenNat) :
    qReq ≤ q ∧ 0 < qReq := by
  have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
  have hmaxOK : StopOK maxGainDenNat b.scaled (2 ^ 1074) :=
    StopOK_mono_up hmax hOK
  have hhi : stopOKBF64 maxGainDenNat b = true :=
    (stopOKBF64_eq_true_iff (q := maxGainDenNat) (b := b)
      (by norm_num [maxGainDenNat]) (le_refl _) hb).mpr hmaxOK
  obtain ⟨q0, hm0, hleast⟩ := requiredStopDenF64Model_leastOK hb hhi
  have heq : q0 = qReq := by
    rw [hm0] at hm
    exact Option.some.inj hm
  have hle0 : q0 ≤ q := hleast.2 q hOK
  have hpos0 : 0 < q0 := StopOK_pos hLd hleast.1
  exact ⟨by omega, by omega⟩

/-- Soundness of the pruning predicate: if any certificate parameters pass
    the concrete row predicates at a well-formed `PruneSpec`, then
    `phases_can_meet_spec` returns `true`. Contrapositively, returning `false`
    rules out every feasible certificate at this `half`. -/
theorem phasesCanMeetSpecModel_true_of_feasible
    {up half : ℕ} {rows : List (List ℤ)} {spec : PruneSpec}
    (h : PruneFeasible up half rows spec) :
    phasesCanMeetSpecModel up half rows spec = true := by
  rcases h with ⟨hup0, hhalf0, hupMax, hhalfMax, hrowsLen, hspecWell,
    hvPass, passN, pr, pd, ripple, slope, hq, hpick, hripTol, hripMax,
    hripRows, hcomplex, hstop⟩
  have hwellR : spec.rippleTol.WellFormed := hspecWell.1
  have hwellC : ∀ b, spec.complexTol = some b → b.WellFormed := hspecWell.2.1
  have hwellS : ∀ st, spec.stop = some st → st.gainTol.WellFormed := hspecWell.2.2
  let b : ℤ := (pd : ℤ) - (pr : ℤ)
  let r : ℤ := (pr : ℤ)
  let d : ℤ := (pd : ℤ)
  have hqiff := (quantizePassCeil_eq_some_iff hvPass).mp hq
  have hn0 : 0 < passN := hqiff.2.1
  have hn2 : 2 * passN < bandScaleNat := by
    have hnlt := hqiff.2.2
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hcover := passPickRatio_cover hn0 hn2 hpick
  have hd : 0 < d := by
    have hlt : pr < pd := hcover.2.2.2.1
    dsimp [d]
    omega
  have hLd : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
  -- Main ripple threshold model.
  have hripHi : rippleOKBF64 maxGainDenNat spec.rippleTol = true := by
    have hr1 : 1 ≤ ripple := by
      have := RippleOK_pos hLd hripTol
      omega
    have hmaxOK : RippleOK maxGainDenNat spec.rippleTol.scaled (2 ^ 1074) :=
      RippleOK_mono_up hr1 hripMax hripTol
    exact (rippleOKBF64_eq_true_iff (r := maxGainDenNat)
      (b := spec.rippleTol) (by norm_num [maxGainDenNat]) (le_refl _)
      hwellR).mpr hmaxOK
  obtain ⟨r0, hmR, hleastR⟩ := requiredRippleDenF64Model_leastOK hwellR hripHi
  have hr0le : r0 ≤ ripple := hleastR.2 ripple hripTol
  have hr0pos : 0 < r0 := RippleOK_pos hLd hleastR.1
  have hr0rows : passRippleRowsOK up half rows b r d r0 = true :=
    passRippleRowsOK_down hd r0 ripple hr0pos hr0le hripRows
  -- Resolve the optional stopband model.
  have stopSel : ∃ stopP, pruneStopSelect spec = some stopP ∧
      ∀ sb sr sd qr, stopP = some (sb, sr, sd, qr) →
        stopQRowsOK up rows sb sr sd qr = true := by
    cases hstopSpec : spec.stop with
    | none =>
        refine ⟨none, ?_, ?_⟩
        · unfold pruneStopSelect
          rw [hstopSpec]
        · intro sb sr sd qr hnone
          simp at hnone
    | some st =>
        rw [hstopSpec] at hstop
        obtain ⟨hvStop, q, hStopOK, hqMax, stopN, sr0, sd0,
          hqStop, hpickStop, hstopRows⟩ := hstop
        have hqStopiff := (quantizeStopFloor_eq_some_iff hvStop).mp hqStop
        have hstopN0 : 0 < stopN := by omega
        have hstopNlt := hqStopiff.2.2
        have hstopN2 : 2 * stopN < bandScaleNat := by
          dsimp [bandHalfNat, bandScaleNat] at hstopNlt ⊢
          omega
        have hstopCov := stopPickRatio_cover hstopN0 hstopN2 hpickStop
        have hdStop : 0 < (sd0 : ℤ) := by
          have hsd : 2 ≤ sd0 := hstopCov.1
          omega
        have hwellGain := hwellS st hstopSpec
        have hstopHi : stopOKBF64 maxGainDenNat st.gainTol = true := by
          have hmaxOK : StopOK maxGainDenNat st.gainTol.scaled (2 ^ 1074) :=
            StopOK_mono_up hqMax hStopOK
          exact (stopOKBF64_eq_true_iff (q := maxGainDenNat)
            (b := st.gainTol) (by norm_num [maxGainDenNat]) (le_refl _)
            hwellGain).mpr hmaxOK
        obtain ⟨qReq, hmStop, hleastStop⟩ :=
          requiredStopDenF64Model_leastOK hwellGain hstopHi
        have hqReqLe : qReq ≤ q := hleastStop.2 q hStopOK
        have hqReqPos : 0 < qReq := StopOK_pos hLd hleastStop.1
        have hqReqRows : stopQRowsOK up rows ((sr0 : ℤ) - (sd0 : ℤ))
            (sr0 : ℤ) (sd0 : ℤ) qReq = true :=
          stopQRowsOK_down hdStop qReq q hqReqPos hqReqLe hstopRows
        refine ⟨some ((sr0 : ℤ) - (sd0 : ℤ), (sr0 : ℤ), (sd0 : ℤ), qReq), ?_, ?_⟩
        · unfold pruneStopSelect
          rw [hstopSpec]
          simp only [hqStop, hpickStop, hmStop]
        · intro sb sr sd qr hsome
          simp only [Option.some.injEq, Prod.mk.injEq] at hsome
          rcases hsome with ⟨h1, h2, h3, h4⟩
          subst sb; subst sr; subst sd; subst qr
          exact hqReqRows
  obtain ⟨stopP, hstopModel, hstopRowsAny⟩ := stopSel
  -- Evaluate the model's top-level branches.
  unfold phasesCanMeetSpecModel
  have hguard : ¬ (up = 0 ∨ half = 0 ∨ up > 2048 ∨ half > 128 ∨
      rows.length ≠ up) := by omega
  rw [if_neg hguard]
  rw [hq]
  change (match passPickRatio passN with
    | none => false
    | some pick =>
      let b : ℤ := (pick.2 : ℤ) - (pick.1 : ℤ)
      let r : ℤ := (pick.1 : ℤ)
      let d : ℤ := (pick.2 : ℤ)
      match requiredRippleDenF64Model spec.rippleTol with
      | none => false
      | some r0 =>
        let go (rReq : Nat) (sReq : Option Nat) : Bool :=
          match pruneStopSelect spec with
          | none => false
          | some stopP => pruneRowsOK up half rows b r d rReq sReq stopP
        match spec.complexTol with
        | none => go r0 none
        | some limit =>
          if symmetricRow up half rows then
            match requiredRippleDenF64Model limit with
            | none => false
            | some r2 => go (max r0 r2) none
          else
            match requiredSlopeF64Model passN limit with
            | none => false
            | some sReq => go r0 (some sReq)) = true
  rw [hpick]
  split
  · rename_i x heq
    cases heq
  · rename_i x pick heq
    have hp := Option.some.inj heq
    cases hp
    rw [hmR]
    split
    · rename_i x heq
      cases heq
    · rename_i x r0' heq
      have hp := Option.some.inj heq
      cases hp
      rw [hstopModel]
      split
      · rename_i x heq
        cases heq
      · rename_i x heq
        have hx := Option.some.inj heq
        subst x
        split
        · rename_i hcNone
          change pruneRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ) (pd : ℤ)
            r0 none stopP = true
          exact pruneRowsOK_of_rows hr0rows (by intro s hs; simp at hs) hstopRowsAny
        · rename_i limit hcSome
          by_cases hsym : symmetricRow up half rows = true
          · rw [if_pos hsym]
            have hlimOK : RippleOK ripple limit.scaled (2 ^ 1074) := by
              have hc' := hcomplex
              simp only [hcSome, hsym, ↓reduceIte] at hc'
              exact hc'
            have hwellLim := hwellC limit hcSome
            have hlimHi : rippleOKBF64 maxGainDenNat limit = true := by
              have hr1 : 1 ≤ ripple := by
                have := RippleOK_pos hLd hlimOK
                omega
              have hmaxOK : RippleOK maxGainDenNat limit.scaled (2 ^ 1074) :=
                RippleOK_mono_up hr1 hripMax hlimOK
              exact (rippleOKBF64_eq_true_iff (r := maxGainDenNat)
                (b := limit) (by norm_num [maxGainDenNat]) (le_refl _)
                hwellLim).mpr hmaxOK
            obtain ⟨r2, hmR2, hleastR2⟩ :=
              requiredRippleDenF64Model_leastOK hwellLim hlimHi
            have hr2le : r2 ≤ ripple := hleastR2.2 ripple hlimOK
            have hr2pos : 0 < r2 := RippleOK_pos hLd hleastR2.1
            have hmaxRows : passRippleRowsOK up half rows ((pd : ℤ) - (pr : ℤ))
                (pr : ℤ) (pd : ℤ) (max r0 r2) = true :=
              passRippleRowsOK_down hd (max r0 r2) ripple (by omega)
                (max_le hr0le hr2le) hripRows
            rw [hmR2]
            split
            · rename_i x heq
              cases heq
            · rename_i x r2' heq
              have hp := Option.some.inj heq
              cases hp
              change pruneRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ)
                (pd : ℤ) (max r0 r2) none stopP = true
              exact pruneRowsOK_of_rows hmaxRows
                (by intro s hs; simp at hs) hstopRowsAny
          · rw [if_neg hsym]
            have hcomplex' : SlopeOK passN limit.scaled (2 ^ 1074) slope ∧
                slope ≤ maxGainDenNat ∧
                passSlopeRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ)
                  (pd : ℤ) slope = true := by
              have hc' := hcomplex
              simp only [hcSome, hsym, Bool.false_eq_true, ↓reduceIte] at hc'
              exact hc'
            obtain ⟨hSlopeOK, hslopeMax, hslpRows⟩ := hcomplex'
            have hwellLim := hwellC limit hcSome
            have hlimHi : slopeOKBF64 passN maxGainDenNat limit = true := by
              have hmaxOK : SlopeOK passN limit.scaled (2 ^ 1074) maxGainDenNat :=
                slopeOKB_mono_to_SlopeOK hn0 hslopeMax hSlopeOK
              exact (slopeOKBF64_eq_true_iff (passN := passN)
                (slope := maxGainDenNat) (b := limit) hwellLim).mpr hmaxOK
            obtain ⟨sReq, hmS, hleastS⟩ :=
              requiredSlopeF64Model_leastOK hn0 hwellLim hlimHi
            have hsReqLe : sReq ≤ slope := hleastS.2 slope hSlopeOK
            have hsReqPos : 0 < sReq := SlopeOK_pos hleastS.1
            have hsReqRows : passSlopeRowsOK up half rows ((pd : ℤ) - (pr : ℤ))
                (pr : ℤ) (pd : ℤ) sReq = true :=
              passSlopeRowsOK_down hd sReq slope hsReqPos hsReqLe hslpRows
            rw [hmS]
            split
            · rename_i x heq
              cases heq
            · rename_i x sReq' heq
              have hp := Option.some.inj heq
              cases hp
              change pruneRowsOK up half rows ((pd : ℤ) - (pr : ℤ)) (pr : ℤ)
                (pd : ℤ) r0 (some sReq) stopP = true
              exact pruneRowsOK_of_rows hr0rows (by
                intro s hs
                rw [Option.some.injEq] at hs
                subst hs
                exact hsReqRows) hstopRowsAny

/-- Contrapositive form: when the pruning predicate returns `false`, no
    feasible certificate at this `half` can satisfy the requested tolerances. -/
theorem phasesCanMeetSpecModel_false_imp_not_feasible
    {up half : ℕ} {rows : List (List ℤ)} {spec : PruneSpec}
    (hfalse : phasesCanMeetSpecModel up half rows spec = false) :
    ¬ PruneFeasible up half rows spec := by
  intro hfeas
  have htrue := phasesCanMeetSpecModel_true_of_feasible hfeas
  rw [hfalse] at htrue
  simp at htrue

end Fir
