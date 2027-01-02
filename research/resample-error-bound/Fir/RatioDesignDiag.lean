module

public import Fir.RatioDesign

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`DesignSpec::diagnose_verified` 与 `DesignSpec::min_verified_half_len` 的 Lean
模型及其与 `design_verified` 的闭环。

* `verifySpecModel` / `VerificationResultModel` 镜像 `Resampler::verify_spec`
  返回的 `Option<ContinuousCertificate>` 与 `Option<SpecCheck>`，并把
  `accepted()` 精确等价到 `DesignVerifiedAcceptModel`。
* `VerifiedAttemptModel` / `diagnoseAttemptsModel` / `diagnoseVerifiedModel`
  镜像 `VerifiedAttempt`、去重候选上的逐档位诊断与 `VerifiedDiagnosis::accepted`；
  证明诊断成功当且仅当 `designVerifiedModel` 返回某个档位，且成功档位在诊断
  列表中确实有一条被验收的记录。
* `designToPruneSpec` 把 `DesignSpecModel` 的 binary64 频带/容差转成
  `PruneSpec`，`minVerifiedHalfCoverModel` 在 `1..=128` 上按 Rust 循环顺序执行
  `phasesCanMeetSpecModel` 剪枝再执行 `verifySpecModel` 验收；证明成功候选的
  首个性、无解刻画、剪枝可靠时等于无剪枝扫描，成功时把标准 `design_verified`
  的档位半长作为候选上界，并端到端推出完整覆盖驱动与真实频响界。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Lean mirror of Rust `SpecVerification` / the two verification fields of
    `VerifiedAttempt`: `certificate` is `None` when certificate generation
    fails, otherwise `check` is `Some (cert.check_spec spec)`. -/
structure VerificationResultModel where
  certificate : Option ContinuousCertificateModel
  check : Option SpecCheckModel

/-- `SpecVerification::accepted`: both fields are present and `check.all_ok`
    holds. -/
def VerificationResultModel.accepted (v : VerificationResultModel) : Bool :=
  match v.certificate, v.check with
  | some _, some c => c.allOk
  | _, _ => false

/-- Model of `Resampler::verify_spec` on the covering-mode continuous
    certificate path. -/
def verifySpecModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) (K : Nat) :
    VerificationResultModel :=
  match certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid with
  | none => { certificate := none, check := none }
  | some (n, stopN, res) =>
      let cert := certificateOfCore u down K n stopN (rowsOf K) res
      { certificate := some cert, check := some (checkSpecModel cert spec) }

/-- `verify_spec(...).accepted()` in the model is exactly the accepted branch
    used by `design_verified`. -/
theorem verifySpecModel_accepted_eq_true_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} :
    (verifySpecModel u down spec rowsOf grid K).accepted = true ↔
      DesignVerifiedAcceptModel u down spec rowsOf grid K := by
  unfold verifySpecModel
  cases h : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid with
  | none =>
      simp [VerificationResultModel.accepted, DesignVerifiedAcceptModel, h]
  | some triple =>
      rcases triple with ⟨n, stopN, res⟩
      simp only [h, VerificationResultModel.accepted]
      constructor
      · intro hacc
        exact ⟨n, stopN, res, h, hacc⟩
      · rintro ⟨n', stopN', res', h', hacc⟩
        rw [h] at h'
        simp only [Option.some.injEq, Prod.mk.injEq] at h'
        rcases h' with ⟨rfl, rfl, rfl⟩
        exact hacc

/-- Lean mirror of Rust `VerifiedAttempt`. -/
structure VerifiedAttemptModel where
  quality : QualityModel
  halfLen : Nat
  certificate : Option ContinuousCertificateModel
  check : Option SpecCheckModel

/-- `VerifiedAttempt::accepted`: certificate is `Some` and its check passes
    all five fields. -/
def VerifiedAttemptModel.accepted (a : VerifiedAttemptModel) : Bool :=
  match a.certificate, a.check with
  | some _, some c => c.allOk
  | _, _ => false

/-- Run `verifySpecModel` for one candidate `(halfLen, quality)`. -/
def attemptOfCandidate
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat)
    (x : Nat × QualityModel) : VerifiedAttemptModel :=
  let v := verifySpecModel u down spec rowsOf grid x.1
  { quality := x.2, halfLen := x.1,
    certificate := v.certificate, check := v.check }

/-- Attempts attached to the de-duplicated standard candidate list. -/
def diagnoseAttemptsModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) :
    List VerifiedAttemptModel :=
  (qualityCandidatesModel u down).map (attemptOfCandidate u down spec rowsOf grid)

/-- Lean mirror of Rust `VerifiedDiagnosis`: attempts in candidate order plus
    the any-accepted flag. -/
structure VerifiedDiagnosisModel where
  attempts : List VerifiedAttemptModel
  accepted : Bool

/-- Model of `DesignSpec::diagnose_verified`. -/
def diagnoseVerifiedModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) : VerifiedDiagnosisModel :=
  let attempts := diagnoseAttemptsModel u down spec rowsOf grid
  { attempts := attempts, accepted := attempts.any VerifiedAttemptModel.accepted }

/-- An attempt built for candidate `x` is accepted exactly when `x`'s half
    length satisfies the covering-mode acceptance model. -/
theorem attemptOfCandidate_accepted_eq_true_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat} {x : Nat × QualityModel} :
    (attemptOfCandidate u down spec rowsOf grid x).accepted = true ↔
      DesignVerifiedAcceptModel u down spec rowsOf grid x.1 := by
  have hred : (attemptOfCandidate u down spec rowsOf grid x).accepted =
      (verifySpecModel u down spec rowsOf grid x.1).accepted := rfl
  rw [hred]
  exact verifySpecModel_accepted_eq_true_iff

/-- Membership in the diagnostic attempt list is membership in the mapped
    candidate list. -/
theorem diagnoseAttemptsModel_mem_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    {a : VerifiedAttemptModel} :
    a ∈ diagnoseAttemptsModel u down spec rowsOf grid ↔
      ∃ x ∈ qualityCandidatesModel u down,
        attemptOfCandidate u down spec rowsOf grid x = a := by
  unfold diagnoseAttemptsModel
  exact List.mem_map

/-- Number of diagnostic attempts equals the number of de-duplicated standard
    candidates. -/
theorem diagnoseAttemptsModel_length
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) :
    (diagnoseAttemptsModel u down spec rowsOf grid).length =
      (qualityCandidatesModel u down).length := by
  unfold diagnoseAttemptsModel
  simp

private theorem candidateInsert_length_le_succ (base : Nat)
    (acc : List (Nat × QualityModel)) (q : QualityModel) :
    (candidateInsert base acc q).length ≤ acc.length + 1 := by
  unfold candidateInsert
  dsimp only
  by_cases h : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = true
  · simp only [h, ↓reduceIte]
    omega
  · have hf : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) = false := by
      cases hb : acc.any (fun y => decide (y.1 = qualityHalfModel base q)) <;> simp_all
    simp only [hf, Bool.false_eq_true, ↓reduceIte, List.length_append,
      List.length_singleton]
    omega

private theorem qualityCandidatesModel_length_le_four (u d : Nat) :
    (qualityCandidatesModel u d).length ≤ 4 := by
  unfold qualityCandidatesModel
  dsimp only
  have h1 : (candidateInsert (defaultHalfModel u d) [] .draft).length ≤ 1 := by
    simpa using candidateInsert_length_le_succ (defaultHalfModel u d) [] .draft
  have h2 : (candidateInsert (defaultHalfModel u d)
      (candidateInsert (defaultHalfModel u d) [] .draft) .standard).length ≤ 2 := by
    have := candidateInsert_length_le_succ (defaultHalfModel u d)
      (candidateInsert (defaultHalfModel u d) [] .draft) .standard
    omega
  have h3 : (candidateInsert (defaultHalfModel u d)
      (candidateInsert (defaultHalfModel u d)
        (candidateInsert (defaultHalfModel u d) [] .draft) .standard) .high).length ≤ 3 := by
    have := candidateInsert_length_le_succ (defaultHalfModel u d)
      (candidateInsert (defaultHalfModel u d)
        (candidateInsert (defaultHalfModel u d) [] .draft) .standard) .high
    omega
  have h4 := candidateInsert_length_le_succ (defaultHalfModel u d)
    (candidateInsert (defaultHalfModel u d)
      (candidateInsert (defaultHalfModel u d)
        (candidateInsert (defaultHalfModel u d) [] .draft) .standard) .high) .ultra
  omega

/-- The diagnostic list has at most the four standard qualities. -/
theorem diagnoseAttemptsModel_length_le_four
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) :
    (diagnoseAttemptsModel u down spec rowsOf grid).length ≤ 4 := by
  rw [diagnoseAttemptsModel_length]
  exact qualityCandidatesModel_length_le_four u down

/-- Ordering predicate for diagnostic attempts: nondecreasing half lengths. -/
def SortedAttemptsByHalf : List VerifiedAttemptModel → Prop
  | [] => True
  | [_] => True
  | a :: b :: rest => a.halfLen ≤ b.halfLen ∧ SortedAttemptsByHalf (b :: rest)

private theorem sortedAttemptsMap
    (f : Nat × QualityModel → VerifiedAttemptModel)
    (hf : ∀ x, (f x).halfLen = x.1)
    {l : List (Nat × QualityModel)} (hs : SortedByFirst l) :
    SortedAttemptsByHalf (l.map f) := by
  induction l with
  | nil => exact trivial
  | cons a rest ih =>
      cases rest with
      | nil => exact trivial
      | cons b rst =>
          have hle : (f a).halfLen ≤ (f b).halfLen := by
            rw [hf a, hf b]
            exact hs.1
          exact ⟨hle, ih hs.2⟩

/-- Diagnostic attempts are ordered by actual half length, matching
    `candidates.sort_by_key(|&(half, _)| half)`. -/
theorem diagnoseAttemptsModel_sorted
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) :
    SortedAttemptsByHalf (diagnoseAttemptsModel u down spec rowsOf grid) := by
  unfold diagnoseAttemptsModel
  exact sortedAttemptsMap (attemptOfCandidate u down spec rowsOf grid) (fun _ => rfl)
    (qualityCandidatesModel_sorted hu0 hd0)

/-- Every diagnostic attempt carries a half length in `1..=128` under the
    legal ratio domain. -/
theorem diagnoseAttemptsModel_bounds
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat} {a : VerifiedAttemptModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (ha : a ∈ diagnoseAttemptsModel u down spec rowsOf grid) :
    1 ≤ a.halfLen ∧ a.halfLen ≤ 128 := by
  rw [diagnoseAttemptsModel_mem_iff] at ha
  rcases ha with ⟨x, hx, hxa⟩
  subst hxa
  exact qualityCandidatesModel_bounds hu0 hd0 hx

/-- Every standard quality half length appears among the diagnostic attempts
    (duplicates on ties are represented by the kept lower quality). -/
theorem diagnoseAttemptsModel_covers_half
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) (q : QualityModel) :
    ∃ a ∈ diagnoseAttemptsModel u down spec rowsOf grid,
      a.halfLen = qualityHalfModel (defaultHalfModel u down) q := by
  obtain ⟨x, hx, hKx⟩ := qualityCandidatesModel_covers u down q
  refine ⟨attemptOfCandidate u down spec rowsOf grid x, ?_, ?_⟩
  · unfold diagnoseAttemptsModel
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  · exact hKx

private theorem list_any_map_accepted_iff
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) :
    ((qualityCandidatesModel u down).map
        (attemptOfCandidate u down spec rowsOf grid)).any
        VerifiedAttemptModel.accepted = true ↔
      ∃ x ∈ qualityCandidatesModel u down,
        DesignVerifiedAcceptModel u down spec rowsOf grid x.1 := by
  rw [List.any_map]
  constructor
  · intro h
    obtain ⟨x, hx, hacc⟩ := List.any_eq_true.mp h
    exact ⟨x, hx, (attemptOfCandidate_accepted_eq_true_iff).mp hacc⟩
  · rintro ⟨x, hx, hacc⟩
    exact List.any_eq_true.mpr
      ⟨x, hx, (attemptOfCandidate_accepted_eq_true_iff).mpr hacc⟩

/-- `diagnose_verified().accepted` is true exactly when some standard quality
    half length passes the covering-mode acceptance predicate. -/
theorem diagnoseVerifiedModel_accepted_eq_true_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (_hu0 : 0 < u) (_hd0 : 0 < down) :
    (diagnoseVerifiedModel u down spec rowsOf grid).accepted = true ↔
      ∃ q : QualityModel,
        DesignVerifiedAcceptModel u down spec rowsOf grid
          (qualityHalfModel (defaultHalfModel u down) q) := by
  unfold diagnoseVerifiedModel
  dsimp only
  unfold diagnoseAttemptsModel
  rw [list_any_map_accepted_iff]
  constructor
  · rintro ⟨x, hx, hacc⟩
    obtain ⟨_, hspec⟩ := qualityCandidatesModel_mem_spec hx
    refine ⟨x.2, ?_⟩
    rw [← hspec]
    exact hacc
  · rintro ⟨q, hq⟩
    obtain ⟨x, hx, hxK⟩ := qualityCandidatesModel_covers u down q
    refine ⟨x, hx, ?_⟩
    rw [hxK]
    exact hq

/-- `diagnose_verified` accepts exactly when `design_verified` returns some
    standard quality/half-length choice. -/
theorem diagnoseVerifiedModel_accepted_iff_designVerifiedModel_some
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) :
    (diagnoseVerifiedModel u down spec rowsOf grid).accepted = true ↔
      ∃ K q, designVerifiedModel u down spec rowsOf grid = some (K, q) := by
  rw [diagnoseVerifiedModel_accepted_eq_true_iff hu0 hd0]
  exact (designVerifiedModel_some_iff_exists (u := u) (down := down)
    (spec := spec) (rowsOf := rowsOf) (grid := grid) hu0 hd0).symm

/-- `diagnose_verified` accepts precisely when `design_verified` is not
    `NoCertifiedDesign`. -/
theorem diagnoseVerifiedModel_accepted_iff_designVerifiedModel_ne_none
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) :
    (diagnoseVerifiedModel u down spec rowsOf grid).accepted = true ↔
      designVerifiedModel u down spec rowsOf grid ≠ none := by
  rw [diagnoseVerifiedModel_accepted_iff_designVerifiedModel_some hu0 hd0]
  cases h : designVerifiedModel u down spec rowsOf grid with
  | none => simp
  | some x =>
      rcases x with ⟨K, q⟩
      simp

/-- An accepted diagnosis always exposes an accepted attempt in its list. -/
theorem diagnoseVerifiedModel_has_accepted_attempt
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (h : (diagnoseVerifiedModel u down spec rowsOf grid).accepted = true) :
    ∃ a ∈ (diagnoseVerifiedModel u down spec rowsOf grid).attempts,
      a.accepted = true := by
  unfold diagnoseVerifiedModel at h ⊢
  dsimp only at h ⊢
  exact List.any_eq_true.mp h

/-- A successful `design_verified` choice appears as an accepted diagnostic
    attempt with the same quality and half length. -/
theorem designVerifiedModel_some_imp_diagnose_attempt
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    ∃ a ∈ (diagnoseVerifiedModel u down spec rowsOf grid).attempts,
      a.halfLen = K ∧ a.quality = q ∧ a.accepted = true := by
  obtain ⟨_, hmem, _⟩ := designVerifiedModel_some_min hu0 hd0 hres
  rcases hmem with ⟨x, hx, hxK, hxq⟩
  have hxpair : x = (K, q) := Prod.ext hxK hxq
  rw [hxpair] at hx
  refine ⟨attemptOfCandidate u down spec rowsOf grid (K, q), ?_, rfl, rfl, ?_⟩
  · unfold diagnoseVerifiedModel diagnoseAttemptsModel
    dsimp only
    exact List.mem_map.mpr ⟨(K, q), hx, rfl⟩
  · exact (attemptOfCandidate_accepted_eq_true_iff).mpr
      (designVerifiedModel_some_accept hres)

/-- Boolean predicate used by the custom `min_verified_half_len` scan. -/
def coverAcceptModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) (K : Nat) : Bool :=
  @decide (DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (Classical.propDecidable _)

theorem coverAcceptModel_eq_true_iff
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) (K : Nat) :
    coverAcceptModel u down spec rowsOf grid K = true ↔
      DesignVerifiedAcceptModel u down spec rowsOf grid K := by
  unfold coverAcceptModel
  exact Iff.of_eq (@decide_eq_true_eq (DesignVerifiedAcceptModel u down spec rowsOf grid K)
    (Classical.propDecidable _))

/-- Convert the binary64 design spec to the rational-band `PruneSpec` used by
    `phases_can_meet_spec`; each binary64 band value `b` becomes
    `(b.scaled, 2^1074)`. -/
def designToPruneSpec (spec : DesignSpecModel) : PruneSpec :=
  { passNum := spec.passbandCycles.scaled
    passDen := f64BandDen
    rippleTol := spec.maxPassbandRipple
    complexTol := spec.maxPassbandComplexError
    stop := spec.stopband.map fun req =>
      { cyclesNum := req.cycles.scaled
        cyclesDen := f64BandDen
        gainTol := req.maxGain } }

/-- Exact Rust-loop order for `min_verified_half_len` on the covering
    certificate model: first `phases_can_meet_spec`, then `verify_spec`. -/
def minVerifiedHalfCoverModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) : Option Nat :=
  minVerifiedHalfModel
    (fun K => phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec))
    (coverAcceptModel u down spec rowsOf grid)

/-- Same scan without the pruning shortcut. -/
def minVerifiedHalfCoverUnprunedModel
    (u down : Nat) (spec : DesignSpecModel)
    (rowsOf : Nat → List (List ℤ)) (grid : Nat) : Option Nat :=
  minVerifiedHalfModel (fun _ => true) (coverAcceptModel u down spec rowsOf grid)

/-- Successful pruned scan: returned `K` is in `1..=128`, passes pruning, is
    accepted by the covering verification model with an explicit driver
    witness, and no smaller `j` in the window passes both pruning and
    acceptance. -/
theorem minVerifiedHalfCoverModel_some_spec
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat}
    (h : minVerifiedHalfCoverModel u down spec rowsOf grid = some K) :
    1 ≤ K ∧ K ≤ 128 ∧
      phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true ∧
      DesignVerifiedAcceptModel u down spec rowsOf grid K ∧
      (∃ n stopN : Nat, ∃ res : CoreResult,
        certifyWithModeCertificate .requestCovering u K
          spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf K) grid =
          some (n, stopN, res) ∧
        (checkSpecModel (certificateOfCore u down K n stopN (rowsOf K) res) spec).allOk = true) ∧
      ∀ j, 1 ≤ j → j < K →
        ¬ (phasesCanMeetSpecModel u j (rowsOf j) (designToPruneSpec spec) = true ∧
           DesignVerifiedAcceptModel u down spec rowsOf grid j) := by
  unfold minVerifiedHalfCoverModel minVerifiedHalfModel at h
  rw [halfSearchModel_some_iff] at h
  obtain ⟨h1, hlt, hprune, haccBool, hfirst⟩ := h
  have h2 : K ≤ 128 := by omega
  have hacc : DesignVerifiedAcceptModel u down spec rowsOf grid K :=
    (coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mp haccBool
  obtain ⟨n, stopN, res, hfull, hcheck⟩ := hacc
  have haccW : DesignVerifiedAcceptModel u down spec rowsOf grid K :=
    ⟨n, stopN, res, hfull, hcheck⟩
  refine ⟨h1, h2, hprune, haccW, ⟨n, stopN, res, hfull, hcheck⟩, ?_⟩
  intro j hj1 hjlt hjboth
  exact hfirst j hj1 (by omega)
    ⟨hjboth.1, (coverAcceptModel_eq_true_iff u down spec rowsOf grid j).mpr hjboth.2⟩

/-- Exact failure characterization of the pruned custom scan. -/
theorem minVerifiedHalfCoverModel_none_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat} :
    minVerifiedHalfCoverModel u down spec rowsOf grid = none ↔
      ∀ K, 1 ≤ K → K ≤ 128 →
        ¬ (phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true ∧
           DesignVerifiedAcceptModel u down spec rowsOf grid K) := by
  unfold minVerifiedHalfCoverModel minVerifiedHalfModel
  rw [halfSearchModel_none_iff]
  constructor
  · intro h K h1 h2 hboth
    exact h K h1 (by omega)
      ⟨hboth.1, (coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mpr hboth.2⟩
  · intro h K h1 hlt hboth
    have h2 : K ≤ 128 := by omega
    exact h K h1 h2
      ⟨hboth.1, (coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mp hboth.2⟩

/-- If every accepted `half_len` in `1..=128` also passes the pruning model,
    the pruned Rust-order scan equals the unpruned scan. -/
theorem minVerifiedHalfCoverModel_eq_unpruned_of_sound
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hsound : ∀ K, 1 ≤ K → K ≤ 128 →
      DesignVerifiedAcceptModel u down spec rowsOf grid K →
      phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true) :
    minVerifiedHalfCoverModel u down spec rowsOf grid =
      minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid := by
  unfold minVerifiedHalfCoverModel minVerifiedHalfCoverUnprunedModel
  apply minVerifiedHalfModel_eq_unpruned_of_sound
  intro K h1 h2 hacc
  exact hsound K h1 h2 ((coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mp hacc)

/-- Successful unpruned scan: returned `K` is the first `1..=128` accepted by
    the covering verification model. -/
theorem minVerifiedHalfCoverUnprunedModel_some_spec
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat}
    (h : minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid = some K) :
    1 ≤ K ∧ K ≤ 128 ∧
      DesignVerifiedAcceptModel u down spec rowsOf grid K ∧
      ∀ j, 1 ≤ j → j < K →
        ¬ DesignVerifiedAcceptModel u down spec rowsOf grid j := by
  unfold minVerifiedHalfCoverUnprunedModel minVerifiedHalfModel at h
  rw [halfSearchModel_some_iff] at h
  obtain ⟨h1, hlt, _, haccBool, hfirst⟩ := h
  have h2 : K ≤ 128 := by omega
  have hacc : DesignVerifiedAcceptModel u down spec rowsOf grid K :=
    (coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mp haccBool
  refine ⟨h1, h2, hacc, ?_⟩
  intro j hj1 hjlt hjacc
  exact hfirst j hj1 (by omega)
    ⟨rfl, (coverAcceptModel_eq_true_iff u down spec rowsOf grid j).mpr hjacc⟩

/-- Failure characterization of the unpruned scan. -/
theorem minVerifiedHalfCoverUnprunedModel_none_iff
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat} :
    minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid = none ↔
      ∀ K, 1 ≤ K → K ≤ 128 →
        ¬ DesignVerifiedAcceptModel u down spec rowsOf grid K := by
  unfold minVerifiedHalfCoverUnprunedModel minVerifiedHalfModel
  rw [halfSearchModel_none_iff]
  constructor
  · intro h K h1 h2 hacc
    exact h K h1 (by omega)
      ⟨rfl, (coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mpr hacc⟩
  · intro h K h1 hlt hboth
    have h2 : K ≤ 128 := by omega
    exact h K h1 h2
      ((coverAcceptModel_eq_true_iff u down spec rowsOf grid K).mp hboth.2)

/-- The unpruned minimum verified half length is no larger than the half length
    of any successful standard `design_verified` choice. -/
theorem minVerifiedHalfCoverUnprunedModel_some_le_designVerified_some
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    ∃ M, minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid = some M ∧
      1 ≤ M ∧ M ≤ 128 ∧ M ≤ K ∧
      DesignVerifiedAcceptModel u down spec rowsOf grid M := by
  have hKrange := designVerifiedModel_some_range hu0 hd0 hres
  have haccK := designVerifiedModel_some_accept hres
  cases hM : minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid with
  | none =>
      exact False.elim
        ((minVerifiedHalfCoverUnprunedModel_none_iff).mp hM K hKrange.1 hKrange.2 haccK)
  | some M =>
      have hMspec := minVerifiedHalfCoverUnprunedModel_some_spec hM
      obtain ⟨h1, h2, haccM, hfirstM⟩ := hMspec
      have hle : M ≤ K := by
        by_contra hnot
        have hKlt : K < M := by omega
        exact hfirstM K hKrange.1 hKlt haccK
      exact ⟨M, rfl, h1, h2, hle, haccM⟩

/-- Under pruning soundness, the exact Rust-order pruned scan also returns a
    candidate no larger than any successful standard `design_verified` half
    length, with both pruning and covering acceptance witnesses. -/
theorem minVerifiedHalfCoverModel_some_le_designVerified_some
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down)
    (hsound : ∀ K, 1 ≤ K → K ≤ 128 →
      DesignVerifiedAcceptModel u down spec rowsOf grid K →
      phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    ∃ M, minVerifiedHalfCoverModel u down spec rowsOf grid = some M ∧
      1 ≤ M ∧ M ≤ 128 ∧ M ≤ K ∧
      phasesCanMeetSpecModel u M (rowsOf M) (designToPruneSpec spec) = true ∧
      DesignVerifiedAcceptModel u down spec rowsOf grid M := by
  obtain ⟨M, hM, h1, h2, hle, haccM⟩ :=
    minVerifiedHalfCoverUnprunedModel_some_le_designVerified_some hu0 hd0 hres
  have heq := minVerifiedHalfCoverModel_eq_unpruned_of_sound
    (u := u) (down := down) (spec := spec) (rowsOf := rowsOf) (grid := grid) hsound
  refine ⟨M, ?_, h1, h2, hle, ?_, haccM⟩
  · rw [heq]
    exact hM
  · exact hsound M h1 h2 haccM

/-- End-to-end soundness of a successful pruned custom scan: on a legal
    binary64 design spec and phase-row generator, the returned half length has
    a full covering driver result, a certificate passing all five
    `checkSpecModel` comparisons, and the real passband/stopband response
    bounds for the actual row coefficients. -/
theorem minVerifiedHalfCoverModel_some_sound
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid M : Nat}
    (hu0 : 0 < u) (hrows : (rowsOf M).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hres : minVerifiedHalfCoverModel u down spec rowsOf grid = some M) :
    ∃ n stopN : Nat, ∃ res : CoreResult,
      certifyWithModeCertificate .requestCovering u M
        spec.passbandCycles.scaled f64BandDen spec.f64StopBand (rowsOf M) grid =
        some (n, stopN, res) ∧
      (checkSpecModel (certificateOfCore u down M n stopN (rowsOf M) res) spec).allOk = true ∧
      (∀ p < u, ∀ ω : ℝ,
        |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
        |‖H M (frac u p) (coeff (rowAt (rowsOf M) p)) ω‖ - 1| ≤
            spec.maxPassbandRipple.valueReal ∧
        (match spec.maxPassbandComplexError with
         | none => True
         | some limit =>
             ‖H M (frac u p) (coeff (rowAt (rowsOf M) p)) ω - 1‖ ≤ limit.valueReal)) ∧
      (∀ req, spec.stopband = some req → ∀ q', res.stopQ = some q' →
        ∀ p < u, ∀ ω : ℝ,
          2 * Real.pi * req.cycles.valueReal ≤ |ω| → |ω| ≤ Real.pi →
          ‖H M (frac u p) (coeff (rowAt (rowsOf M) p)) ω‖ ≤ req.maxGain.valueReal) := by
  obtain ⟨_, _, _, hacc, _, _⟩ :=
    minVerifiedHalfCoverModel_some_spec (u := u) (down := down) (spec := spec)
      (rowsOf := rowsOf) (grid := grid) (K := M) hres
  rcases hacc with ⟨n, stopN, res, hfull, hcheck⟩
  have hstopN := designVerifiedAcceptModel_stopN_le hbands hfull
  have hbounds := certificateOfDesignSpec_f64_requestCovering_sound
    (u := u) (down := down) (K := M) (spec := spec)
    (rows := rowsOf M) (grid := grid) (n := n) (stopN := stopN) (res := res)
    hu0 hrows hbands hstopN hfull hspec hcheck
  exact ⟨n, stopN, res, hfull, hcheck, hbounds⟩

end Fir
