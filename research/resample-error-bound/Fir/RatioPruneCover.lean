module

public import Fir.RatioDesignDiag

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
闭合剪枝谓词 `phasesCanMeetSpecModel` 与完整覆盖驱动 `checkSpecModel`
之间的缺口，并去掉 `min_verified_half_len` 相关定理中的可靠性假设
`hsound`。

* `designToPruneSpec` 保持 `DesignSpecModel.WellFormed` 的 tolerance 部分，
  且合法 binary64 频带转成 `validBand`。
* `pruneFeasible_of_designCheck` 从覆盖模式完整驱动成功、`checkSpecModel`
  的 `allOk = true` 以及合法行长度直接构造 `PruneFeasible`：无需经过旧的
  `certifyWithModeRowsEstimate` 桥梁。
* 因而任意 `DesignVerifiedAcceptModel` 的候选都自动通过剪枝谓词，使
  `minVerifiedHalfCoverModel` 与无剪枝扫描在合法输入上相等，并给出无解
  等价、标准 `design_verified` 成功时的候选上界，以及无解时标准设计无解。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- `designToPruneSpec` 保持容差字段的 well-formedness。 -/
theorem designToPruneSpec_wellFormed {spec : DesignSpecModel}
    (h : spec.WellFormed) :
    (designToPruneSpec spec).WellFormed := by
  unfold PruneSpec.WellFormed designToPruneSpec
  dsimp only
  refine ⟨h.2.1, h.2.2.1, ?_⟩
  intro st hst
  rcases Option.map_eq_some_iff.mp hst with ⟨req, hreq, rfl⟩
  exact (h.2.2.2 req hreq).2

/-- 合法 binary64 通带转成 `PruneSpec` 的合法有理通带。 -/
theorem designToPruneSpec_validPass {spec : DesignSpecModel}
    (h : spec.F64BandValid) :
    validBand (designToPruneSpec spec).passNum (designToPruneSpec spec).passDen :=
  bandPair_valid h.1

/-- 可选阻带分支成功时 `res.stopQ` 必为 `some`。 -/
private theorem optional_stopQ_some_of_some
    {u K n r d stopR stopD : Nat} {rows : List (List ℤ)}
    {passEnd stopStart : ℝ} {grid : Nat} {res : CoreResult}
    (hres : certifyWithModeRowsEstimateOptional u K n r d (some (stopR, stopD))
      rows passEnd stopStart grid = some res) :
    ∃ q, res.stopQ = some q := by
  dsimp only [certifyWithModeRowsEstimateOptional] at hres
  exact certifyWithModeCore_stopQ_some_of_some_ok hres

/-- 覆盖模式完整驱动成功所暴露的逐相位与逐阻带事实包。 -/
private theorem requestCovering_coreFacts
    {u K n stopN : Nat} {spec : DesignSpecModel}
    {rows : List (List ℤ)} {grid : Nat} {res : CoreResult}
    (hbands : spec.F64BandValid)
    (hfull : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand rows grid =
      some (n, stopN, res)) :
    ∃ r d : Nat, passPickRatio n = some (r, d) ∧
      (passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
          res.ripple = true ∧
        1 ≤ res.ripple ∧ res.ripple ≤ maxGainDenNat ∧
        passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
          res.slope = true ∧
        1 ≤ res.slope ∧ res.slope ≤ maxGainDenNat ∧
        errorBoundNum n res.slope = some res.errNum) ∧
      (spec.stopband = none → res.stopQ = none) ∧
      (∀ req, spec.stopband = some req →
        validBand req.cycles.scaled f64BandDen ∧
        ∃ q stopR stopD,
          quantizeStopFloor req.cycles.scaled f64BandDen = some stopN ∧
          stopPickRatio stopN = some (stopR, stopD) ∧
          res.stopQ = some q ∧ 1 ≤ q ∧ q ≤ maxGainDenNat ∧
          stopQRowsOK u rows ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ)
            (stopD : ℤ) q = true) := by
  obtain ⟨hq, r, d, hpick, hnone, hsome⟩ :=
    certifyWithModeCertificate_requestCovering_facts hfull
  have hvPass : validBand spec.passbandCycles.scaled f64BandDen :=
    bandPair_valid hbands.1
  have hqiff := (quantizePassCeil_eq_some_iff hvPass).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hcover := passPickRatio_cover hn0
    (by dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢; omega) hpick
  have hdPass : 0 < ((d : ℤ)) := by
    have := hcover.2.2.1
    omega
  refine ⟨r, d, hpick, ?_⟩
  cases hsr : spec.stopband with
  | none =>
      have hsb : spec.f64StopBand = none := by
        simp [DesignSpecModel.f64StopBand, hsr]
      rcases hnone hsb with ⟨_hzero, hresOpt⟩
      have hcore := certifyWithModeRowsEstimateOptional_facts hdPass hnlt
        (by intro sr sd h; simp [hsb] at h) hresOpt
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, _h9⟩ := hcore
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ?_, ?_⟩
      · intro _; exact h8 rfl
      · intro req hreq
        cases hreq
  | some req =>
      have hsb : spec.f64StopBand = some (req.cycles.scaled, f64BandDen) := by
        simp [DesignSpecModel.f64StopBand, hsr, F64Bits.bandPair]
      rcases hsome req.cycles.scaled f64BandDen hsb with
        ⟨stopR, stopD, hqStop, hpickStop, hresOpt⟩
      have hvStop : validBand req.cycles.scaled f64BandDen :=
        bandPair_valid (hbands.2 req hsr)
      have hqStopIff := (quantizeStopFloor_eq_some_iff hvStop).mp hqStop
      have hstopCover := stopPickRatio_cover hqStopIff.2.1
        (by dsimp [bandHalfNat, bandScaleNat] at hqStopIff ⊢; omega) hpickStop
      have hstopDpos : 0 < ((stopD : ℤ)) := by
        have := hstopCover.2.1
        omega
      have hcore := certifyWithModeRowsEstimateOptional_facts hdPass hnlt
        (by
          intro sr sd h
          simp only [Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          exact hstopDpos) hresOpt
      obtain ⟨h1, h2, h3, h4, h5, h6, h7, _h8, h9⟩ := hcore
      have hqSome := optional_stopQ_some_of_some (stopR := stopR) (stopD := stopD) hresOpt
      refine ⟨⟨h1, h2, h3, h4, h5, h6, h7⟩, ?_, ?_⟩
      · intro hnoneSt
        cases hnoneSt
      · intro req' hreq'
        injection hreq' with hreqEq
        subst hreqEq
        refine ⟨hvStop, ?_⟩
        rcases hqSome with ⟨q, hqEq⟩
        have hqAll := h9 stopR stopD rfl q hqEq
        exact ⟨q, stopR, stopD, hqStop, hpickStop, hqEq,
          hqAll.2.1, hqAll.2.2, hqAll.1⟩

/-- 从 `checkSpecModel` 的通过事实中提取纹波与复误差两份不变量。 -/
private theorem checkSpec_ripple_complex
    {u down K n stopN : Nat} {spec : DesignSpecModel}
    {rows : List (List ℤ)} {res : CoreResult}
    (hspec : spec.WellFormed)
    (hcertWF : (certificateOfCore u down K n stopN rows res).WellFormed)
    (hcheck : (checkSpecModel (certificateOfCore u down K n stopN rows res) spec).allOk = true)
    (hErr : errorBoundNum n res.slope = some res.errNum) :
    RippleOK res.ripple (designToPruneSpec spec).rippleTol.scaled (2 ^ 1074) ∧
    (match (designToPruneSpec spec).complexTol with
     | none => True
     | some limit =>
         if symmetricRow u K rows then
           RippleOK res.ripple limit.scaled (2 ^ 1074)
         else
           SlopeOK n limit.scaled (2 ^ 1074) res.slope) := by
  have hfields := (checkSpecModel_allOk_eq_true_iff hcertWF hspec).mp hcheck
  obtain ⟨_hpassIneq, hripIneq, hcompIneq, _hstopCovIneq, _hstopAmpIneq⟩ := hfields
  refine ⟨?_, ?_⟩
  · have h := hripIneq
    simp only [certificateOfCore] at h
    simpa [RippleOK, ratioLe, designToPruneSpec] using h
  · cases hlim : spec.maxPassbandComplexError with
    | none =>
        simp [designToPruneSpec, hlim]
    | some limit =>
        have hineq := hcompIneq
        simp only [hlim] at hineq
        by_cases hsym : symmetricRow u K rows = true
        · have hineqSym : 1 * 2 ^ 1074 ≤ limit.scaled * (2 * res.ripple - 1) := by
            simpa [certificateOfCore, hsym] using hineq
          have hRipLimit : RippleOK res.ripple limit.scaled (2 ^ 1074) := by
            simpa [RippleOK, ratioLe] using hineqSym
          simp [designToPruneSpec, hlim, hsym, hRipLimit]
        · have hsymF : symmetricRow u K rows = false := by
            cases h : symmetricRow u K rows <;> simp_all
          have hineqAsym : res.errNum * 2 ^ 1074 ≤ limit.scaled * errorScaleNat := by
            simpa [certificateOfCore, hsymF] using hineq
          have hSlopeLimit : SlopeOK n limit.scaled (2 ^ 1074) res.slope := by
            refine ⟨res.errNum, hErr, ?_⟩
            simpa [ratioLe] using hineqAsym
          simp [designToPruneSpec, hlim, hsymF, hSlopeLimit]

/-- 覆盖模式完整驱动成功且 `checkSpecModel` 通过，则 `designToPruneSpec`
    满足剪枝可行性 `PruneFeasible`。 -/
theorem pruneFeasible_of_designCheck
    {u down K n stopN : Nat} {spec : DesignSpecModel}
    {rows : List (List ℤ)} {grid : Nat} {res : CoreResult}
    (hu : 0 < u) (hK : 0 < K) (huMax : u ≤ 2048) (hKMax : K ≤ 128)
    (hrows : rows.length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hfull : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand rows grid =
      some (n, stopN, res))
    (hcheck : (checkSpecModel (certificateOfCore u down K n stopN rows res) spec).allOk = true) :
    PruneFeasible u K rows (designToPruneSpec spec) := by
  have hq := (certifyWithModeCertificate_requestCovering_facts hfull).1
  have hvPass : validBand spec.passbandCycles.scaled f64BandDen :=
    bandPair_valid hbands.1
  have hqiff := (quantizePassCeil_eq_some_iff hvPass).mp hq
  have hnlt : n < bandHalfNat := hqiff.2.2
  obtain ⟨r, d, hpick, hbase, hstopQnone, hstopBase⟩ :=
    requestCovering_coreFacts hbands hfull
  obtain ⟨hRok, hR1, hRM, hSok, hS1, hSM, hErr⟩ := hbase
  have hnle : n ≤ 2 ^ 32 - 1 := by
    have hlt : n < 2048 := by simpa [bandHalfNat] using hnlt
    omega
  have hstopNle : stopN ≤ 2 ^ 32 - 1 :=
    designVerifiedAcceptModel_stopN_le (K := K) (rowsOf := fun _ => rows) hbands hfull
  have hem : res.errNum ≤ errorScaleNat := by
    have hpos : 0 < res.slope := hS1
    have hiff := (errorBoundNum_eq_some_iff hpos).mp hErr
    omega
  have hQbound : ∀ q, res.stopQ = some q → 1 ≤ q ∧ q ≤ maxGainDenNat := by
    intro q hqEq
    cases hsr : spec.stopband with
    | none =>
        rw [hstopQnone hsr] at hqEq
        simp at hqEq
    | some req =>
        obtain ⟨_, q0, stopR, stopD, hqStop, hpickStop, hsq, hq1, hqM, hrowsOK⟩ :=
          hstopBase req hsr
        rw [hsq] at hqEq
        have hqq : q0 = q := Option.some.inj hqEq
        subst hqq
        exact ⟨hq1, hqM⟩
  have hcertWF := certificateOfCore_wellFormed
    (u := u) (down := down) (K := K) (rows := rows)
    hnle hstopNle hR1 hRM hS1 hSM hem hQbound
  have hrc := checkSpec_ripple_complex hspec hcertWF hcheck hErr
  obtain ⟨hRipOK, hcomplex0⟩ := hrc
  have hcomplex :
      match (designToPruneSpec spec).complexTol with
      | none => True
      | some limit =>
          if symmetricRow u K rows then
            RippleOK res.ripple limit.scaled (2 ^ 1074)
          else
            SlopeOK n limit.scaled (2 ^ 1074) res.slope ∧
            res.slope ≤ maxGainDenNat ∧
            passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ)
              (d : ℤ) res.slope = true := by
    cases hlim : (designToPruneSpec spec).complexTol with
    | none =>
        simp [hlim]
    | some limit =>
        have h0 := hcomplex0
        rw [hlim] at h0
        by_cases hsym : symmetricRow u K rows = true
        · have h1 : RippleOK res.ripple limit.scaled (2 ^ 1074) := by
            simpa [hsym] using h0
          simp [hlim, hsym, h1]
        · have hsymF : symmetricRow u K rows = false := by
            cases h : symmetricRow u K rows <;> simp_all
          have hslope : SlopeOK n limit.scaled (2 ^ 1074) res.slope := by
            simpa [hsym] using h0
          simp [hlim, hsymF, hslope, hSM, hSok]
  have hfields := (checkSpecModel_allOk_eq_true_iff hcertWF hspec).mp hcheck
  obtain ⟨_hpassIneq, _hripIneq, _hcompIneq, _hstopCovIneq, hstopAmpIneq⟩ := hfields
  have hstop : match (designToPruneSpec spec).stop with
      | none => True
      | some st =>
          validBand st.cyclesNum st.cyclesDen ∧
          ∃ q, StopOK q st.gainTol.scaled (2 ^ 1074) ∧ q ≤ maxGainDenNat ∧
            ∃ stopN sr sd,
              quantizeStopFloor st.cyclesNum st.cyclesDen = some stopN ∧
              stopPickRatio stopN = some (sr, sd) ∧
              stopQRowsOK u rows ((sr : ℤ) - (sd : ℤ)) (sr : ℤ) (sd : ℤ) q = true := by
    cases hsr : spec.stopband with
    | none =>
        simp [designToPruneSpec, hsr]
    | some req =>
        have hst : (designToPruneSpec spec).stop =
            some { cyclesNum := req.cycles.scaled
                   cyclesDen := f64BandDen
                   gainTol := req.maxGain } := by
          simp [designToPruneSpec, hsr]
        rw [hst]
        obtain ⟨hv, q, stopR, stopD, hqStop, hpickStop, hqSome, hq1, hqM, hrowsOK⟩ :=
          hstopBase req hsr
        have hAmp := hstopAmpIneq
        have hAreduce : 1 * 2 ^ 1074 ≤ req.maxGain.scaled * q := by
          simpa [certificateOfCore, hqSome, hsr] using hAmp
        have hStopOK : StopOK q req.maxGain.scaled (2 ^ 1074) := by
          simpa [StopOK, ratioLe] using hAreduce
        refine ⟨hv, q, hStopOK, hqM, stopN, stopR, stopD, hqStop, hpickStop, ?_⟩
        exact hrowsOK
  refine ⟨hu, hK, huMax, hKMax, hrows,
    designToPruneSpec_wellFormed hspec, designToPruneSpec_validPass hbands,
    n, r, d, res.ripple, res.slope, hq, hpick, hRipOK, hRM, hRok,
    hcomplex, hstop⟩

/-- 任意通过覆盖验收的候选都自动通过 `phasesCanMeetSpecModel` 剪枝。 -/
theorem phasesCanMeetSpecModel_true_of_designAccept
    {u down K : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu : 0 < u) (hK0 : 0 < K) (huMax : u ≤ 2048) (hKMax : K ≤ 128)
    (hrows : (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hacc : DesignVerifiedAcceptModel u down spec rowsOf grid K) :
    phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true := by
  rcases hacc with ⟨n, stopN, res, hfull, hcheck⟩
  exact phasesCanMeetSpecModel_true_of_feasible
    (pruneFeasible_of_designCheck hu hK0 huMax hKMax hrows hbands hspec hfull hcheck)

/-- 在合法输入上，带剪枝的自定义最小验证半长扫描等于无剪枝扫描。 -/
theorem minVerifiedHalfCoverModel_eq_unpruned_of_legal
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hrows : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed) :
    minVerifiedHalfCoverModel u down spec rowsOf grid =
      minVerifiedHalfCoverUnprunedModel u down spec rowsOf grid := by
  apply minVerifiedHalfCoverModel_eq_unpruned_of_sound
  intro K h1 h2 hacc
  exact phasesCanMeetSpecModel_true_of_designAccept hu (by omega) huMax h2
    (hrows K h1 h2) hbands hspec hacc

/-- 在合法输入上，剪枝扫描无解当且仅当 `1..=128` 上没有任何候选通过验收。 -/
theorem minVerifiedHalfCoverModel_none_iff_unpruned_of_legal
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hrows : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed) :
    minVerifiedHalfCoverModel u down spec rowsOf grid = none ↔
      ∀ K, 1 ≤ K → K ≤ 128 →
        ¬ DesignVerifiedAcceptModel u down spec rowsOf grid K := by
  rw [minVerifiedHalfCoverModel_eq_unpruned_of_legal hu huMax hrows hbands hspec]
  exact minVerifiedHalfCoverUnprunedModel_none_iff

/-- 在合法输入上，标准 `design_verified` 成功时带剪枝的自定义最小验证半长
    扫描必成功且不超过标准结果的半长。 -/
theorem minVerifiedHalfCoverModel_some_le_designVerified_some_of_legal
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down) (huMax : u ≤ 2048)
    (hrows : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hres : designVerifiedModel u down spec rowsOf grid = some (K, q)) :
    ∃ M, minVerifiedHalfCoverModel u down spec rowsOf grid = some M ∧
      1 ≤ M ∧ M ≤ 128 ∧ M ≤ K ∧
      phasesCanMeetSpecModel u M (rowsOf M) (designToPruneSpec spec) = true ∧
      DesignVerifiedAcceptModel u down spec rowsOf grid M := by
  have hsound : ∀ K, 1 ≤ K → K ≤ 128 →
      DesignVerifiedAcceptModel u down spec rowsOf grid K →
      phasesCanMeetSpecModel u K (rowsOf K) (designToPruneSpec spec) = true := by
    intro K h1 h2 hacc
    exact phasesCanMeetSpecModel_true_of_designAccept hu0 (by omega) huMax h2
      (hrows K h1 h2) hbands hspec hacc
  exact minVerifiedHalfCoverModel_some_le_designVerified_some hu0 hd0 hsound hres

/-- 在合法输入上，剪枝扫描无解推出标准 `design_verified` 无解。 -/
theorem designVerifiedModel_none_of_minVerifiedHalfCoverModel_none
    {u down : Nat} {spec : DesignSpecModel}
    {rowsOf : Nat → List (List ℤ)} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) (huMax : u ≤ 2048)
    (hrows : ∀ K, 1 ≤ K → K ≤ 128 → (rowsOf K).length = u)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hmin : minVerifiedHalfCoverModel u down spec rowsOf grid = none) :
    designVerifiedModel u down spec rowsOf grid = none := by
  cases hdes : designVerifiedModel u down spec rowsOf grid with
  | none => rfl
  | some pair =>
      rcases pair with ⟨K, q⟩
      obtain ⟨M, hM, _h1, _h2, _hle, _hprune, _hacc⟩ :=
        minVerifiedHalfCoverModel_some_le_designVerified_some_of_legal
          hu0 hd0 huMax hrows hbands hspec hdes
      rw [hmin] at hM
      cases hM

end Fir
