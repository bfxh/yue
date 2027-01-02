module

public import Fir.RatioOptionalStop
public import Fir.RatioCertStruct

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
从 `ContinuousCertificate` 的完整字段模型回到真实频响语义。

本文件把 `checkSpecModel` 的五项交叉相乘不等式解释为 binary64 精确值
与有理证书界之间的实数不等式，并证明 `certifyWithModeRowsEstimateOptional`
成功生成的 `certificateOfCore` 在通过 `check_spec` 时确实推出：通带内
`|‖H‖-1|`、复误差及可选阻带幅度分别不超过规格的实数值界。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 合法非负有限 binary64 位模式代表的精确实数值。 -/
def F64Bits.valueReal (b : F64Bits) : ℝ :=
  (b.scaled : ℝ) / ((2 ^ 1074 : ℕ) : ℝ)

/-- 有理证书界的精确实数值。 -/
def RatBound.valueReal (r : RatBound) : ℝ :=
  (r.num : ℝ) / (r.den : ℝ)

theorem f64Bits_le_valueReal_iff {num den : ℕ} {b : F64Bits} (hden : 0 < den) :
    b.valueReal ≤ (num : ℝ) / (den : ℝ) ↔ b.scaled * den ≤ num * 2 ^ 1074 := by
  unfold F64Bits.valueReal
  have h2 : (0 : ℝ) < ((2 ^ 1074 : ℕ) : ℝ) := by positivity
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_div_iff₀ h2 hd]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem f64Bits_ge_valueReal_iff {num den : ℕ} {b : F64Bits} (hden : 0 < den) :
    (num : ℝ) / (den : ℝ) ≤ b.valueReal ↔ num * 2 ^ 1074 ≤ b.scaled * den := by
  unfold F64Bits.valueReal
  have h2 : (0 : ℝ) < ((2 ^ 1074 : ℕ) : ℝ) := by positivity
  have hd : (0 : ℝ) < (den : ℝ) := by exact_mod_cast hden
  rw [div_le_div_iff₀ hd h2]
  constructor
  · intro h
    exact_mod_cast h
  · intro h
    exact_mod_cast h

theorem ratBound_valueReal_le_f64_iff {r : RatBound} {b : F64Bits} (hr : 0 < r.den) :
    r.valueReal ≤ b.valueReal ↔ r.num * 2 ^ 1074 ≤ b.scaled * r.den := by
  unfold RatBound.valueReal
  exact f64Bits_ge_valueReal_iff (num := r.num) (den := r.den) hr

theorem f64Bits_le_valueReal_iff_rat {b : F64Bits} {r : RatBound} (hr : 0 < r.den) :
    b.valueReal ≤ r.valueReal ↔ b.scaled * r.den ≤ r.num * 2 ^ 1074 := by
  unfold RatBound.valueReal
  exact f64Bits_le_valueReal_iff (num := r.num) (den := r.den) hr

/-- `checkSpecModel` 五项全部通过时，用精确实数值写出的规格满足关系。 -/
theorem checkSpecModel_allOk_real_bounds
    {cert : ContinuousCertificateModel} {spec : DesignSpecModel}
    (hc : cert.WellFormed) (hs : spec.WellFormed)
    (hall : (checkSpecModel cert spec).allOk = true) :
    spec.passbandCycles.valueReal ≤ cert.passbandHigh.valueReal ∧
    cert.passbandRippleBound.valueReal ≤ spec.maxPassbandRipple.valueReal ∧
    (match spec.maxPassbandComplexError with
     | none => True
     | some limit => cert.passbandComplexErrorBound.valueReal ≤ limit.valueReal) ∧
    (match cert.stopband, spec.stopband with
     | none, none => True
     | some certified, some requested =>
         certified.lowCycles.valueReal ≤ requested.cycles.valueReal ∧
         certified.amplitudeBound.valueReal ≤ requested.maxGain.valueReal
     | _, _ => False) := by
  have hf := (checkSpecModel_allOk_eq_true_iff hc hs).mp hall
  obtain ⟨hpass, hrip, hcomp, hstopCov, hstopAmp⟩ := hf
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [f64Bits_le_valueReal_iff_rat hc.1.2.1]
    exact hpass
  · rw [ratBound_valueReal_le_f64_iff hc.2.1.2.1]
    exact hrip
  · cases hlim : spec.maxPassbandComplexError with
    | none => simp
    | some limit =>
        simp only [hlim] at hcomp ⊢
        rw [ratBound_valueReal_le_f64_iff hc.2.2.1.2.1]
        exact hcomp
  · cases hcst : cert.stopband with
    | none =>
        cases hsst : spec.stopband with
        | none => simp
        | some req =>
            have hbad := hstopCov
            simp [hcst, hsst] at hbad
    | some c =>
        cases hsst : spec.stopband with
        | none =>
            have hbad := hstopCov
            simp [hcst, hsst] at hbad
        | some req =>
            have hcov := hstopCov
            have hamp := hstopAmp
            simp only [hcst, hsst] at hcov hamp
            have hcw := hc.2.2.2.2 c hcst
            have hsw := hs.2.2.2 req hsst
            constructor
            · rw [ratBound_valueReal_le_f64_iff hcw.1.2.1]
              exact hcov
            · rw [ratBound_valueReal_le_f64_iff hcw.2.2.2.1]
              exact hamp

/-- `certificateOfCore` 的合法 `u32` 域：由核心结果参数界直接推出其字段
    全部满足 `RatBound.WellFormed`。 -/
theorem certificateOfCore_wellFormed
    {u down K n stopN : ℕ} {rows : List (List ℤ)} {res : CoreResult}
    (hn : n ≤ 2 ^ 32 - 1)
    (hstopN : stopN ≤ 2 ^ 32 - 1)
    (hr1 : 1 ≤ res.ripple) (hrM : res.ripple ≤ maxGainDenNat)
    (hs1 : 1 ≤ res.slope) (hsM : res.slope ≤ maxGainDenNat)
    (hem : res.errNum ≤ errorScaleNat)
    (hq : ∀ q, res.stopQ = some q → 1 ≤ q ∧ q ≤ maxGainDenNat) :
    (certificateOfCore u down K n stopN rows res).WellFormed := by
  have hMval : maxGainDenNat = 1_000_000_000 := rfl
  have hEval : errorScaleNat = 1_000_000_000 := rfl
  have hmax : maxGainDenNat ≤ 2 ^ 32 - 1 := by norm_num [maxGainDenNat]
  have hscale : errorScaleNat ≤ 2 ^ 32 - 1 := by norm_num [errorScaleNat]
  have hband : bandScaleNat ≤ 2 ^ 32 - 1 := by norm_num [bandScaleNat]
  have hrippleDen1 : 1 ≤ 2 * res.ripple - 1 := by omega
  have hM2 : 2 * res.ripple ≤ 2 * maxGainDenNat := Nat.mul_le_mul_left 2 hrM
  have hM2le : 2 * maxGainDenNat ≤ 2 ^ 32 - 1 := by norm_num [maxGainDenNat]
  have hrippleDenU : 2 * res.ripple - 1 ≤ 2 ^ 32 - 1 := by omega
  have hrippleWF : (⟨1, 2 * res.ripple - 1⟩ : RatBound).WellFormed :=
    ⟨by norm_num, hrippleDen1, hrippleDenU⟩
  have hslopeWF : (⟨1, res.slope⟩ : RatBound).WellFormed :=
    ⟨by norm_num, hs1, le_trans hsM hmax⟩
  have herrWF : (⟨res.errNum, errorScaleNat⟩ : RatBound).WellFormed :=
    ⟨le_trans hem hscale, by norm_num [errorScaleNat], hscale⟩
  unfold certificateOfCore ContinuousCertificateModel.WellFormed
  simp only
  refine ⟨⟨by omega, by norm_num [bandScaleNat], hband⟩, hrippleWF, ?_, hslopeWF, ?_⟩
  · by_cases hsym : symmetricRow u K rows = true
    · simp only [hsym, ↓reduceIte]
      exact hrippleWF
    · simp only [hsym, Bool.false_eq_true, ↓reduceIte]
      exact herrWF
  · intro st hst
    cases hresQ : res.stopQ with
    | none => simp [hresQ] at hst
    | some q =>
        simp only [hresQ, Option.some.injEq] at hst
        subst st
        obtain ⟨hq1, hqM⟩ := hq q hresQ
        simp only
        refine ⟨⟨by omega, by norm_num [bandScaleNat], hband⟩,
          ⟨by norm_num, by norm_num, by norm_num⟩, ?_⟩
        exact ⟨by norm_num, hq1, le_trans hqM hmax⟩

/-- The boolean centre-symmetry check used by the prune/certificate driver is
    equivalent to `up = 1` plus the analytic `SymmetricRow` predicate. -/
theorem symmetricRow_eq_true_iff (u K : ℕ) (rows : List (List ℤ)) :
    symmetricRow u K rows = true ↔ u = 1 ∧ SymmetricRow K (rowAt rows 0) := by
  unfold symmetricRow SymmetricRow
  rw [Bool.and_eq_true, beq_iff_eq]
  constructor
  · rintro ⟨hu, hall⟩
    refine ⟨hu, ?_⟩
    intro j hj
    have hmem : ∀ t < K + 1,
        decide ((rowAt rows 0).getD t 0 =
          (rowAt rows 0).getD (2 * K - t) 0) = true := by
      intro t ht
      exact (List.all_eq_true.mp hall) t (List.mem_range.mpr ht)
    have hget : ∀ t ≤ 2 * K,
        (rowAt rows 0).getD t 0 = (rowAt rows 0).getD (2 * K - t) 0 := by
      intro t ht
      by_cases hle : t ≤ K
      · have h := hmem t (by omega)
        exact of_decide_eq_true h
      · have h := hmem (2 * K - t) (by omega)
        have hsub : 2 * K - (2 * K - t) = t := by omega
        rw [hsub] at h
        exact (of_decide_eq_true h).symm
    have hz := hget j hj
    simp only [List.getD_eq_getElem?_getD] at hz
    unfold coeff decode
    rw [hz]
  · rintro ⟨rfl, hsym⟩
    constructor
    · rfl
    · rw [List.all_eq_true]
      intro j hj
      have hjle : j ≤ K := by
        have := List.mem_range.mp hj
        omega
      apply decide_eq_true_eq.mpr
      rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD]
      have h := hsym j (by omega)
      unfold coeff decode at h
      -- `h` is equality after real division; recover integer equality
      have hscale : scale ≠ 0 := by norm_num [scale]
      have hmul : ((rowAt rows 0)[j]?.getD 0 : ℝ) =
          ((rowAt rows 0)[2 * K - j]?.getD 0 : ℝ) := by
        have h' := congrArg (fun x : ℝ => x * scale) h
        field_simp [hscale] at h'
        exact h'
      exact_mod_cast hmul

/-- For any `r ≥ 1`, `δ = 1/(2r-1)` satisfies the ripple-to-interval
    polynomial condition `1 ≤ r * (2δ - δ²)` used by `row_pass`. -/
theorem rippleBound_self_ok {r : ℕ} (hr : 1 ≤ r) :
    1 ≤ (r : ℝ) * (2 * (1 / ((2 * r - 1 : ℕ) : ℝ)) -
      (1 / ((2 * r - 1 : ℕ) : ℝ)) ^ 2) := by
  have hposNat : 0 < 2 * r - 1 := by omega
  have hpos : (0 : ℝ) < ((2 * r - 1 : ℕ) : ℝ) := by exact_mod_cast hposNat
  have hrR : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hcast : ((2 * r - 1 : ℕ) : ℝ) = 2 * (r : ℝ) - 1 := by
    have h2 : 1 ≤ 2 * r := by omega
    rw [Nat.cast_sub h2]
    push_cast
    ring
  rw [hcast]
  have hd : 2 * (r : ℝ) - 1 ≠ 0 := by linarith
  have hdpos : 0 < 2 * (r : ℝ) - 1 := by linarith
  have hsq : 0 < (2 * (r : ℝ) - 1) ^ 2 := by positivity
  have hrewrite : 2 * (1 / (2 * (r : ℝ) - 1)) -
      (1 / (2 * (r : ℝ) - 1)) ^ 2 =
      (2 * (2 * (r : ℝ) - 1) - 1) / (2 * (r : ℝ) - 1) ^ 2 := by
    field_simp [hd]
  rw [hrewrite, ← mul_div_assoc, le_div_iff₀ hsq]
  nlinarith

/-- Extract the success invariants of `certifyWithModeCore` in the exact
    shape needed by the analytic certificate soundness proof. -/
theorem certifyWithModeCore_facts
    {okRipple okSlope : ℕ → Bool} {rippleLo rippleInit slopeLo slopeInit passN stopInit : ℕ}
    {okStop : Option (ℕ → Bool)} {res : CoreResult}
    (hRdown : ∀ a b, 0 < a → a ≤ b → okRipple b = true → okRipple a = true)
    (hSdown : ∀ a b, 0 < a → a ≤ b → okSlope b = true → okSlope a = true)
    (hRLo : rippleLo ≤ maxGainDenNat) (hSLo : slopeLo ≤ maxGainDenNat)
    (hQdown : ∀ okq, okStop = some okq →
      ∀ a b, 0 < a → a ≤ b → okq b = true → okq a = true)
    (hres : certifyWithModeCore okRipple okSlope rippleLo rippleInit
      slopeLo slopeInit passN okStop stopInit = some res) :
    okRipple res.ripple = true ∧ 1 ≤ res.ripple ∧ res.ripple ≤ maxGainDenNat ∧
    okSlope res.slope = true ∧ 1 ≤ res.slope ∧ res.slope ≤ maxGainDenNat ∧
    errorBoundNum passN res.slope = some res.errNum ∧
    ((res.stopQ = none ∧ okStop = none) ∨
      ∃ q okq, res.stopQ = some q ∧ okStop = some okq ∧ okq q = true ∧
        1 ≤ q ∧ q ≤ maxGainDenNat) := by
  have hspec := certifyWithModeCore_spec okRipple okSlope hRdown hSdown
    rippleLo rippleInit slopeLo slopeInit passN stopInit hRLo hSLo okStop
    hQdown hres
  obtain ⟨hRok, hR1, hRM, _hRmax, hSok, hS1, hSM, _hSmax, hE, hstop⟩ := hspec
  refine ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, ?_⟩
  cases hqres : res.stopQ with
  | none =>
      left
      rw [hqres] at hstop
      exact ⟨rfl, hstop⟩
  | some q =>
      right
      rw [hqres] at hstop
      obtain ⟨okq, hokq, hqok, hq1, hqM, _hmax⟩ := hstop
      exact ⟨q, okq, rfl, hokq, hqok, hq1, hqM⟩

/-- Core facts for every successful optional-stopband row driver call. -/
theorem certifyWithModeRowsEstimateOptional_facts
    {u K n r d : ℕ} {stopBand : Option (ℕ × ℕ)}
    {rows : List (List ℤ)} {passEnd stopStart : ℝ} {grid : ℕ} {res : CoreResult}
    (hdPass : 0 < ((d : ℤ))) (hnlt : n < bandHalfNat)
    (hstopD : ∀ stopR stopD, stopBand = some (stopR, stopD) → 0 < ((stopD : ℤ)))
    (hres : certifyWithModeRowsEstimateOptional u K n r d stopBand
      rows passEnd stopStart grid = some res) :
    passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
        res.ripple = true ∧
      1 ≤ res.ripple ∧ res.ripple ≤ maxGainDenNat ∧
      passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
        res.slope = true ∧
      1 ≤ res.slope ∧ res.slope ≤ maxGainDenNat ∧
      errorBoundNum n res.slope = some res.errNum ∧
      (stopBand = none → res.stopQ = none) ∧
      (∀ stopR stopD, stopBand = some (stopR, stopD) →
        ∀ q, res.stopQ = some q →
          stopQRowsOK u rows ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) q = true ∧
          1 ≤ q ∧ q ≤ maxGainDenNat) := by
  have hSLo := minimumSlope_le_maxGainDenNat hnlt
  cases stopBand with
  | none =>
      have hcore := certifyWithModeCore_facts
        (okRipple := passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (okSlope := passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (rippleLo := 1)
        (rippleInit := initialRippleEstimate
          ((estimateBand u K grid rows 0 passEnd 1).1))
        (slopeLo := minimumSlope n)
        (slopeInit := initialSlopeEstimate (minimumSlope n)
          ((estimateBand u K grid rows 0 passEnd 1).2))
        (passN := n) (stopInit := 0)
        (passRippleRowsOK_down hdPass) (passSlopeRowsOK_down hdPass)
        (by norm_num [maxGainDenNat]) hSLo
        (okStop := none) (by intro okq hk; simp at hk)
        (by simpa [certifyWithModeRowsEstimateOptional] using hres)
      obtain ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, hstop⟩ := hcore
      refine ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, ?_, ?_⟩
      · intro _hnone
        cases hstop with
        | inl hpair => exact hpair.1
        | inr hex =>
            obtain ⟨q, okq, hq, hokq, _, _, _⟩ := hex
            simp at hokq
      · intro stopR stopD hpair
        simp at hpair
  | some pair =>
      rcases pair with ⟨stopR, stopD⟩
      have hdStop := hstopD stopR stopD rfl
      have hcore := certifyWithModeCore_facts
        (okRipple := passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (okSlope := passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ))
        (rippleLo := 1)
        (rippleInit := initialRippleEstimate
          ((estimateBand u K grid rows 0 passEnd 1).1))
        (slopeLo := minimumSlope n)
        (slopeInit := initialSlopeEstimate (minimumSlope n)
          ((estimateBand u K grid rows 0 passEnd 1).2))
        (passN := n)
        (stopInit := initialSlopeEstimate 1
          ((estimateBand u K grid rows stopStart (1 / 2) 0).1))
        (passRippleRowsOK_down hdPass) (passSlopeRowsOK_down hdPass)
        (by norm_num [maxGainDenNat]) hSLo
        (okStop := some (stopQRowsOK u rows
          ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)))
        (by
          intro okq hokq
          simp only [Option.some.injEq] at hokq
          subst okq
          intro a b ha hab hb
          exact stopQRowsOK_down hdStop a b ha hab hb)
        (by simpa [certifyWithModeRowsEstimateOptional] using hres)
      obtain ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, hstop⟩ := hcore
      refine ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, ?_, ?_⟩
      · intro hnone
        simp at hnone
      · intro stopR' stopD' hpair q hq
        simp only [Option.some.injEq, Prod.mk.injEq] at hpair
        rcases hpair with ⟨rfl, rfl⟩
        cases hstop with
        | inl hpair => simp at hpair
        | inr hex =>
            obtain ⟨q', okq, hq', hokq, hqok, hq1, hqM⟩ := hex
            have hqq : q' = q := by
              rw [hq] at hq'
              exact (Option.some.inj hq').symm
            subst hqq
            have hfun : okq = stopQRowsOK u rows
                ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ) :=
              (Option.some.inj hokq).symm
            rw [hfun] at hqok
            exact ⟨hqok, hq1, hqM⟩

/-- Analytic passband soundness of the full certificate model: if the concrete
    row driver succeeded and `checkSpecModel` accepts the generated certificate,
    then every phase response through the requested passband satisfies the
    binary64 spec's real-valued ripple bound and optional complex-error bound. -/
theorem certificateOfCore_passband_sound
    {u down K num den n r d stopN : ℕ}
    {rows : List (List ℤ)} {res : CoreResult} {spec : DesignSpecModel}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hrows : rows.length = u)
    (hRok : passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
      res.ripple = true)
    (hR1 : 1 ≤ res.ripple)
    (hSok : passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
      res.slope = true)
    (hS1 : 1 ≤ res.slope)
    (hE : errorBoundNum n res.slope = some res.errNum)
    (hspec : spec.WellFormed)
    (hcert : (certificateOfCore u down K n stopN rows res).WellFormed)
    (hcheck : (checkSpecModel (certificateOfCore u down K n stopN rows res) spec).allOk = true) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          spec.maxPassbandRipple.valueReal ∧
      (match spec.maxPassbandComplexError with
       | none => True
       | some limit =>
           ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤ limit.valueReal) := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hpcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by
    have := hpcover.1
    omega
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
  have hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
        res.ripple res.slope p (rowAt rows p) = true := by
    intro p hp
    obtain ⟨pp, hprep', hrip, hslp⟩ := hprep p hp
    exact preparePassPhase_passOKG hdPass (hlen p hp) (hsum p hp)
      hprep' hrip hslp
  let δ : ℝ := 1 / ((2 * res.ripple - 1 : ℕ) : ℝ)
  have hrposNat : 0 < res.ripple := by omega
  have hsposNat : 0 < res.slope := by omega
  have hr : 0 < (res.ripple : ℝ) := by exact_mod_cast hrposNat
  have hs : 0 < (res.slope : ℝ) := by exact_mod_cast hsposNat
  have hδ : 0 ≤ δ := by
    dsimp [δ]
    positivity
  have ht : 1 ≤ (res.ripple : ℝ) * (2 * δ - δ ^ 2) := by
    have hself := rippleBound_self_ok hR1
    simpa [δ] using hself
  have hSpos : 0 < res.slope := hsposNat
  have hEeq := (errorBoundNum_eq_some_iff hSpos).mp hE
  have herr_lt : (res.errNum : ℝ) / (errorScaleNat : ℝ) < 1 := by
    have hltNat : res.errNum < errorScaleNat := hEeq.2.2
    have hEpos : (0 : ℝ) < (errorScaleNat : ℝ) := by norm_num [errorScaleNat]
    rw [div_lt_one hEpos]
    exact_mod_cast hltNat
  have hA := errorBoundNum_sound hE
  have hwithin := certificate_pass_rows_ratio
    (u := u) (K := K) (n := n) (r := r) (d := d)
    (ripple := res.ripple) (slope := res.slope) (rows := rows)
    (A := 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)))
    (δ := δ) (err := (res.errNum : ℝ) / (errorScaleNat : ℝ))
    hu hn0 hn2 hpick hr hs hδ ht hrows hok hA herr_lt le_rfl
  have hreal := checkSpecModel_allOk_real_bounds hcert hspec hcheck
  obtain ⟨hpassCovR, hripR, hcompR, _hstopR⟩ := hreal
  have hpassCov : spec.passbandCycles.valueReal ≤
      (n : ℝ) / (bandScaleNat : ℝ) := by
    simpa [certificateOfCore, RatBound.valueReal, bandScaleNat] using hpassCovR
  intro p hp ω hω
  have hA_le : 2 * Real.pi * spec.passbandCycles.valueReal ≤
      2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) := by
    have hpi2 : 0 ≤ 2 * Real.pi := by positivity
    exact mul_le_mul_of_nonneg_left hpassCov hpi2
  have hωA : |ω| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) :=
    hω.trans hA_le
  have hWP := hwithin p hp ω hωA
  have hδle : δ ≤ spec.maxPassbandRipple.valueReal := by
    have hsimp : (certificateOfCore u down K n stopN rows res).passbandRippleBound.valueReal = δ := by
      simp [certificateOfCore, RatBound.valueReal, δ]
    rwa [hsimp] at hripR
  refine ⟨hWP.2.1.trans hδle, ?_⟩
  cases hcompOpt : spec.maxPassbandComplexError with
  | none => simp
  | some limit =>
      simp only [hcompOpt] at hcompR ⊢
      by_cases hsym : symmetricRow u K rows = true
      · have hsymProp := (symmetricRow_eq_true_iff u K rows).mp hsym
        obtain ⟨rfl, hsymRow⟩ := hsymProp
        have hp0 : p = 0 := by omega
        subst hp0
        have hfrac0 : frac 1 0 = 0 := by unfold frac; norm_num
        have hWP0 : WithinPass K 0 (rowAt rows 0) ω δ res.slope
            ((res.errNum : ℝ) / (errorScaleNat : ℝ)) := by
          simpa [hfrac0] using hWP
        have hCB := symmetric_complex_bound (K := K) (xs := rowAt rows 0)
          (δ := δ) (slope := (res.slope : ℝ))
          (err := (res.errNum : ℝ) / (errorScaleNat : ℝ)) (ω := ω)
          hsymRow hWP0 herr_lt
        have hδleC : δ ≤ limit.valueReal := by
          have hsimp : (certificateOfCore 1 down K n stopN rows res).passbandComplexErrorBound.valueReal = δ := by
            simp [certificateOfCore, RatBound.valueReal, δ, hsym]
          rwa [hsimp] at hcompR
        simpa [hfrac0] using hCB.trans hδleC
      · have hsymF : symmetricRow u K rows = false := by
          cases h : symmetricRow u K rows <;> simp_all
        have hCbound : (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal ≤ limit.valueReal := hcompR
        have hCsimp : (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal =
            (res.errNum : ℝ) / (errorScaleNat : ℝ) := by
          simp [certificateOfCore, RatBound.valueReal, hsymF, errorScaleNat]
        rw [hCsimp] at hCbound
        exact hWP.1.trans hCbound

/-- Analytic stopband soundness of the full certificate model: a passing
    `checkSpecModel` on the generated certificate, together with the concrete
    quantized stop bin and row predicate, implies the whole-bank response bound
    by the binary64 spec maximum gain throughout the requested stopband. -/
theorem certificateOfCore_stopband_sound
    {u down K n stopNum stopDen stopN stopR stopD q : ℕ}
    {rows : List (List ℤ)} {res : CoreResult}
    {spec : DesignSpecModel} {req : StopRequestModel}
    (hrows : rows.length = u)
    (hstopValid : validBand stopNum stopDen)
    (hqStop : quantizeStopFloor stopNum stopDen = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hqpos : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hstopRows : stopQRowsOK u rows ((stopR : ℤ) - (stopD : ℤ))
      (stopR : ℤ) (stopD : ℤ) q = true)
    (hcst : res.stopQ = some q)
    (hspecStop : spec.stopband = some req)
    (hspec : spec.WellFormed)
    (hcert : (certificateOfCore u down K n stopN rows res).WellFormed)
    (hcheck : (checkSpecModel (certificateOfCore u down K n stopN rows res) spec).allOk = true) :
    ∀ p < u, ∀ ω : ℝ,
      2 * Real.pi * req.cycles.valueReal ≤ |ω| → |ω| ≤ Real.pi →
      ‖H K (frac u p) (coeff (rowAt rows p)) ω‖ ≤ req.maxGain.valueReal := by
  have hqS := (quantizeStopFloor_eq_some_iff hstopValid).mp hqStop
  have hn0 : 0 < stopN := by omega
  have hnlt : stopN < bandHalfNat := hqS.2.2
  have hn2 : 2 * stopN < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hstopcover := stopPickRatio_cover hn0 hn2 hpickStop
  have hdStop : 0 < ((stopD : ℤ)) := by
    have := hstopcover.1
    omega
  have hok : ∀ p < u,
      stopOKG ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)
        q (rowAt rows p) = true := by
    intro p hp
    obtain ⟨pp, hprep, hokp⟩ := stopQRowsOK_phase hp hstopRows
    exact prepareStopPhase_stopOKG hdStop hprep hokp
  have hreal := checkSpecModel_allOk_real_bounds hcert hspec hcheck
  have hstopReal := hreal.2.2.2
  simp only [certificateOfCore, hcst, hspecStop, RatBound.valueReal] at hstopReal
  obtain ⟨hstopCovReal, hstopAmpReal⟩ := hstopReal
  have hB : 2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)) ≤
      2 * Real.pi * req.cycles.valueReal := by
    have hpi2 : 0 ≤ 2 * Real.pi := by positivity
    exact mul_le_mul_of_nonneg_left hstopCovReal hpi2
  have hstopAmpReal' : 1 / (q : ℝ) ≤ req.maxGain.valueReal := by
    simpa using hstopAmpReal
  intro p hp ω hωLower hpi
  have hbound := certificate_stop_rows_ratio
    (u := u) (K := K) (n := stopN) (r := stopR) (d := stopD) (q := q)
    (rows := rows) (ω := ω) (B := 2 * Real.pi * req.cycles.valueReal)
    hn0 hn2 hpickStop hrows hqpos hlen hok hB hωLower hpi p hp
  exact (hbound (frac u p)).trans hstopAmpReal'

/-- End-to-end continuous certificate soundness: a successful optional-stopband
    driver call whose generated `certificateOfCore` passes the modelled
    `checkSpecModel` yields, for the binary64 `DesignSpecModel`, every phase
    response bound on the whole requested passband and (when both sides carry a
    stopband) on the whole requested stopband. -/
theorem certificateOfCore_checkSpec_sound
    {u down K num den n r d stopN : ℕ}
    {stopBand : Option (ℕ × ℕ)}
    {rows : List (List ℤ)} {passEnd stopStart : ℝ} {grid : ℕ}
    {res : CoreResult} {spec : DesignSpecModel}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hrows : rows.length = u)
    (hstopN : stopN ≤ 2 ^ 32 - 1)
    (hstopData : ∀ stopR stopD, stopBand = some (stopR, stopD) →
      ∃ stopNum stopDen, validBand stopNum stopDen ∧
        quantizeStopFloor stopNum stopDen = some stopN ∧
        stopPickRatio stopN = some (stopR, stopD))
    (hres : certifyWithModeRowsEstimateOptional u K n r d stopBand
      rows passEnd stopStart grid = some res)
    (hspec : spec.WellFormed)
    (hcheck : (checkSpecModel (certificateOfCore u down K n stopN rows res) spec).allOk = true) :
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          spec.maxPassbandRipple.valueReal ∧
      (match spec.maxPassbandComplexError with
       | none => True
       | some limit =>
           ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤ limit.valueReal)) ∧
    (∀ req, spec.stopband = some req → ∀ q, res.stopQ = some q →
      ∀ p < u, ∀ ω : ℝ,
        2 * Real.pi * req.cycles.valueReal ≤ |ω| → |ω| ≤ Real.pi →
        ‖H K (frac u p) (coeff (rowAt rows p)) ω‖ ≤ req.maxGain.valueReal) := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hpcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by
    have := hpcover.1
    omega
  have hstopD : ∀ stopR stopD, stopBand = some (stopR, stopD) →
      0 < ((stopD : ℤ)) := by
    intro stopR stopD hb
    obtain ⟨stopNum, stopDen, hvS, hqS, hpS⟩ := hstopData stopR stopD hb
    have hqs := (quantizeStopFloor_eq_some_iff hvS).mp hqS
    have hs0 : 0 < stopN := by omega
    have hslt : stopN < bandHalfNat := hqs.2.2
    have hs2 : 2 * stopN < bandScaleNat := by
      dsimp [bandHalfNat, bandScaleNat] at hslt ⊢
      omega
    have hcS := stopPickRatio_cover hs0 hs2 hpS
    have hdNat : 0 < stopD := by
      have := hcS.1
      omega
    exact_mod_cast hdNat
  have hf := certifyWithModeRowsEstimateOptional_facts hdPass hnlt hstopD hres
  obtain ⟨hRok, hR1, hRM, hSok, hS1, hSM, hE, hstopFacts⟩ := hf
  have hSpos : 0 < res.slope := by omega
  have hEeq := (errorBoundNum_eq_some_iff hSpos).mp hE
  have hem : res.errNum ≤ errorScaleNat := le_of_lt hEeq.2.2
  have hnBound : n ≤ 2 ^ 32 - 1 := by
    have hhalf : bandHalfNat = 2048 := rfl
    omega
  have hQbound : ∀ q, res.stopQ = some q → 1 ≤ q ∧ q ≤ maxGainDenNat := by
    intro q hqres
    cases hsb : stopBand with
    | none =>
        have hnone := hstopFacts.1 hsb
        rw [hnone] at hqres
        simp at hqres
    | some pair =>
        rcases pair with ⟨stopR, stopD⟩
        exact ⟨(hstopFacts.2 stopR stopD hsb q hqres).2.1,
          (hstopFacts.2 stopR stopD hsb q hqres).2.2⟩
  have hcert : (certificateOfCore u down K n stopN rows res).WellFormed :=
    certificateOfCore_wellFormed
      (u := u) (down := down) (K := K) (n := n) (stopN := stopN)
      (rows := rows) (res := res)
      hnBound hstopN hR1 hRM hS1 hSM hem hQbound
  have hpassSound := certificateOfCore_passband_sound
    (u := u) (down := down) (K := K) (num := num) (den := den)
    (n := n) (r := r) (d := d) (stopN := stopN)
    (rows := rows) (res := res) (spec := spec)
    hu hv hq hpick hrows hRok hR1 hSok hS1 hE hspec hcert hcheck
  refine ⟨hpassSound, ?_⟩
  intro req hreq q hqres p hp ω hωLower hpi
  have hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1 := by
    intro p' hp'
    obtain ⟨_pp, _hp, hlenp, _hsum, _hrip⟩ := passRippleRowsOK_phase hp' hRok
    exact hlenp
  cases hsb : stopBand with
  | none =>
      have hnone := hstopFacts.1 hsb
      rw [hnone] at hqres
      simp at hqres
  | some pair =>
      rcases pair with ⟨stopR, stopD⟩
      have hqr := hstopFacts.2 stopR stopD hsb q hqres
      obtain ⟨hstopRows, hq1, _hqM⟩ := hqr
      obtain ⟨stopNum, stopDen, hvS, hqS, hpS⟩ := hstopData stopR stopD hsb
      exact certificateOfCore_stopband_sound
        (u := u) (down := down) (K := K) (n := n)
        (stopNum := stopNum) (stopDen := stopDen) (stopN := stopN)
        (stopR := stopR) (stopD := stopD) (q := q)
        (rows := rows) (res := res) (spec := spec) (req := req)
        hrows hvS hqS hpS (by omega) hlen hstopRows hqres hreq hspec hcert hcheck
        p hp ω hωLower hpi

end Fir
