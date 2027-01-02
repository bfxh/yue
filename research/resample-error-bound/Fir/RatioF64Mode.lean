module

public import Fir.RatioSubset

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`DesignSpec` 的 binary64 频带字段到精确有理量化网格，以及模式分派后的完整
连续证书声音性。

Rust `DesignSpec` / `StopbandSpec` 的频带是 `f64`，而此前
`certifyWithModeRowsEstimateMode` 的输入是精确有理数 `num/den`。本文件用
`F64Bits.bandPair b = (b.scaled, 2^1074)` 把合法频带位模式精确转成有理数，
证明网格上取整/下取整与 binary64 精确值的实数覆盖关系，并构造返回量化结果
与阻带 bin 的完整驱动 `certifyWithModeCertificate`。最后把
`certificateOfCore_checkSpec_sound` 接到模式分派驱动，得到直接以
`DesignSpecModel` 的 binary64 频带为输入的端到端频响界定理。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- `binary64` 精确值的统一分母 `2^1074`。 -/
def f64BandDen : ℕ := 2 ^ 1074

/-- 合法频带位模式：有限非负，严格为正且不超过 `1/2`。 -/
def F64Bits.IsBand (b : F64Bits) : Prop :=
  b.WellFormed ∧ 0 < b.scaled ∧ 2 * b.scaled ≤ f64BandDen

instance (b : F64Bits) : Decidable b.IsBand := by
  unfold F64Bits.IsBand F64Bits.WellFormed
  infer_instance

/-- 把 binary64 频带位模式精确转成有理频带 `(scaled, 2^1074)`。 -/
def F64Bits.bandPair (b : F64Bits) : ℕ × ℕ :=
  (b.scaled, f64BandDen)

theorem f64BandDen_pos : 0 < f64BandDen := by
  unfold f64BandDen
  exact Nat.pow_pos (by decide : 0 < 2)

/-- 合法 binary64 频带转成的有理频带满足 `validBand`。 -/
theorem bandPair_valid {b : F64Bits} (hb : b.IsBand) :
    validBand b.scaled f64BandDen := by
  exact ⟨f64BandDen_pos, hb.2.1, hb.2.2⟩

/-- 反过来，`validBand` 对统一分母恰好等价于 `IsBand` 的正性与上界。 -/
theorem bandPair_valid_iff (b : F64Bits) :
    validBand b.scaled f64BandDen ↔ 0 < b.scaled ∧ 2 * b.scaled ≤ f64BandDen := by
  constructor
  · intro hv
    exact ⟨hv.2.1, hv.2.2⟩
  · intro h
    exact ⟨f64BandDen_pos, h.1, h.2⟩

/-- binary64 精确值就是 `scaled / 2^1074`（与 `F64Bits.valueReal` 的定义一致）。 -/
theorem f64Bits_valueReal_eq_scaled_div_bandDen (b : F64Bits) :
    b.valueReal = (b.scaled : ℝ) / (f64BandDen : ℝ) := by
  unfold F64Bits.valueReal f64BandDen
  rfl

/-- 对合法 binary64 频带，`quantizePassCeil` 得到的网格上界确实覆盖精确频带。 -/
theorem f64Band_passCeil_covers {b : F64Bits} {n : ℕ} (hb : b.IsBand)
    (h : quantizePassCeil b.scaled f64BandDen = some n) :
    b.valueReal ≤ (n : ℝ) / (bandScaleNat : ℝ) := by
  have hs := quantizePassCeil_sound (bandPair_valid hb) h
  rw [f64Bits_le_valueReal_iff (num := n) (den := bandScaleNat)
    (by unfold bandScaleNat; norm_num)]
  simpa [f64BandDen] using hs

/-- 对合法 binary64 频带，`quantizeStopFloor` 得到的网格下界确实位于精确频带之下。 -/
theorem f64Band_stopFloor_covers {b : F64Bits} {n : ℕ} (hb : b.IsBand)
    (h : quantizeStopFloor b.scaled f64BandDen = some n) :
    (n : ℝ) / (bandScaleNat : ℝ) ≤ b.valueReal := by
  have hs := quantizeStopFloor_sound (bandPair_valid hb) h
  rw [f64Bits_ge_valueReal_iff (num := n) (den := bandScaleNat)
    (by unfold bandScaleNat; norm_num)]
  simpa [f64BandDen] using hs

/-- 上取整网格的通用最小性：任何 `num/den` 的覆盖网格点 `m` 都不小于
    `gridCeil num den`。 -/
theorem gridCeil_le_of_cover {num den m : ℕ} (hden : 0 < den)
    (hcover : num * bandScaleNat ≤ m * den) :
    gridCeil num den ≤ m := by
  unfold gridCeil
  apply Nat.le_of_lt_succ
  rw [Nat.div_lt_iff_lt_mul hden]
  have hlt : num * bandScaleNat + (den - 1) < m * den + den := by omega
  have heq : m * den + den = (m + 1) * den := by ring
  rw [heq] at hlt
  simpa using hlt

/-- 下取整网格的通用最大性：任何不高于 `num/den` 的网格点 `m` 都不大于
    `gridFloor num den`。 -/
theorem gridFloor_ge_of_lower {num den m : ℕ} (hden : 0 < den)
    (hlower : m * den ≤ num * bandScaleNat) :
    m ≤ gridFloor num den := by
  unfold gridFloor
  exact Nat.le_div_iff_mul_le hden |>.mpr hlower

/-- pass-ceil 量化点 `n/4096` 是覆盖 binary64 频带的最小网格点。 -/
theorem f64Band_passCeil_least {b : F64Bits} {n m : ℕ} (hb : b.IsBand)
    (h : quantizePassCeil b.scaled f64BandDen = some n)
    (hm : m < n) :
    (m : ℝ) / (bandScaleNat : ℝ) < b.valueReal := by
  have hn := (quantizePassCeil_eq_some_iff (bandPair_valid hb)).mp h
  by_contra hnot
  have hleReal : b.valueReal ≤ (m : ℝ) / (bandScaleNat : ℝ) := by
    exact le_of_not_gt hnot
  have hmul : b.scaled * bandScaleNat ≤ m * f64BandDen := by
    rw [f64Bits_le_valueReal_iff (num := m) (den := bandScaleNat)
      (by unfold bandScaleNat; norm_num)] at hleReal
    simpa [f64BandDen] using hleReal
  have hceil : gridCeil b.scaled f64BandDen ≤ m :=
    gridCeil_le_of_cover f64BandDen_pos hmul
  have hnEq : n = gridCeil b.scaled f64BandDen := hn.1
  omega

/-- stop-floor 量化点 `n/4096` 是不超过 binary64 频带的最大网格点。 -/
theorem f64Band_stopFloor_greatest {b : F64Bits} {n m : ℕ} (hb : b.IsBand)
    (h : quantizeStopFloor b.scaled f64BandDen = some n)
    (hm : n < m) :
    b.valueReal < (m : ℝ) / (bandScaleNat : ℝ) := by
  have hn := (quantizeStopFloor_eq_some_iff (bandPair_valid hb)).mp h
  by_contra hnot
  have hleReal : (m : ℝ) / (bandScaleNat : ℝ) ≤ b.valueReal := by
    exact le_of_not_gt hnot
  have hmul : m * f64BandDen ≤ b.scaled * bandScaleNat := by
    rw [f64Bits_ge_valueReal_iff (num := m) (den := bandScaleNat)
      (by unfold bandScaleNat; norm_num)] at hleReal
    simpa [f64BandDen] using hleReal
  have hfloor : m ≤ gridFloor b.scaled f64BandDen :=
    gridFloor_ge_of_lower f64BandDen_pos hmul
  have hnEq : n = gridFloor b.scaled f64BandDen := hn.1
  omega

/-- 带量化 bin 与阻带 bin 的完整模式驱动：返回 `(passN, stopN, res)`，
    与 Rust `certify_with_mode` 内部的 `n` / `stopN` 和最大化结果一致。 -/
def certifyWithModeCertificate
    (mode : CoverModeModel) (u K num den : ℕ)
    (stopBand : Option (ℕ × ℕ)) (rows : List (List ℤ)) (grid : ℕ) :
    Option (ℕ × ℕ × CoreResult) :=
  match quantizePassMode mode num den with
  | none => none
  | some n =>
      match passPickRatio n with
      | none => none
      | some (r, d) =>
          match stopBand with
          | none =>
              match certifyWithModeRowsEstimateOptional u K n r d none rows
                  (passEstimateEnd mode num den n) 0 grid with
              | none => none
              | some res => some (n, 0, res)
          | some (stopNum, stopDen) =>
              match quantizeStopMode mode stopNum stopDen with
              | none => none
              | some stopN =>
                  match stopPickRatio stopN with
                  | none => none
                  | some (stopR, stopD) =>
                      match certifyWithModeRowsEstimateOptional u K n r d
                          (some (stopR, stopD)) rows
                          (passEstimateEnd mode num den n)
                          (stopEstimateStart mode stopNum stopDen stopN) grid with
                      | none => none
                      | some res => some (n, stopN, res)

/-- 覆盖模式下完整驱动的成功结果必然暴露 `quantizePassCeil` 的 pass bin、
    `passPickRatio` 的选择，以及（若有阻带）`quantizeStopFloor` / `stopPickRatio`
    与可选阻带驱动的具体结果。 -/
theorem certifyWithModeCertificate_requestCovering_facts
    {u K num den n stopN : ℕ} {stopBand : Option (ℕ × ℕ)}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult}
    (hfull : certifyWithModeCertificate .requestCovering u K num den stopBand
      rows grid = some (n, stopN, res)) :
    quantizePassCeil num den = some n ∧
    ∃ r d : ℕ, passPickRatio n = some (r, d) ∧
      (stopBand = none →
        stopN = 0 ∧
          certifyWithModeRowsEstimateOptional u K n r d none rows
            ((n : ℝ) / (bandScaleNat : ℝ)) 0 grid = some res) ∧
      (∀ stopNum stopDen : ℕ, stopBand = some (stopNum, stopDen) →
        ∃ stopR stopD : ℕ,
          quantizeStopFloor stopNum stopDen = some stopN ∧
          stopPickRatio stopN = some (stopR, stopD) ∧
          certifyWithModeRowsEstimateOptional u K n r d (some (stopR, stopD)) rows
            ((n : ℝ) / (bandScaleNat : ℝ))
            ((stopN : ℝ) / (bandScaleNat : ℝ)) grid = some res) := by
  unfold certifyWithModeCertificate at hfull
  simp only [quantizePassMode, passEstimateEnd, stopEstimateStart] at hfull
  cases hq : quantizePassCeil num den with
  | none =>
      simp only [hq] at hfull
      cases hfull
  | some n0 =>
      rw [hq] at hfull
      dsimp only at hfull
      cases hpick0 : passPickRatio n0 with
      | none =>
          simp only [hpick0] at hfull
          cases hfull
      | some rd =>
          rcases rd with ⟨r, d⟩
          rw [hpick0] at hfull
          dsimp only at hfull
          cases stopBand with
          | none =>
              dsimp only at hfull
              cases hres0 : certifyWithModeRowsEstimateOptional u K n0 r d none rows
                  ((n0 : ℝ) / (bandScaleNat : ℝ)) 0 grid with
              | none =>
                  simp only [hres0] at hfull
                  cases hfull
              | some res0 =>
                  simp only [hres0, Option.some.injEq, Prod.mk.injEq] at hfull
                  rcases hfull with ⟨hn, hzero, hres⟩
                  subst hn
                  subst hzero
                  subst hres
                  refine ⟨rfl, r, d, hpick0, ?_, ?_⟩
                  · intro _
                    exact ⟨rfl, hres0⟩
                  · intro stopNum stopDen hEq
                    cases hEq
          | some pair =>
              rcases pair with ⟨stopNum, stopDen⟩
              dsimp only at hfull
              simp only [quantizeStopMode] at hfull
              cases hsq : quantizeStopFloor stopNum stopDen with
              | none =>
                  simp only [hsq] at hfull
                  cases hfull
              | some sN0 =>
                  rw [hsq] at hfull
                  dsimp only at hfull
                  cases hsp : stopPickRatio sN0 with
                  | none =>
                      simp only [hsp] at hfull
                      cases hfull
                  | some srd =>
                      rcases srd with ⟨stopR, stopD⟩
                      rw [hsp] at hfull
                      dsimp only at hfull
                      cases hres0 : certifyWithModeRowsEstimateOptional u K n0 r d
                          (some (stopR, stopD)) rows
                          ((n0 : ℝ) / (bandScaleNat : ℝ))
                          ((sN0 : ℝ) / (bandScaleNat : ℝ)) grid with
                      | none =>
                          simp only [hres0] at hfull
                          cases hfull
                      | some res0 =>
                          simp only [hres0, Option.some.injEq, Prod.mk.injEq] at hfull
                          rcases hfull with ⟨hn, hsN, hres⟩
                          subst hn
                          subst hsN
                          subst hres
                          refine ⟨rfl, r, d, hpick0, ?_, ?_⟩
                          · intro hEq
                            cases hEq
                          · intro sN sD hEq
                            simp only [Option.some.injEq, Prod.mk.injEq] at hEq
                            rcases hEq with ⟨hsN', hsD'⟩
                            subst hsN'
                            subst hsD'
                            exact ⟨stopR, stopD, hsq, hsp, hres0⟩

/-- 覆盖模式下，完整驱动的成功结果加上 `checkSpecModel` 五项检查，推出
    `DesignSpecModel` 的整个通带/阻带真实频响界。 -/
theorem certificateOfMode_requestCovering_sound
    {u down K num den n stopN : ℕ} {stopBand : Option (ℕ × ℕ)}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult} {spec : DesignSpecModel}
    (hu : 0 < u) (hv : validBand num den)
    (hrows : rows.length = u)
    (hstopN : stopN ≤ 2 ^ 32 - 1)
    (hstopValid : ∀ stopNum stopDen, stopBand = some (stopNum, stopDen) →
      validBand stopNum stopDen)
    (hfull : certifyWithModeCertificate .requestCovering u K num den stopBand
      rows grid = some (n, stopN, res))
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
  obtain ⟨hq, r, d, hpick, hnone, hsome⟩ :=
    certifyWithModeCertificate_requestCovering_facts hfull
  cases stopBand with
  | none =>
      rcases hnone rfl with ⟨hstopZero, hresOpt⟩
      subst hstopZero
      have hstopData : ∀ stopR stopD, (none : Option (ℕ × ℕ)) = some (stopR, stopD) →
          ∃ stopNum stopDen, validBand stopNum stopDen ∧
            quantizeStopFloor stopNum stopDen = some 0 ∧
            stopPickRatio 0 = some (stopR, stopD) := by
        intro stopR stopD hb
        cases hb
      exact certificateOfCore_checkSpec_sound
        (u := u) (down := down) (K := K) (num := num) (den := den)
        (n := n) (r := r) (d := d) (stopN := 0) (stopBand := none)
        (rows := rows) (passEnd := (n : ℝ) / (bandScaleNat : ℝ))
        (stopStart := 0) (grid := grid) (res := res) (spec := spec)
        hu hv hq hpick hrows (by omega) hstopData hresOpt hspec hcheck
  | some pair =>
      rcases pair with ⟨stopNum, stopDen⟩
      rcases hsome stopNum stopDen rfl with ⟨stopR, stopD, hqStop, hpickStop, hresOpt⟩
      have hvStop : validBand stopNum stopDen := hstopValid stopNum stopDen rfl
      have hstopData : ∀ stopR' stopD', (some (stopR, stopD)) = some (stopR', stopD') →
          ∃ stopNum' stopDen', validBand stopNum' stopDen' ∧
            quantizeStopFloor stopNum' stopDen' = some stopN ∧
            stopPickRatio stopN = some (stopR', stopD') := by
        intro stopR' stopD' hb
        injection hb with hp
        injection hp with hR hD
        subst hR
        subst hD
        exact ⟨stopNum, stopDen, hvStop, hqStop, hpickStop⟩
      exact certificateOfCore_checkSpec_sound
        (u := u) (down := down) (K := K) (num := num) (den := den)
        (n := n) (r := r) (d := d) (stopN := stopN)
        (stopBand := some (stopR, stopD))
        (rows := rows) (passEnd := (n : ℝ) / (bandScaleNat : ℝ))
        (stopStart := (stopN : ℝ) / (bandScaleNat : ℝ))
        (grid := grid) (res := res) (spec := spec)
        hu hv hq hpick hrows hstopN hstopData hresOpt hspec hcheck

/-- `DesignSpecModel` 的 binary64 频带全部合法：通带为正且不超过 `1/2`，
    请求的每个阻带频带也合法。 -/
def DesignSpecModel.F64BandValid (spec : DesignSpecModel) : Prop :=
  spec.passbandCycles.IsBand ∧
    ∀ req, spec.stopband = some req → req.cycles.IsBand

/-- 把 `DesignSpecModel` 的可选阻带转成覆盖模式驱动的有理阻带输入。 -/
def DesignSpecModel.f64StopBand (spec : DesignSpecModel) : Option (ℕ × ℕ) :=
  spec.stopband.map fun req => req.cycles.bandPair

/-- 直接以 `DesignSpecModel` 的 binary64 通带/阻带为输入的端到端连续证书
    声音性：覆盖模式完整驱动成功并通过 `checkSpecModel`，即推出整个请求
    通带与阻带的真实频响界。 -/
theorem certificateOfDesignSpec_f64_requestCovering_sound
    {u down K : ℕ} {spec : DesignSpecModel}
    {rows : List (List ℤ)} {grid n stopN : ℕ} {res : CoreResult}
    (hu : 0 < u) (hrows : rows.length = u)
    (hbands : spec.F64BandValid)
    (hstopN : stopN ≤ 2 ^ 32 - 1)
    (hfull : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen (spec.f64StopBand) rows grid =
      some (n, stopN, res))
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
  have hv := bandPair_valid hbands.1
  have hstopValid : ∀ stopNum stopDen, spec.f64StopBand = some (stopNum, stopDen) →
      validBand stopNum stopDen := by
    intro stopNum stopDen hb
    unfold DesignSpecModel.f64StopBand at hb
    cases hsr : spec.stopband with
    | none =>
        simp only [hsr, Option.map_none] at hb
        cases hb
    | some req =>
        simp only [hsr, Option.map_some, Option.some.injEq, F64Bits.bandPair, Prod.mk.injEq] at hb
        rcases hb with ⟨hnum, hden⟩
        rw [← hnum, ← hden]
        exact bandPair_valid (hbands.2 req hsr)
  exact certificateOfMode_requestCovering_sound
    (u := u) (down := down) (K := K)
    (num := spec.passbandCycles.scaled) (den := f64BandDen)
    (n := n) (stopN := stopN) (stopBand := spec.f64StopBand)
    (rows := rows) (grid := grid) (res := res) (spec := spec)
    hu hv hrows hstopN hstopValid hfull hspec hcheck

/-- 无阻带 `DesignSpecModel` 的简化推论：完整驱动返回 `(n, 0, res)` 并通过
    `checkSpecModel`，即推出整个通带的幅度纹波与可选复误差界。 -/
theorem certificateOfDesignSpec_f64_noStop_sound
    {u down K : ℕ} {spec : DesignSpecModel}
    {rows : List (List ℤ)} {grid n : ℕ} {res : CoreResult}
    (hu : 0 < u) (hrows : rows.length = u)
    (hbands : spec.F64BandValid)
    (hnoStop : spec.stopband = none)
    (hfull : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen spec.f64StopBand rows grid =
      some (n, 0, res))
    (hspec : spec.WellFormed)
    (hcheck : (checkSpecModel (certificateOfCore u down K n 0 rows res) spec).allOk = true) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          spec.maxPassbandRipple.valueReal ∧
      (match spec.maxPassbandComplexError with
       | none => True
       | some limit =>
           ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤ limit.valueReal) := by
  have hfull' : certifyWithModeCertificate .requestCovering u K
      spec.passbandCycles.scaled f64BandDen (spec.f64StopBand) rows grid =
      some (n, 0, res) := by
    simpa [DesignSpecModel.f64StopBand, hnoStop] using hfull
  have hs := certificateOfDesignSpec_f64_requestCovering_sound
    (u := u) (down := down) (K := K) (spec := spec)
    (rows := rows) (grid := grid) (n := n) (stopN := 0) (res := res)
    hu hrows hbands (by omega) hfull' hspec hcheck
  exact hs.1

end Fir
