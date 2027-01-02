module

public import Fir.RatioSpecSound

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`certify_with_mode` 的两种覆盖模式与 `RequestedSubset` 量化路径。

Rust `cert.rs` 用 `CoverMode` 区分两条路径：`RequestedSubset` 走
`quantize_pass`（向下取整）与 `quantize_stop`（向上取整），返回请求频带内的
量化子区间证书，供 `Resampler::continuous_certificate` / `audit` 使用；
`RequestCovering` 走上一个文件已建模的 `quantize_pass_ceil` /
`quantize_stop_floor`，生成覆盖完整请求频带的超集证书，供
`verify_spec` / `design_verified` 使用。本文件补齐子区间路径的精确有理网格
模型、模式分派模型，以及该路径下量化子频带上响应的解析声音性。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Exact rational model of Rust `quantize_pass`: floor grid bin, accepting
    only `0 < n < 2048`. -/
def quantizePassFloor (num den : ℕ) : Option ℕ :=
  if validBand num den then
    let n := gridFloor num den
    if 0 < n ∧ n < bandHalfNat then some n else none
  else none

/-- Exact rational model of Rust `quantize_stop`: ceil grid bin clamped to
    `2048`, accepting only `0 < n < 2048`. On a legal band the clamped result
    equals `gridCeil num den`. -/
def quantizeStopCeil (num den : ℕ) : Option ℕ :=
  if validBand num den then
    let n := min (gridCeil num den) bandHalfNat
    if 0 < n ∧ n < bandHalfNat then some n else none
  else none

/-- A ceiling grid bin for a legal band never exceeds `2048`. -/
theorem gridCeil_le_bandHalf {num den : ℕ} (hv : validBand num den) :
    gridCeil num den ≤ bandHalfNat := by
  unfold gridCeil
  rw [Nat.div_le_iff_le_mul hv.1]
  have hS : bandScaleNat = 2 * bandHalfNat := by norm_num [bandScaleNat, bandHalfNat]
  have hmul : num * bandScaleNat ≤ den * bandHalfNat := by
    rw [hS]
    calc
      num * (2 * bandHalfNat) = (2 * num) * bandHalfNat := by ring
      _ ≤ den * bandHalfNat := Nat.mul_le_mul_right _ hv.2.2
  have hmul' : num * bandScaleNat ≤ bandHalfNat * den := by
    simpa [Nat.mul_comm] using hmul
  rw [Nat.add_sub_assoc hv.1]
  exact Nat.add_le_add_right hmul' (den - 1)

/-- A floor grid bin for a legal band never exceeds `2048`. -/
theorem gridFloor_le_bandHalf {num den : ℕ} (hv : validBand num den) :
    gridFloor num den ≤ bandHalfNat := by
  unfold gridFloor
  rw [Nat.div_le_iff_le_mul hv.1]
  have hS : bandScaleNat = 2 * bandHalfNat := by norm_num [bandScaleNat, bandHalfNat]
  have hmul : num * bandScaleNat ≤ den * bandHalfNat := by
    rw [hS]
    calc
      num * (2 * bandHalfNat) = (2 * num) * bandHalfNat := by ring
      _ ≤ den * bandHalfNat := Nat.mul_le_mul_right _ hv.2.2
  have hmul' : num * bandScaleNat ≤ bandHalfNat * den := by
    simpa [Nat.mul_comm] using hmul
  rw [Nat.add_sub_assoc hv.1]
  exact Nat.le_trans hmul' (Nat.le_add_right (bandHalfNat * den) (den - 1))

/-- Exact characterization of `quantizePassFloor` on legal rational inputs. -/
theorem quantizePassFloor_eq_some_iff {num den n : ℕ} (hv : validBand num den) :
    quantizePassFloor num den = some n ↔
      n = gridFloor num den ∧ 0 < n ∧ n < bandHalfNat := by
  unfold quantizePassFloor
  rw [ite_eq_left hv]
  dsimp only
  by_cases hc : 0 < gridFloor num den ∧ gridFloor num den < bandHalfNat
  · rw [ite_eq_left hc]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_, ?_⟩ <;> omega
    · intro h
      have hn : n = gridFloor num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hc
      rw [← h.1]
      exact ⟨h.2.1, h.2.2⟩

/-- Exact characterization of `quantizeStopCeil` on legal rational inputs. -/
theorem quantizeStopCeil_eq_some_iff {num den n : ℕ} (hv : validBand num den) :
    quantizeStopCeil num den = some n ↔
      n = gridCeil num den ∧ 0 < n ∧ n < bandHalfNat := by
  unfold quantizeStopCeil
  rw [ite_eq_left hv]
  dsimp only
  have hle := gridCeil_le_bandHalf hv
  by_cases hc : 0 < min (gridCeil num den) bandHalfNat ∧
      min (gridCeil num den) bandHalfNat < bandHalfNat
  · rw [ite_eq_left hc]
    have hmin : min (gridCeil num den) bandHalfNat = gridCeil num den := by
      omega
    constructor
    · intro heq
      injection heq with hval
      refine ⟨?_, ?_, ?_⟩
      · rw [← hval, hmin]
      · omega
      · omega
    · intro h
      have hn : n = gridCeil num den := h.1
      subst hn
      simp only [hmin]
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hc
      have hmin : min (gridCeil num den) bandHalfNat = gridCeil num den := by
        omega
      simp only [hmin]
      rw [← h.1]
      exact ⟨h.2.1, h.2.2⟩

/-- Pass-floor quantization produces a subinterval of the request:
    `n/4096 ≤ num/den`. -/
theorem quantizePassFloor_sound {num den n : ℕ} (hv : validBand num den)
    (h : quantizePassFloor num den = some n) :
    n * den ≤ num * bandScaleNat := by
  have hn := (quantizePassFloor_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridFloor_mul_le num den

/-- Stop-ceil quantization produces a subinterval of the request:
    `num/den ≤ n/4096`. -/
theorem quantizeStopCeil_sound {num den n : ℕ} (hv : validBand num den)
    (h : quantizeStopCeil num den = some n) :
    num * bandScaleNat ≤ n * den := by
  have hn := (quantizeStopCeil_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridCeil_mul_ge num den hv.1


/-- Coverage-mode mirror of Rust `cert.rs::CoverMode`. -/
inductive CoverModeModel where
  | requestedSubset
  | requestCovering
  deriving DecidableEq, Repr

/-- Mode-dispatched band quantization: floor/ceil for `RequestedSubset`,
    ceil/floor for `RequestCovering`. -/
def quantizePassMode (mode : CoverModeModel) (num den : ℕ) : Option ℕ :=
  match mode with
  | .requestedSubset => quantizePassFloor num den
  | .requestCovering => quantizePassCeil num den

def quantizeStopMode (mode : CoverModeModel) (num den : ℕ) : Option ℕ :=
  match mode with
  | .requestedSubset => quantizeStopCeil num den
  | .requestCovering => quantizeStopFloor num den

/-- Real-valued upper endpoint passed to `estimate_band` for each coverage mode. -/
def passEstimateEnd (mode : CoverModeModel) (num den n : ℕ) : ℝ :=
  match mode with
  | .requestedSubset => (num : ℝ) / (den : ℝ)
  | .requestCovering => (n : ℝ) / (bandScaleNat : ℝ)

/-- Real-valued lower endpoint passed to `estimate_band` for each coverage mode. -/
def stopEstimateStart (mode : CoverModeModel) (num den n : ℕ) : ℝ :=
  match mode with
  | .requestedSubset => (num : ℝ) / (den : ℝ)
  | .requestCovering => (n : ℝ) / (bandScaleNat : ℝ)

/-- High-level rational-band model of Rust `certify_with_mode`: dispatch pass
    and stop quantization by coverage mode, select the exact rational coverage
    triple, then run the optional-stopband row driver with the mode's estimate
    endpoints. -/
def certifyWithModeRowsEstimateMode
    (mode : CoverModeModel) (u K num den : ℕ)
    (stopBand : Option (ℕ × ℕ)) (rows : List (List ℤ)) (grid : ℕ) :
    Option CoreResult :=
  match quantizePassMode mode num den with
  | none => none
  | some n =>
      match passPickRatio n with
      | none => none
      | some (r, d) =>
          match stopBand with
          | none =>
              certifyWithModeRowsEstimateOptional u K n r d none rows
                (passEstimateEnd mode num den n) 0 grid
          | some (stopNum, stopDen) =>
              match quantizeStopMode mode stopNum stopDen with
              | none => none
              | some stopN =>
                  match stopPickRatio stopN with
                  | none => none
                  | some (stopR, stopD) =>
                      certifyWithModeRowsEstimateOptional u K n r d
                        (some (stopR, stopD)) rows
                        (passEstimateEnd mode num den n)
                        (stopEstimateStart mode stopNum stopDen stopN) grid


/-- Analytic passband soundness of `certificateOfCore` on the quantized bin
    `n/4096`, independent of any request spec: if the concrete row driver
    produced `res`, then throughout `|ω| ≤ 2π n/4096` both the ripple bound and
    the complex-error bound stored in the certificate are valid. -/
theorem certificateOfCore_quantized_passband_sound
    {u down K n r d stopN : ℕ}
    {rows : List (List ℤ)} {res : CoreResult}
    (hu : 0 < u)
    (hn0 : 0 < n) (hnlt : n < bandHalfNat)
    (hpick : passPickRatio n = some (r, d))
    (hrows : rows.length = u)
    (hRok : passRippleRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
      res.ripple = true)
    (hR1 : 1 ≤ res.ripple)
    (hSok : passSlopeRowsOK u K rows ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ)
      res.slope = true)
    (hS1 : 1 ≤ res.slope)
    (hE : errorBoundNum n res.slope = some res.errNum) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          (certificateOfCore u down K n stopN rows res).passbandRippleBound.valueReal ∧
      ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤
          (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal := by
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
  have hδval : (certificateOfCore u down K n stopN rows res).passbandRippleBound.valueReal = δ := by
    simp [certificateOfCore, RatBound.valueReal, δ]
  have hcompSym : symmetricRow u K rows = true →
      (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal = δ := by
    intro hsym
    simp [certificateOfCore, RatBound.valueReal, δ, hsym]
  have hcompNon : symmetricRow u K rows = false →
      (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal =
        (res.errNum : ℝ) / (errorScaleNat : ℝ) := by
    intro hsym
    simp [certificateOfCore, RatBound.valueReal, hsym, errorScaleNat]
  intro p hp ω hω
  have hWP := hwithin p hp ω hω
  refine ⟨?_, ?_⟩
  · rw [hδval]
    exact hWP.2.1
  · by_cases hsym : symmetricRow u K rows = true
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
      rw [hcompSym hsym]
      simpa [hfrac0] using hCB
    · have hsymF : symmetricRow u K rows = false := by
        cases h : symmetricRow u K rows <;> simp_all
      rw [hcompNon hsymF]
      exact hWP.1


/-- Analytic stopband soundness of `certificateOfCore` on the quantized guard
    interval `stopN/4096..1/2`, independent of any request spec: a successful
    stop-row predicate for denominator `q` implies `‖H‖ ≤ 1/q` on the whole
    quantized stopband. -/
theorem certificateOfCore_quantized_stopband_sound
    {u K stopN stopR stopD q : ℕ}
    {rows : List (List ℤ)}
    (hrows : rows.length = u)
    (hstopN0 : 0 < stopN) (hstopNlt : stopN < bandHalfNat)
    (hpick : stopPickRatio stopN = some (stopR, stopD))
    (hqpos : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hstopRows : stopQRowsOK u rows ((stopR : ℤ) - (stopD : ℤ))
      (stopR : ℤ) (stopD : ℤ) q = true) :
    ∀ p < u, ∀ ω : ℝ,
      2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)) ≤ |ω| → |ω| ≤ Real.pi →
      ‖H K (frac u p) (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
  have hn2 : 2 * stopN < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hstopNlt ⊢
    omega
  have hstopcover := stopPickRatio_cover hstopN0 hn2 hpick
  have hdStop : 0 < ((stopD : ℤ)) := by
    have := hstopcover.1
    omega
  have hok : ∀ p < u,
      stopOKG ((stopR : ℤ) - (stopD : ℤ)) (stopR : ℤ) (stopD : ℤ)
        q (rowAt rows p) = true := by
    intro p hp
    obtain ⟨pp, hprep, hokp⟩ := stopQRowsOK_phase hp hstopRows
    exact prepareStopPhase_stopOKG hdStop hprep hokp
  intro p hp ω hωLower hpi
  have hbound := certificate_stop_rows_ratio
    (u := u) (K := K) (n := stopN) (r := stopR) (d := stopD) (q := q)
    (rows := rows) (ω := ω) (B := 2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)))
    hstopN0 hn2 hpick hrows hqpos hlen hok le_rfl hωLower hpi p hp
  exact hbound (frac u p)


/-- `RequestedSubset` mode without a stopband: the pass-floor bin is inside the
    requested passband, the driver returns `stopQ = none`, and the generated
    certificate is analytically sound on the whole quantized passband. -/
theorem certifyWithModeRowsEstimateSubset_none_sound
    {u down K num den n r d : ℕ}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult}
    (hu : 0 < u) (hrows : rows.length = u)
    (hv : validBand num den)
    (hq : quantizePassFloor num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hres : certifyWithModeRowsEstimateMode .requestedSubset u K num den none rows grid = some res) :
    n * den ≤ num * bandScaleNat ∧ res.stopQ = none ∧
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          (certificateOfCore u down K n 0 rows res).passbandRippleBound.valueReal ∧
      ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤
          (certificateOfCore u down K n 0 rows res).passbandComplexErrorBound.valueReal) := by
  have hqiff := (quantizePassFloor_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hpcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by
    have := hpcover.1
    omega
  simp only [certifyWithModeRowsEstimateMode, quantizePassMode, hq, hpick] at hres
  have hdNone : ∀ stopR stopD, (none : Option (ℕ × ℕ)) = some (stopR, stopD) →
      0 < ((stopD : ℤ)) := by
    intro stopR stopD h
    simp at h
  have hf := certifyWithModeRowsEstimateOptional_facts
    (u := u) (K := K) (n := n) (r := r) (d := d)
    (stopBand := none) (rows := rows) (grid := grid)
    hdPass hnlt hdNone hres
  obtain ⟨hRok, hR1, _hRM, hSok, hS1, _hSM, hE, hstopNone, _hstopSome⟩ := hf
  have hsound := certificateOfCore_quantized_passband_sound
    (u := u) (down := down) (K := K) (n := n) (r := r) (d := d)
    (stopN := 0) (rows := rows) (res := res)
    hu hn0 hnlt hpick hrows hRok hR1 hSok hS1 hE
  exact ⟨quantizePassFloor_sound hv hq, hstopNone rfl, hsound⟩


/-- `RequestedSubset` mode with a stopband: the pass-floor and stop-ceil bins
    lie inside the requested bands, and the generated certificate is sound on
    the whole quantized passband and quantized stopband, independent of any
    request spec. -/
theorem certifyWithModeRowsEstimateSubset_some_sound
    {u down K num den n r d stopNum stopDen stopN stopR stopD : ℕ}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult}
    (hu : 0 < u) (hrows : rows.length = u)
    (hv : validBand num den) (hstopValid : validBand stopNum stopDen)
    (hq : quantizePassFloor num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hqStop : quantizeStopCeil stopNum stopDen = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hres : certifyWithModeRowsEstimateMode .requestedSubset u K num den
      (some (stopNum, stopDen)) rows grid = some res) :
    n * den ≤ num * bandScaleNat ∧
    stopNum * bandScaleNat ≤ stopN * stopDen ∧
    (∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) →
      |‖H K (frac u p) (coeff (rowAt rows p)) ω‖ - 1| ≤
          (certificateOfCore u down K n stopN rows res).passbandRippleBound.valueReal ∧
      ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤
          (certificateOfCore u down K n stopN rows res).passbandComplexErrorBound.valueReal) ∧
    (∀ q, res.stopQ = some q → ∀ p < u, ∀ ω : ℝ,
      2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)) ≤ |ω| → |ω| ≤ Real.pi →
      ‖H K (frac u p) (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ)) := by
  have hqiff := (quantizePassFloor_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hpcover := passPickRatio_cover hn0 hn2 hpick
  have hdPass : 0 < ((d : ℤ)) := by
    have := hpcover.1
    omega
  have hsQ := (quantizeStopCeil_eq_some_iff hstopValid).mp hqStop
  have hstopN0 : 0 < stopN := hsQ.2.1
  have hstopNlt : stopN < bandHalfNat := hsQ.2.2
  have hstopN2 : 2 * stopN < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hstopNlt ⊢
    omega
  have hspcover := stopPickRatio_cover hstopN0 hstopN2 hpickStop
  have hdStop : 0 < ((stopD : ℤ)) := by
    have := hspcover.1
    omega
  simp only [certifyWithModeRowsEstimateMode, quantizePassMode, quantizeStopMode,
    hq, hpick, hqStop, hpickStop] at hres
  have hdStopBand : ∀ sr sd, (some (stopR, stopD) : Option (ℕ × ℕ)) = some (sr, sd) →
      0 < ((sd : ℤ)) := by
    intro sr sd h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩
    exact hdStop
  have hf := certifyWithModeRowsEstimateOptional_facts
    (u := u) (K := K) (n := n) (r := r) (d := d)
    (stopBand := some (stopR, stopD)) (rows := rows) (grid := grid)
    hdPass hnlt hdStopBand hres
  obtain ⟨hRok, hR1, _hRM, hSok, hS1, _hSM, hE, _hstopNone, hstopSome⟩ := hf
  have hpassSound := certificateOfCore_quantized_passband_sound
    (u := u) (down := down) (K := K) (n := n) (r := r) (d := d)
    (stopN := stopN) (rows := rows) (res := res)
    hu hn0 hnlt hpick hrows hRok hR1 hSok hS1 hE
  have hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1 := by
    intro p hp
    obtain ⟨_pp, _hp, hlenp, _hsum, _hrip⟩ :=
      passRippleRowsOK_phase hp hRok
    exact hlenp
  have hstopSound : ∀ q, res.stopQ = some q → ∀ p < u, ∀ ω : ℝ,
      2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)) ≤ |ω| → |ω| ≤ Real.pi →
      ‖H K (frac u p) (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
    intro q hqres p hp ω hωLower hωUpper
    obtain ⟨hstopRows, hq1, _hqM⟩ := hstopSome stopR stopD rfl q hqres
    have hqpos : 0 < q := by omega
    exact certificateOfCore_quantized_stopband_sound
      (u := u) (K := K) (stopN := stopN) (stopR := stopR) (stopD := stopD)
      (q := q) (rows := rows)
      hrows hstopN0 hstopNlt hpickStop hqpos hlen hstopRows p hp ω hωLower hωUpper
  exact ⟨quantizePassFloor_sound hv hq, quantizeStopCeil_sound hstopValid hqStop,
    hpassSound, hstopSound⟩


/-- If a `RequestedSubset`-mode certificate also passes `checkSpecModel` for a
    spec contained in its quantized bands, the analytic quantized-band bounds
    upgrade to full spec-band soundness (same shape as the covering-mode
    `certificateOfCore_checkSpec_sound`). -/
theorem certifyWithModeRowsEstimateSubset_checkSpec_sound
    {u down K num den n r d stopNum stopDen stopN stopR stopD : ℕ}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult} {spec : DesignSpecModel}
    (hu : 0 < u) (hrows : rows.length = u)
    (hv : validBand num den) (hstopValid : validBand stopNum stopDen)
    (hq : quantizePassFloor num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hqStop : quantizeStopCeil stopNum stopDen = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hres : certifyWithModeRowsEstimateMode .requestedSubset u K num den
      (some (stopNum, stopDen)) rows grid = some res)
    (hspec : spec.WellFormed)
    (hcert : (certificateOfCore u down K n stopN rows res).WellFormed)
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
  obtain ⟨_hnsub, _hstopsub, hpassQuant, hstopQuant⟩ :=
    certifyWithModeRowsEstimateSubset_some_sound
      (u := u) (down := down) (K := K) (num := num) (den := den)
      (n := n) (r := r) (d := d) (stopNum := stopNum) (stopDen := stopDen)
      (stopN := stopN) (stopR := stopR) (stopD := stopD)
      (rows := rows) (grid := grid) (res := res)
      hu hrows hv hstopValid hq hpick hqStop hpickStop hres
  have hreal := checkSpecModel_allOk_real_bounds hcert hspec hcheck
  have hstopAll := hreal.2.2.2
  obtain ⟨hpassCovR, hripR, hcompR, _hstopR⟩ := hreal
  have hpassCov : spec.passbandCycles.valueReal ≤
      (n : ℝ) / (bandScaleNat : ℝ) := by
    simpa [certificateOfCore, RatBound.valueReal, bandScaleNat] using hpassCovR
  refine ⟨?_, ?_⟩
  · intro p hp ω hω
    have hA_le : 2 * Real.pi * spec.passbandCycles.valueReal ≤
        2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) := by
      have hpi2 : 0 ≤ 2 * Real.pi := by positivity
      exact mul_le_mul_of_nonneg_left hpassCov hpi2
    have hωA : |ω| ≤ 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) :=
      hω.trans hA_le
    have hWP := hpassQuant p hp ω hωA
    refine ⟨hWP.1.trans hripR, ?_⟩
    cases hcompOpt : spec.maxPassbandComplexError with
    | none => simp
    | some limit =>
        simp only [hcompOpt] at hcompR ⊢
        exact hWP.2.trans hcompR
  · intro req hreq q hqres p hp ω hωLower hpi
    have hstopReal := hstopAll
    simp only [certificateOfCore, hqres, hreq, RatBound.valueReal] at hstopReal
    obtain ⟨hcovR, hampR⟩ := hstopReal
    have hB : 2 * Real.pi * ((stopN : ℝ) / (bandScaleNat : ℝ)) ≤
        2 * Real.pi * req.cycles.valueReal := by
      have hpi2 : 0 ≤ 2 * Real.pi := by positivity
      exact mul_le_mul_of_nonneg_left hcovR hpi2
    have hbound := hstopQuant q hqres p hp ω (hB.trans hωLower) hpi
    have hampR' : 1 / (q : ℝ) ≤ req.maxGain.valueReal := by
      simpa using hampR
    exact hbound.trans hampR'


/-- Covering mode without a stopband reduces to the already-verified optional
    driver with quantized endpoints `n/4096` (the `RequestCovering` path used
    by `verify_spec`). -/
theorem certifyWithModeRowsEstimateMode_requestCovering_none_driver
    {u K num den n r d : ℕ} {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult}
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hres : certifyWithModeRowsEstimateMode .requestCovering u K num den none rows grid = some res) :
    certifyWithModeRowsEstimateOptional u K n r d none rows
      ((n : ℝ) / (bandScaleNat : ℝ)) 0 grid = some res := by
  simp only [certifyWithModeRowsEstimateMode, quantizePassMode, passEstimateEnd,
    hq, hpick] at hres
  exact hres

/-- Covering mode with a stopband reduces to the optional driver with
    quantized endpoints `n/4096` and `stopN/4096`. -/
theorem certifyWithModeRowsEstimateMode_requestCovering_some_driver
    {u K num den n r d stopNum stopDen stopN stopR stopD : ℕ}
    {rows : List (List ℤ)} {grid : ℕ} {res : CoreResult}
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hqStop : quantizeStopFloor stopNum stopDen = some stopN)
    (hpickStop : stopPickRatio stopN = some (stopR, stopD))
    (hres : certifyWithModeRowsEstimateMode .requestCovering u K num den
      (some (stopNum, stopDen)) rows grid = some res) :
    certifyWithModeRowsEstimateOptional u K n r d (some (stopR, stopD)) rows
      ((n : ℝ) / (bandScaleNat : ℝ)) ((stopN : ℝ) / (bandScaleNat : ℝ)) grid = some res := by
  simp only [certifyWithModeRowsEstimateMode, quantizePassMode, quantizeStopMode,
    passEstimateEnd, stopEstimateStart, hq, hpick, hqStop, hpickStop] at hres
  exact hres

end Fir
