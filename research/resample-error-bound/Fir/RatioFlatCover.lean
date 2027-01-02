module

public import Fir.RatioPruneCover

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
把 `min_verified_half_len` 的完整 Rust 循环接到扁平系数表：

* `withHalfLenRowsModel_flat_eq_some` 证明长度满足 `u*(2K+1)` 的扁平表在
  `with_half_len` 分配模型中精确切成 `u` 个相行；
* `minVerifiedHalfCoverFlatModel` 在 `1..=128` 上按 Rust 顺序执行
  `CoefficientsTooLarge` 跳过、`phasesCanMeetSpecModel` 剪枝和覆盖验收；
  合法窗口内跳过不会触发，故等于对扁平相行运行 `minVerifiedHalfCoverModel`；
* 由此得到合法输入上带扁平表的剪枝/无剪枝相等、无解等价、标准
  `design_verified` 成功时的半长上界、剪枝无解推出标准设计无解，以及成功
  候选的跳过标志、首个性、完整覆盖驱动、证书五项全过与真实频响界。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- `with_half_len` 的系数表分配模型在合法长度下切成 `rowsOfFlat` 的相行。 -/
theorem withHalfLenRowsModel_flat_eq_some
    {u : Nat} {flatOf : Nat → List ℤ}
    (huMax : u ≤ 2048)
    (hflat : ∀ K, 1 ≤ K → K ≤ 128 →
      (flatOf K).length = coeffCountModel u K) :
    ∀ K, 1 ≤ K → K ≤ 128 →
      withHalfLenRowsModel u K (flatOf K) = some (rowsOfFlat u K (flatOf K)) := by
  intro K h1 h2
  exact withHalfLenRowsModel_eq_some_of_flat huMax h2 (hflat K h1 h2)

/-- Rust `min_verified_half_len` 的扁平系数表模型：每个 `K ∈ 1..=128`
    先检查 `CoefficientsTooLarge`，再对扁平表切出的相行跑
    `phasesCanMeetSpecModel` 与覆盖验收。 -/
def minVerifiedHalfCoverFlatModel
    (u down : Nat) (spec : DesignSpecModel)
    (flatOf : Nat → List ℤ) (grid : Nat) : Option Nat :=
  halfSearchWithSkip
    (fun K => coefficientsTooLarge u K)
    (fun K => phasesCanMeetSpecModel u K (rowsOfFlat u K (flatOf K))
      (designToPruneSpec spec))
    (fun K => coverAcceptModel u down spec
      (fun j => rowsOfFlat u j (flatOf j)) grid K)
    128 1

/-- 合法相位/半长窗口内跳过分支永不触发，扁平表扫描等于对切片相行直接
    运行 `minVerifiedHalfCoverModel`。 -/
theorem minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid : Nat}
    (huMax : u ≤ 2048) :
    minVerifiedHalfCoverFlatModel u down spec flatOf grid =
      minVerifiedHalfCoverModel u down spec
        (fun K => rowsOfFlat u K (flatOf K)) grid := by
  unfold minVerifiedHalfCoverFlatModel minVerifiedHalfCoverModel minVerifiedHalfModel
  apply halfSearchWithSkip_eq_of_skip_false
  intro K h1 h2
  have hK : K ≤ 128 := by omega
  exact coefficientsTooLarge_eq_false_of_bounds huMax hK

/-- 合法输入上扁平表剪枝扫描等于无剪枝扫描。 -/
theorem minVerifiedHalfCoverFlatModel_eq_unpruned_of_legal
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed) :
    minVerifiedHalfCoverFlatModel u down spec flatOf grid =
      minVerifiedHalfCoverUnprunedModel u down spec
        (fun K => rowsOfFlat u K (flatOf K)) grid := by
  rw [minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds (spec := spec)
    (flatOf := flatOf) (down := down) (grid := grid) huMax]
  exact minVerifiedHalfCoverModel_eq_unpruned_of_legal (spec := spec)
    (rowsOf := fun K => rowsOfFlat u K (flatOf K)) hu huMax
    (fun K _ _ => rowsOfFlat_length u K (flatOf K)) hbands hspec

/-- 合法输入上扁平表扫描无解当且仅当窗口内没有候选通过覆盖验收。 -/
theorem minVerifiedHalfCoverFlatModel_none_iff
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid : Nat}
    (hu : 0 < u) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed) :
    minVerifiedHalfCoverFlatModel u down spec flatOf grid = none ↔
      ∀ K, 1 ≤ K → K ≤ 128 →
        ¬ DesignVerifiedAcceptModel u down spec
          (fun j => rowsOfFlat u j (flatOf j)) grid K := by
  rw [minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds (spec := spec)
    (flatOf := flatOf) (down := down) (grid := grid) huMax]
  exact minVerifiedHalfCoverModel_none_iff_unpruned_of_legal (spec := spec)
    (rowsOf := fun K => rowsOfFlat u K (flatOf K)) hu huMax
    (fun K _ _ => rowsOfFlat_length u K (flatOf K)) hbands hspec

/-- 合法输入上标准 `design_verified` 成功时扁平表最小验证半长扫描必成功
    且半长不超过标准结果。 -/
theorem minVerifiedHalfCoverFlatModel_some_le_designVerified_some_of_legal
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid K : Nat} {q : QualityModel}
    (hu0 : 0 < u) (hd0 : 0 < down) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hres : designVerifiedModel u down spec
      (fun K => rowsOfFlat u K (flatOf K)) grid = some (K, q)) :
    ∃ M, minVerifiedHalfCoverFlatModel u down spec flatOf grid = some M ∧
      1 ≤ M ∧ M ≤ 128 ∧ M ≤ K ∧
      phasesCanMeetSpecModel u M (rowsOfFlat u M (flatOf M))
        (designToPruneSpec spec) = true ∧
      DesignVerifiedAcceptModel u down spec
        (fun j => rowsOfFlat u j (flatOf j)) grid M := by
  rw [minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds (spec := spec)
    (flatOf := flatOf) (down := down) (grid := grid) huMax]
  exact minVerifiedHalfCoverModel_some_le_designVerified_some_of_legal
    (spec := spec) (rowsOf := fun K => rowsOfFlat u K (flatOf K))
    hu0 hd0 huMax (fun K _ _ => rowsOfFlat_length u K (flatOf K)) hbands hspec hres

/-- 合法输入上扁平表扫描无解推出标准 `design_verified` 无解。 -/
theorem designVerifiedModel_none_of_minVerifiedHalfCoverFlatModel_none
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid : Nat}
    (hu0 : 0 < u) (hd0 : 0 < down) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (hmin : minVerifiedHalfCoverFlatModel u down spec flatOf grid = none) :
    designVerifiedModel u down spec
      (fun K => rowsOfFlat u K (flatOf K)) grid = none := by
  rw [minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds (spec := spec)
    (flatOf := flatOf) (down := down) (grid := grid) huMax] at hmin
  exact designVerifiedModel_none_of_minVerifiedHalfCoverModel_none
    (spec := spec) (rowsOf := fun K => rowsOfFlat u K (flatOf K))
    hu0 hd0 huMax (fun K _ _ => rowsOfFlat_length u K (flatOf K)) hbands hspec hmin

/-- 扁平表扫描成功：返回 `K ∈ 1..=128`，跳过分支未触发，剪枝通过，存在
    完整覆盖驱动与证书检查见证，且窗口内不存在更小的覆盖验收候选。 -/
theorem minVerifiedHalfCoverFlatModel_some_spec
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid K : Nat}
    (hu0 : 0 < u) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (h : minVerifiedHalfCoverFlatModel u down spec flatOf grid = some K) :
    1 ≤ K ∧ K ≤ 128 ∧
      coefficientsTooLarge u K = false ∧
      phasesCanMeetSpecModel u K (rowsOfFlat u K (flatOf K))
        (designToPruneSpec spec) = true ∧
      DesignVerifiedAcceptModel u down spec
        (fun j => rowsOfFlat u j (flatOf j)) grid K ∧
      (∃ n stopN : Nat, ∃ res : CoreResult,
        certifyWithModeCertificate .requestCovering u K
          spec.passbandCycles.scaled f64BandDen spec.f64StopBand
          (rowsOfFlat u K (flatOf K)) grid = some (n, stopN, res) ∧
        (checkSpecModel (certificateOfCore u down K n stopN
          (rowsOfFlat u K (flatOf K)) res) spec).allOk = true) ∧
      ∀ j, 1 ≤ j → j < K →
        ¬ DesignVerifiedAcceptModel u down spec
          (fun j' => rowsOfFlat u j' (flatOf j')) grid j := by
  have hcover : minVerifiedHalfCoverModel u down spec
      (fun j => rowsOfFlat u j (flatOf j)) grid = some K := by
    rw [← minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds
      (spec := spec) (flatOf := flatOf) (down := down) (grid := grid) huMax]
    exact h
  obtain ⟨h1, h2, hprune, hacc, hwit, hfirst⟩ :=
    minVerifiedHalfCoverModel_some_spec
      (spec := spec) (rowsOf := fun j => rowsOfFlat u j (flatOf j))
      (grid := grid) hcover
  refine ⟨h1, h2, coefficientsTooLarge_eq_false_of_bounds huMax h2,
    hprune, hacc, hwit, ?_⟩
  intro j hj1 hjlt hjacc
  have hprj := phasesCanMeetSpecModel_true_of_designAccept
    (spec := spec) (rowsOf := fun j' => rowsOfFlat u j' (flatOf j')) hu0
    (by omega) huMax (by omega) (rowsOfFlat_length u j (flatOf j))
    hbands hspec hjacc
  exact hfirst j hj1 hjlt ⟨hprj, hjacc⟩

/-- 扁平表扫描成功的端到端声音性：返回的 `M` 避开
    `CoefficientsTooLarge`，存在覆盖完整请求频带的证书检查通过，并且对
    实际扁平表切出的每相系数行成立真实通带/阻带频响界。 -/
theorem minVerifiedHalfCoverFlatModel_some_sound
    {u down : Nat} {spec : DesignSpecModel}
    {flatOf : Nat → List ℤ} {grid M : Nat}
    (hu0 : 0 < u) (huMax : u ≤ 2048)
    (hbands : spec.F64BandValid) (hspec : spec.WellFormed)
    (h : minVerifiedHalfCoverFlatModel u down spec flatOf grid = some M) :
    coefficientsTooLarge u M = false ∧
    ∃ n stopN : Nat, ∃ res : CoreResult,
      certifyWithModeCertificate .requestCovering u M
        spec.passbandCycles.scaled f64BandDen spec.f64StopBand
        (rowsOfFlat u M (flatOf M)) grid = some (n, stopN, res) ∧
      (checkSpecModel (certificateOfCore u down M n stopN
        (rowsOfFlat u M (flatOf M)) res) spec).allOk = true ∧
      (∀ p < u, ∀ ω : ℝ,
        |ω| ≤ 2 * Real.pi * spec.passbandCycles.valueReal →
        |‖H M (frac u p) (coeff (rowAt (rowsOfFlat u M (flatOf M)) p)) ω‖ - 1| ≤
            spec.maxPassbandRipple.valueReal ∧
        (match spec.maxPassbandComplexError with
         | none => True
         | some limit =>
             ‖H M (frac u p) (coeff (rowAt (rowsOfFlat u M (flatOf M)) p)) ω - 1‖ ≤
               limit.valueReal)) ∧
      (∀ req, spec.stopband = some req → ∀ q', res.stopQ = some q' →
        ∀ p < u, ∀ ω : ℝ,
          2 * Real.pi * req.cycles.valueReal ≤ |ω| → |ω| ≤ Real.pi →
          ‖H M (frac u p) (coeff (rowAt (rowsOfFlat u M (flatOf M)) p)) ω‖ ≤
            req.maxGain.valueReal) := by
  have hspecScan := minVerifiedHalfCoverFlatModel_some_spec
    (spec := spec) (flatOf := flatOf) (down := down) (grid := grid)
    (K := M) hu0 huMax hbands hspec h
  obtain ⟨_h1, _h2, hskip, _hprune, _hacc, _hwit, _hfirst⟩ := hspecScan
  have hcover : minVerifiedHalfCoverModel u down spec
      (fun j => rowsOfFlat u j (flatOf j)) grid = some M := by
    rw [← minVerifiedHalfCoverFlatModel_eq_coverModel_of_bounds
      (spec := spec) (flatOf := flatOf) (down := down) (grid := grid) huMax]
    exact h
  obtain ⟨n, stopN, res, hfull, hcheck, hbounds⟩ :=
    minVerifiedHalfCoverModel_some_sound
      (spec := spec) (rowsOf := fun j => rowsOfFlat u j (flatOf j))
      (grid := grid) hu0 (rowsOfFlat_length u M (flatOf M)) hbands hspec hcover
  exact ⟨hskip, n, stopN, res, hfull, hcheck, hbounds⟩

end Fir
