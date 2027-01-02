module

public import Fir.RatioBigIntLags
public import Fir.RatioPreparedPower

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `cert.rs` 中 `prepare_stop_phase` 与 `prepare_pass_phase` 的源码级模型：

* `prepare_stop_phase(row: &[i32], b, r, d)` 把 `i32` 行转换为 `i128`，调用
  `autocorr_lags_i128` / `energy0_i128`，经 `lags_to_big` 与
  `BigInt::from_i128` 交给 `PreparedPower::prepare`；
* `prepare_pass_phase(up, half, phase, row, b, r, d)` 在纹波 `PreparedPower`
  之外，再按权重 `-(up*half)-phase + up*j` 构造加权行并准备斜率
  `PreparedPower`。

模型用 `List Int` 表示 `Vec<i32>` / `Vec<i128>` 的数学值，用 `I128Fits` 记录
不发生机器 `i128` 溢出的前提（所有参与转换的滞后与能量均落在有符号 128 位
范围），并把结果桥接到 `Fir.prepareStopPhase` / `Fir.preparePassPhase` 以及
`stopOKG` / `passOKG`。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 有符号 `i32` 的数学范围（以 `Int` 表示）。 -/
def I32Fits (x : Int) : Prop :=
  -((2 : Int) ^ 31) ≤ x ∧ x < (2 : Int) ^ 31

/-- 有符号 `i128` 的数学范围（以 `Int` 表示）。 -/
def I128Fits (z : Int) : Prop :=
  -((2 : Int) ^ 127) ≤ z ∧ z < (2 : Int) ^ 127

/-- Rust `i128::from(x)` 对 `i32` 输入的数学模型（宽化转换保真）。 -/
def i32ToI128 (x : Int) : Int := x

/-- Rust `prepare_pass_phase` 的权重起点
    `-(i64::from(up) * half as i64) - i64::from(phase)`。 -/
def passWeightStart (up half phase : Nat) : Int :=
  -((up : Int) * (half : Int)) - (phase : Int)

/-- Rust `weighted_row.iter().enumerate().map(...)` 的权重递推：首项权重为
    `start`，以后每项增加 `step`，并把系数乘以当前权重。 -/
def weightedI128 (step : Int) : Int → List Int → List Int
  | _, [] => []
  | w, x :: xs => (x * w) :: weightedI128 step (w + step) xs

/-- Rust `prepare_stop_phase` 在 `i128` / `BigInt` 侧的结果模型。 -/
def prepareStopPhaseRust (row : List Int) (b r d : Int) : Option BigPreparedPower :=
  let xs := row.map i32ToI128
  preparePowerBig b r d
    (lagsToBigRust (autocorrLagsRust xs))
    (energyToBigRust xs)

/-- Rust `prepare_pass_phase` 的两个 `BigInt` 准备结果。 -/
structure BigPassPhase where
  ripple : BigPreparedPower
  slope : BigPreparedPower

/-- 投影到 `Fir.RatioPreparedPower` 的整数证书状态。 -/
def BigPassPhase.toPreparedPassPhase (pp : BigPassPhase) : PreparedPassPhase :=
  ⟨pp.ripple.toPreparedPower, pp.slope.toPreparedPower⟩

/-- Rust `prepare_pass_phase` 在 `i128` / `BigInt` 侧的结果模型。 -/
def preparePassPhaseRust (u half phase : Nat) (row : List Int) (b r d : Int) :
    Option BigPassPhase :=
  let xs := row.map i32ToI128
  match preparePowerBig b r d
      (lagsToBigRust (autocorrLagsRust xs))
      (energyToBigRust xs) with
  | none => none
  | some ripple =>
      let ys := weightedI128 (u : Int) (passWeightStart u half phase) xs
      match preparePowerBig b r d
          (lagsToBigRust (autocorrLagsRust ys))
          (energyToBigRust ys) with
      | none => none
      | some slope => some ⟨ripple, slope⟩

/-- 某行经 `autocorr_lags_i128` 得到的全部滞后值都落在 `i128` 范围内。 -/
def I128AutocorrFits (xs : List Int) : Prop :=
  ∀ z ∈ autocorrLagsRust xs, I128Fits z

/-- 某行经 `energy0_i128` 得到的能量落在 `i128` 范围内。 -/
def I128EnergyFits (xs : List Int) : Prop :=
  I128Fits (energy0Rust xs)

private theorem bigBase_pow_four : bigBase ^ 4 = 2 ^ 128 := by
  norm_num [bigBase]

theorem i128Fits_natAbs_lt_bigBase_pow4 {z : Int} (hz : I128Fits z) :
    z.natAbs < bigBase ^ 4 := by
  rw [bigBase_pow_four]
  unfold I128Fits at hz
  have hlow := hz.1
  have hhigh := hz.2
  have hp1 : ((2 : Nat) ^ 127 : Int) = (2 : Int) ^ 127 := by norm_num
  have hp2 : ((2 : Nat) ^ 128 : Int) = (2 : Int) ^ 128 := by norm_num
  have hpow : (2 : Int) ^ 127 < (2 : Int) ^ 128 := by norm_num
  cases z with
  | ofNat n =>
      have hn : (n : Int) < (2 : Int) ^ 127 := hhigh
      have hn' : (n : Int) < ((2 : Nat) ^ 127 : Int) := by simpa [hp1] using hn
      have hn'' : n < (2 : Nat) ^ 127 := Int.ofNat_lt.mp hn'
      show n < 2 ^ 128
      omega
  | negSucc n =>
      rw [Int.negSucc_eq] at hlow
      have hle : (n : Int) + 1 ≤ (2 : Int) ^ 127 := by omega
      have hle' : ((n + 1 : Nat) : Int) ≤ ((2 : Nat) ^ 127 : Int) := by
        simpa [hp1, Nat.cast_add, Nat.cast_one] using hle
      have hnat : n + 1 ≤ (2 : Nat) ^ 127 := Int.ofNat_le.mp hle'
      show n.succ < 2 ^ 128
      omega

theorem i32Fits_toI128 {x : Int} (hx : I32Fits x) : I128Fits (i32ToI128 x) := by
  unfold I128Fits i32ToI128
  have h1 := hx.1
  have h2 := hx.2
  have hp : (2 : Int) ^ 31 < (2 : Int) ^ 127 := by norm_num
  constructor <;> omega

private theorem map_i32ToI128 (row : List Int) :
    row.map i32ToI128 = row := by
  change row.map id = row
  exact List.map_id row

theorem weightedI128_eq_weighted (step start : Int) (row : List Int) :
    weightedI128 step start row = Fir.weighted step start row := by
  induction row generalizing start with
  | nil => rfl
  | cons x xs ih =>
      simp only [weightedI128, Fir.weighted, List.cons.injEq]
      constructor
      · rw [Int.mul_comm]
      · exact ih (start + step)

theorem weightedI128_map_i32ToI128 (step start : Int) (row : List Int) :
    weightedI128 step start (row.map i32ToI128) =
      weightedI128 step start row := by
  rw [map_i32ToI128]

theorem preparePowerBig_i128Fits_preparePower
    {row : List Int} {b r d : Int} {pp : BigPreparedPower}
    (hlags : I128AutocorrFits row)
    (henergy : I128EnergyFits row)
    (h : preparePowerBig b r d
      (lagsToBigRust (autocorrLagsRust row)) (energyToBigRust row) = some pp) :
    Fir.preparePower b r d row = some pp.toPreparedPower := by
  have hlags' : ∀ z ∈ autocorrLagsRust row, z.natAbs < bigBase ^ 4 :=
    fun z hz => i128Fits_natAbs_lt_bigBase_pow4 (hlags z hz)
  have henergy' : (energy0Rust row).natAbs < bigBase ^ 4 :=
    i128Fits_natAbs_lt_bigBase_pow4 henergy
  exact preparePowerBig_autocorr_preparePower hlags' henergy' h

theorem prepareStopPhaseRust_prepareStopPhase
    {row : List Int} {b r d : Int} {pp : BigPreparedPower}
    (hlags : I128AutocorrFits (row.map i32ToI128))
    (henergy : I128EnergyFits (row.map i32ToI128))
    (h : prepareStopPhaseRust row b r d = some pp) :
    Fir.prepareStopPhase row b r d = some pp.toPreparedPower := by
  unfold prepareStopPhaseRust at h
  have hprep := preparePowerBig_i128Fits_preparePower
    (row := row.map i32ToI128) (b := b) (r := r) (d := d) (pp := pp)
    hlags henergy h
  simpa [Fir.prepareStopPhase, map_i32ToI128] using hprep

theorem preparePassPhaseRust_preparePassPhase
    {u half phase : Nat} {row : List Int} {b r d : Int} {pp : BigPassPhase}
    (hrippleLags : I128AutocorrFits (row.map i32ToI128))
    (hrippleEnergy : I128EnergyFits (row.map i32ToI128))
    (hslopeLags : I128AutocorrFits
      (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)))
    (hslopeEnergy : I128EnergyFits
      (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)))
    (h : preparePassPhaseRust u half phase row b r d = some pp) :
    Fir.preparePassPhase u half phase row b r d =
      some pp.toPreparedPassPhase := by
  unfold preparePassPhaseRust at h
  cases hrip : preparePowerBig b r d
      (lagsToBigRust (autocorrLagsRust (row.map i32ToI128)))
      (energyToBigRust (row.map i32ToI128)) with
  | none => simp [hrip] at h
  | some ripple =>
      cases hslp : preparePowerBig b r d
          (lagsToBigRust (autocorrLagsRust
            (weightedI128 (u : Int) (passWeightStart u half phase)
              (row.map i32ToI128))))
          (energyToBigRust
            (weightedI128 (u : Int) (passWeightStart u half phase)
              (row.map i32ToI128))) with
      | none => simp [hrip, hslp] at h
      | some slope =>
          simp only [hrip, hslp, Option.some.injEq] at h
          have hripPrep : Fir.preparePower b r d row = some ripple.toPreparedPower := by
            have hp := preparePowerBig_i128Fits_preparePower
              (row := row.map i32ToI128) (b := b) (r := r) (d := d)
              (pp := ripple) hrippleLags hrippleEnergy hrip
            simpa [map_i32ToI128] using hp
          have hys : weightedI128 (u : Int) (passWeightStart u half phase)
              (row.map i32ToI128) =
              Fir.weighted (u : Int)
                (-((u : Int) * (half : Int)) - (phase : Int)) row := by
            rw [weightedI128_eq_weighted]
            simp [map_i32ToI128, passWeightStart]
          have hslpPrep : Fir.preparePower b r d
              (Fir.weighted (u : Int)
                (-((u : Int) * (half : Int)) - (phase : Int)) row) =
              some slope.toPreparedPower := by
            have hp := preparePowerBig_i128Fits_preparePower
              (row := weightedI128 (u : Int) (passWeightStart u half phase)
                (row.map i32ToI128)) (b := b) (r := r) (d := d)
              (pp := slope) hslopeLags hslopeEnergy hslp
            rw [hys] at hp
            exact hp
          have hpp : pp = ⟨ripple, slope⟩ := h.symm
          subst hpp
          simp only [BigPassPhase.toPreparedPassPhase, Fir.preparePassPhase,
            hripPrep, hslpPrep, Option.some.injEq]

theorem i32RowFits_toI128 {row : List Int}
    (h : ∀ x ∈ row, I32Fits x) :
    ∀ y ∈ row.map i32ToI128, I128Fits y := by
  intro y hy
  rw [List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩
  exact i32Fits_toI128 (h x hx)

theorem preparePowerBig_eq_none_iff (b r d : Int) (lags : List BigIntModel)
    (energy : BigIntModel) :
    preparePowerBig b r d lags energy = none ↔ d ≤ 0 := by
  unfold preparePowerBig
  by_cases hd : d ≤ 0
  · simp [hd]
  · simp [hd]

theorem preparePowerBig_eq_some_pos
    {b r d : Int} {lags : List BigIntModel} {energy : BigIntModel}
    {pp : BigPreparedPower}
    (h : preparePowerBig b r d lags energy = some pp) : 0 < d := by
  by_contra hnot
  have hle : d ≤ 0 := by omega
  have hnone := (preparePowerBig_eq_none_iff b r d lags energy).mpr hle
  rw [hnone] at h
  simp at h

theorem prepareStopPhaseRust_eq_none_iff (row : List Int) (b r d : Int) :
    prepareStopPhaseRust row b r d = none ↔ d ≤ 0 := by
  unfold prepareStopPhaseRust
  exact preparePowerBig_eq_none_iff b r d _ _

private theorem prepareStopPhaseRust_some_pos
    {row : List Int} {b r d : Int} {pp : BigPreparedPower}
    (h : prepareStopPhaseRust row b r d = some pp) : 0 < d := by
  unfold prepareStopPhaseRust at h
  exact preparePowerBig_eq_some_pos h

theorem preparePassPhaseRust_eq_none_iff (u half phase : Nat)
    (row : List Int) (b r d : Int) :
    preparePassPhaseRust u half phase row b r d = none ↔ d ≤ 0 := by
  unfold preparePassPhaseRust
  by_cases hd : d ≤ 0
  · have hrip : preparePowerBig b r d
        (lagsToBigRust (autocorrLagsRust (row.map i32ToI128)))
        (energyToBigRust (row.map i32ToI128)) = none :=
      (preparePowerBig_eq_none_iff b r d _ _).mpr hd
    simp [hrip, hd]
  · have hdpos : 0 < d := by omega
    have hnone : ∀ (lags : List BigIntModel) (energy : BigIntModel),
        preparePowerBig b r d lags energy ≠ none := by
      intro lags energy h
      have := (preparePowerBig_eq_none_iff b r d lags energy).mp h
      omega
    cases hrip : preparePowerBig b r d
        (lagsToBigRust (autocorrLagsRust (row.map i32ToI128)))
        (energyToBigRust (row.map i32ToI128)) with
    | none => exact (hnone _ _ hrip).elim
    | some ripple =>
        cases hslp : preparePowerBig b r d
            (lagsToBigRust (autocorrLagsRust
              (weightedI128 (u : Int) (passWeightStart u half phase)
                (row.map i32ToI128))))
            (energyToBigRust
              (weightedI128 (u : Int) (passWeightStart u half phase)
                (row.map i32ToI128))) with
        | none => exact (hnone _ _ hslp).elim
        | some slope => simp [hrip, hslp, hd]

private theorem preparePassPhaseRust_some_pos
    {u half phase : Nat} {row : List Int} {b r d : Int}
    {pp : BigPassPhase}
    (h : preparePassPhaseRust u half phase row b r d = some pp) : 0 < d := by
  by_contra hnot
  have hle : d ≤ 0 := by omega
  have hnone := (preparePassPhaseRust_eq_none_iff u half phase row b r d).mpr hle
  rw [hnone] at h
  simp at h

theorem prepareStopPhaseRust_stopOKG
    {row : List Int} {b r d : Int} {q : Nat} {pp : BigPreparedPower}
    (hlags : I128AutocorrFits (row.map i32ToI128))
    (henergy : I128EnergyFits (row.map i32ToI128))
    (h : prepareStopPhaseRust row b r d = some pp)
    (hok : pp.toPreparedPower.ok 0
      ((1073741824 : Int) * (1073741824 : Int))
      ((q : Int) * (q : Int)) = true) :
    stopOKG b r d q row = true := by
  have hd := prepareStopPhaseRust_some_pos h
  have hprep := prepareStopPhaseRust_prepareStopPhase hlags henergy h
  exact prepareStopPhase_stopOKG hd hprep hok

theorem preparePassPhaseRust_passOKG
    {u half phase ripple slope : Nat} {row : List Int} {b r d : Int}
    {pp : BigPassPhase}
    (hrippleLags : I128AutocorrFits (row.map i32ToI128))
    (hrippleEnergy : I128EnergyFits (row.map i32ToI128))
    (hslopeLags : I128AutocorrFits
      (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)))
    (hslopeEnergy : I128EnergyFits
      (weightedI128 (u : Int) (passWeightStart u half phase) (row.map i32ToI128)))
    (hlen : row.length = 2 * half + 1)
    (hsum : row.sum = (1073741824 : Int))
    (h : preparePassPhaseRust u half phase row b r d = some pp)
    (hrip : pp.ripple.toPreparedPower.ok
      ((1073741824 : Int) * (1073741824 : Int))
      ((1073741824 : Int) * (1073741824 : Int)) (ripple : Int) = true)
    (hslp : pp.slope.toPreparedPower.ok 0
      (((u : Int) * (1073741824 : Int)) * ((u : Int) * (1073741824 : Int)))
      ((slope : Int) * (slope : Int)) = true) :
    passOKG u half b r d ripple slope phase row = true := by
  have hd := preparePassPhaseRust_some_pos h
  have hprep := preparePassPhaseRust_preparePassPhase
    hrippleLags hrippleEnergy hslopeLags hslopeEnergy h
  exact preparePassPhase_passOKG hd hlen hsum hprep hrip hslp
