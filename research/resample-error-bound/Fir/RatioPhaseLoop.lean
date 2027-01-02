module

public import Fir.RatioI128Bounds
public import Fir.RatioRows
public import Fir.RatioBuild

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `certify_with_mode` 的逐相准备循环模型：

* 扁平系数表 `coeffs: &[i32]` 按 `up` 个相位切成 `rowsOfFlat`，每个相位行
  `rowAt (rowsOfFlat u K flat) p` 继承 `i32` 范围前提；
* `phaseLoop` 建模 `for phase in 0..u { ...? }` 的早退循环，把
  `preparePassPhaseRust` / `prepareStopPhaseRust` 在每一相的结果收集为列表；
* 证明循环返回的成功列表按相索引对应 `Fir.preparePassPhase` /
  `Fir.prepareStopPhase`，并进一步推出已有的
  `passRippleRowsOK` / `passSlopeRowsOK` / `stopQRowsOK` 行谓词。
-/

@[expose] public section

noncomputable section

namespace Fir

private theorem phase_all_range_eq_true_iff {u : Nat} {f : Nat → Bool} :
    (List.range u).all f = true ↔ ∀ p < u, f p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact h p (List.mem_range.mpr hp)
  · intro h p hp
    exact h p (List.mem_range.mp hp)

/-- 扁平 `i32` 系数表的逐项范围前提。 -/
def I32FlatFits (flat : List Int) : Prop :=
  ∀ x ∈ flat, I32Fits x

/-- 通用相位循环：从 `phase` 开始执行 `steps` 次 `f`，任一相返回 `none`
    即提前返回 `none`，否则把结果按顺序追加到 `acc`。 -/
def phaseLoop {α : Type} (f : Nat → Option α) :
    Nat → Nat → List α → Option (List α)
  | 0, _, acc => some acc
  | steps + 1, phase, acc =>
      match f phase with
      | none => none
      | some x => phaseLoop f steps (phase + 1) (acc ++ [x])

/-- 从 `0` 开始跑 `n` 相的循环。 -/
def phaseLoopFromZero {α : Type} (f : Nat → Option α) (n : Nat) :
    Option (List α) :=
  phaseLoop f n 0 []

/-- `phaseLoop` 成功时的精确前缀/尾部结构：输出是 `acc ++ tail`，`tail`
    长度等于步数，且 `tail[k]` 恰为 `f (phase + k)` 的结果。 -/
theorem phaseLoop_spec {α : Type} (f : Nat → Option α) :
    ∀ (steps phase : Nat) (acc : List α) (pps : List α),
      phaseLoop f steps phase acc = some pps →
        ∃ tail : List α, pps = acc ++ tail ∧ tail.length = steps ∧
          ∀ k < steps, ∃ x : α, f (phase + k) = some x ∧ tail[k]? = some x := by
  intro steps
  induction steps with
  | zero =>
      intro phase acc pps h
      have hpps : pps = acc := by
        have hacc : acc = pps := by simpa [phaseLoop] using h
        exact hacc.symm
      refine ⟨[], by simp [hpps], rfl, ?_⟩
      intro k hk
      omega
  | succ steps ih =>
      intro phase acc pps h
      unfold phaseLoop at h
      cases hf : f phase with
      | none => simp [hf] at h
      | some x =>
          simp only [hf] at h
          obtain ⟨tail, hpps, hlen, hget⟩ :=
            ih (phase + 1) (acc ++ [x]) pps h
          refine ⟨x :: tail, ?_, ?_, ?_⟩
          · rw [hpps]
            simp [List.append_assoc]
          · simp [hlen]
          · intro k hk
            cases k with
            | zero =>
                refine ⟨x, ?_, by simp⟩
                simpa using hf
            | succ k =>
                obtain ⟨y, hyf, hyt⟩ := hget k (by omega)
                refine ⟨y, ?_, by simpa using hyt⟩
                have heq : phase + (k + 1) = (phase + 1) + k := by omega
                rw [heq]
                exact hyf

/-- 从零开始循环时的索引化结果：输出长度等于 `n`，且第 `k` 项等于
    `f k` 的成功结果。 -/
theorem phaseLoopFromZero_spec {α : Type} (f : Nat → Option α) {n : Nat}
    {pps : List α} (h : phaseLoopFromZero f n = some pps) :
    pps.length = n ∧
      ∀ k < n, ∃ x : α, f k = some x ∧ pps[k]? = some x := by
  obtain ⟨tail, hpps, hlen, hget⟩ := phaseLoop_spec f n 0 [] pps h
  constructor
  · rw [hpps]
    simpa using hlen
  · intro k hk
    obtain ⟨x, hf, hx⟩ := hget k hk
    refine ⟨x, by simpa using hf, ?_⟩
    rw [hpps]
    simpa using hx

/-- 若每一步都有成功结果，则循环必有某个完整成功输出。 -/
theorem phaseLoop_exists_some_of_forall {α : Type} (f : Nat → Option α) :
    ∀ (steps phase : Nat) (acc : List α),
      (∀ k < steps, ∃ x : α, f (phase + k) = some x) →
      ∃ pps : List α, phaseLoop f steps phase acc = some pps := by
  intro steps
  induction steps with
  | zero =>
      intro phase acc _
      exact ⟨acc, rfl⟩
  | succ steps ih =>
      intro phase acc h
      obtain ⟨x, hx⟩ := h 0 (by omega)
      have hx' : f phase = some x := by simpa using hx
      have htail : ∀ k < steps, ∃ y : α, f ((phase + 1) + k) = some y := by
        intro k hk
        obtain ⟨y, hy⟩ := h (k + 1) (by omega)
        have heq : (phase + 1) + k = phase + (k + 1) := by omega
        rw [heq]
        exact ⟨y, hy⟩
      obtain ⟨pps, hp⟩ := ih (phase + 1) (acc ++ [x]) htail
      refine ⟨pps, ?_⟩
      unfold phaseLoop
      rw [hx']
      exact hp

/-- 扁平系数行按 `rowsOfFlat` 切片后继承逐项 `i32` 范围。 -/
theorem rowsOfFlat_row_i32Fits {u K : Nat} {flat : List Int} {p : Nat}
    (hflat : I32FlatFits flat) (hp : p < u) :
    ∀ x ∈ rowAt (rowsOfFlat u K flat) p, I32Fits x := by
  intro x hx
  rw [rowsOfFlat_rowAt hp] at hx
  exact hflat x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

/-- 扁平 `i32` 表的任一相位未加权行都满足滞后 `i128` 范围前提。 -/
theorem rowsOfFlat_row_autocorr_i128Fits {u K : Nat} {flat : List Int} {p : Nat}
    (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) (hp : p < u) :
    I128AutocorrFits ((rowAt (rowsOfFlat u K flat) p).map i32ToI128) := by
  have hrowLen := rowsOfFlat_row_length hflatLen hp
  have hle : (rowAt (rowsOfFlat u K flat) p).length ≤ 257 := by omega
  exact autocorr_i128Fits_of_i32_row hle (rowsOfFlat_row_i32Fits hflat hp)

/-- 扁平 `i32` 表的任一相位未加权行都满足能量 `i128` 范围前提。 -/
theorem rowsOfFlat_row_energy_i128Fits {u K : Nat} {flat : List Int} {p : Nat}
    (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) (hp : p < u) :
    I128EnergyFits ((rowAt (rowsOfFlat u K flat) p).map i32ToI128) := by
  have hrowLen := rowsOfFlat_row_length hflatLen hp
  have hle : (rowAt (rowsOfFlat u K flat) p).length ≤ 257 := by omega
  exact energy_i128Fits_of_i32_row hle (rowsOfFlat_row_i32Fits hflat hp)

/-- 扁平 `i32` 表的任一相位加权行（权重 `-(u*K*)-phase + u*j`）满足
    加权滞后与能量的 `i128` 范围前提。 -/
theorem rowsOfFlat_row_weighted_i128Fits {u K : Nat} {flat : List Int} {p : Nat}
    (hK : K ≤ 128) (hu : u ≤ 2048)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) (hp : p < u) :
    I128AutocorrFits
        (weightedI128 (u : Int) (passWeightStart u K p)
          ((rowAt (rowsOfFlat u K flat) p).map i32ToI128)) ∧
      I128EnergyFits
        (weightedI128 (u : Int) (passWeightStart u K p)
          ((rowAt (rowsOfFlat u K flat) p).map i32ToI128)) := by
  have hrowLen := rowsOfFlat_row_length hflatLen hp
  have hlenLe : (rowAt (rowsOfFlat u K flat) p).length ≤ 2 * K + 1 := by omega
  exact weighted_i128Fits_of_i32_row (rowsOfFlat_row_i32Fits hflat hp)
    hlenLe hK (by omega) (by omega)

/-- 相位 `phase` 的 Rust `prepare_pass_phase` 循环体。 -/
def preparePassPhaseAt (u K : Nat) (flat : List Int) (b r d : Int)
    (phase : Nat) : Option BigPassPhase :=
  preparePassPhaseRust u K phase (rowAt (rowsOfFlat u K flat) phase) b r d

/-- 相位 `phase` 的 Rust `prepare_stop_phase` 循环体。 -/
def prepareStopPhaseAt (u K : Nat) (flat : List Int) (b r d : Int)
    (phase : Nat) : Option BigPreparedPower :=
  prepareStopPhaseRust (rowAt (rowsOfFlat u K flat) phase) b r d

/-- Rust `certify_with_mode` 的 `for phase in 0..up` 通带准备循环。 -/
def preparePassPhasesRust (u K : Nat) (flat : List Int) (b r d : Int) :
    Option (List BigPassPhase) :=
  phaseLoopFromZero (preparePassPhaseAt u K flat b r d) u

/-- Rust `certify_with_mode` 的 `for phase in 0..up` 阻带准备循环。 -/
def prepareStopPhasesRust (u K : Nat) (flat : List Int) (b r d : Int) :
    Option (List BigPreparedPower) :=
  phaseLoopFromZero (prepareStopPhaseAt u K flat b r d) u

theorem preparePassPhaseRust_exists_some_of_pos
    {u half phase : Nat} {row : List Int} {b r d : Int} (hd : 0 < d) :
    ∃ pp : BigPassPhase,
      preparePassPhaseRust u half phase row b r d = some pp := by
  have hnot : ¬ d ≤ 0 := by omega
  unfold preparePassPhaseRust
  simp [preparePowerBig, hnot]

theorem prepareStopPhaseRust_exists_some_of_pos
    {row : List Int} {b r d : Int} (hd : 0 < d) :
    ∃ pp : BigPreparedPower,
      prepareStopPhaseRust row b r d = some pp := by
  have hnot : ¬ d ≤ 0 := by omega
  unfold prepareStopPhaseRust
  simp [preparePowerBig, hnot]

theorem preparePassPhasesRust_sound
    {u K : Nat} {flat : List Int} {b r d : Int} {pps : List BigPassPhase}
    (hu : u ≤ 2048) (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat)
    (h : preparePassPhasesRust u K flat b r d = some pps) :
    ∀ p < u, ∃ pp : BigPassPhase, pps[p]? = some pp ∧
      Fir.preparePassPhase u K p (rowAt (rowsOfFlat u K flat) p) b r d =
        some pp.toPreparedPassPhase := by
  intro p hp
  have hspec := phaseLoopFromZero_spec (preparePassPhaseAt u K flat b r d) h
  obtain ⟨pp, hf, hget⟩ := hspec.2 p hp
  have hf' : preparePassPhaseRust u K p (rowAt (rowsOfFlat u K flat) p) b r d =
      some pp := hf
  refine ⟨pp, hget, ?_⟩
  exact preparePassPhaseRust_preparePassPhase_of_i32_row
    (rowsOfFlat_row_i32Fits hflat hp)
    (by rw [rowsOfFlat_row_length hflatLen hp]) hK (by omega) (by omega) hf'

theorem prepareStopPhasesRust_sound
    {u K : Nat} {flat : List Int} {b r d : Int} {pps : List BigPreparedPower}
    (_hu : u ≤ 2048) (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat)
    (h : prepareStopPhasesRust u K flat b r d = some pps) :
    ∀ p < u, ∃ pp : BigPreparedPower, pps[p]? = some pp ∧
      Fir.prepareStopPhase (rowAt (rowsOfFlat u K flat) p) b r d =
        some pp.toPreparedPower := by
  intro p hp
  have hspec := phaseLoopFromZero_spec (prepareStopPhaseAt u K flat b r d) h
  obtain ⟨pp, hf, hget⟩ := hspec.2 p hp
  have hf' : prepareStopPhaseRust (rowAt (rowsOfFlat u K flat) p) b r d =
      some pp := hf
  refine ⟨pp, hget, ?_⟩
  have hrowLen := rowsOfFlat_row_length hflatLen hp
  exact prepareStopPhaseRust_prepareStopPhase_of_i32_row
    (rowsOfFlat_row_i32Fits hflat hp) (by omega) hf'

theorem preparePassPhasesRust_passRippleRowsOK
    {u K : Nat} {flat : List Int} {b r d : Int} {pps : List BigPassPhase}
    {ripple : Nat}
    (hu : u ≤ 2048) (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat)
    (h : preparePassPhasesRust u K flat b r d = some pps)
    (hlen : ∀ p < u, (rowAt (rowsOfFlat u K flat) p).length = 2 * K + 1)
    (hsum : ∀ p < u, (rowAt (rowsOfFlat u K flat) p).sum = (1073741824 : Int))
    (hok : ∀ p < u, ∃ pp : BigPassPhase, pps[p]? = some pp ∧
      pp.ripple.toPreparedPower.ok
        ((1073741824 : Int) * (1073741824 : Int))
        ((1073741824 : Int) * (1073741824 : Int)) (ripple : Int) = true) :
    passRippleRowsOK u K (rowsOfFlat u K flat) b r d ripple = true := by
  unfold passRippleRowsOK
  rw [phase_all_range_eq_true_iff]
  intro p hp
  obtain ⟨pp, hget, hprep⟩ := preparePassPhasesRust_sound hu hK hflatLen hflat h p hp
  obtain ⟨qq, hqqget, hqqok⟩ := hok p hp
  have hsame : pp = qq := by
    rw [hget] at hqqget
    exact Option.some.inj hqqget
  subst hsame
  have hrowlen := hlen p hp
  have hrowsum := hsum p hp
  have hok' : pp.ripple.toPreparedPower.ok
      ((1073741824 : Int) * (1073741824 : Int))
      ((1073741824 : Int) * (1073741824 : Int)) (ripple : Int) = true := hqqok
  simp only [hrowlen, hrowsum, decide_true, Bool.true_and, hprep]
  simpa [BigPassPhase.toPreparedPassPhase] using hok'

theorem preparePassPhasesRust_passSlopeRowsOK
    {u K : Nat} {flat : List Int} {b r d : Int} {pps : List BigPassPhase}
    {slope : Nat}
    (hu : u ≤ 2048) (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat)
    (h : preparePassPhasesRust u K flat b r d = some pps)
    (hok : ∀ p < u, ∃ pp : BigPassPhase, pps[p]? = some pp ∧
      pp.slope.toPreparedPower.ok 0
        (((u : Int) * (1073741824 : Int)) * ((u : Int) * (1073741824 : Int)))
        ((slope : Int) * (slope : Int)) = true) :
    passSlopeRowsOK u K (rowsOfFlat u K flat) b r d slope = true := by
  unfold passSlopeRowsOK
  rw [phase_all_range_eq_true_iff]
  intro p hp
  obtain ⟨pp, hget, hprep⟩ := preparePassPhasesRust_sound hu hK hflatLen hflat h p hp
  obtain ⟨qq, hqqget, hqqok⟩ := hok p hp
  have hsame : pp = qq := by
    rw [hget] at hqqget
    exact Option.some.inj hqqget
  subst hsame
  simp only [hprep]
  simpa [BigPassPhase.toPreparedPassPhase] using hqqok

theorem prepareStopPhasesRust_stopQRowsOK
    {u K : Nat} {flat : List Int} {b r d : Int} {pps : List BigPreparedPower}
    {q : Nat}
    (hu : u ≤ 2048) (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat)
    (h : prepareStopPhasesRust u K flat b r d = some pps)
    (hok : ∀ p < u, ∃ pp : BigPreparedPower, pps[p]? = some pp ∧
      pp.toPreparedPower.ok 0
        ((1073741824 : Int) * (1073741824 : Int))
        ((q : Int) * (q : Int)) = true) :
    stopQRowsOK u (rowsOfFlat u K flat) b r d q = true := by
  unfold stopQRowsOK
  rw [phase_all_range_eq_true_iff]
  intro p hp
  obtain ⟨pp, hget, hprep⟩ := prepareStopPhasesRust_sound hu hK hflatLen hflat h p hp
  obtain ⟨qq, hqqget, hqqok⟩ := hok p hp
  have hsame : pp = qq := by
    rw [hget] at hqqget
    exact Option.some.inj hqqget
  subst hsame
  simp only [hprep]
  exact hqqok
