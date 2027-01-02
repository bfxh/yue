module

public import Fir.RatioPhaseLoop

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
`certify_with_mode` 的失败分支与 DC 和检查循环模型：

* 把通用相位循环的失败条件精确刻画为存在某一相返回 `none`
  （`phaseLoop_eq_none_iff` / `phaseLoopFromZero_eq_none_iff`），并在
  `up > 0` 时得到 `preparePassPhasesRust ... = none ↔ d ≤ 0` 与
  `prepareStopPhasesRust ... = none ↔ d ≤ 0`；
* 建模 Rust 中 `for phase in 0..up` 的 DC 和循环：每相行经 `i64` 累加器
  `i64SumRust`，与 `expected_dc = 1073741824` 比较，任一相不等即返回 `None`；
* 证明在长度 ≤257 且逐项 `i32` 范围的相行上，`i64` 和不会溢出并等于行和，
  从而 `dcRowsCheckRust` 等价于所有相行的 `List.sum = 1073741824`；
* 将 DC 检查和通带相位准备循环组合为 `certifyRowsStageRust`，给出其
  `some ()` / `none` 的精确条件。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 有符号 `i64` 的数学范围（以 `Int` 表示）。 -/
abbrev I64Fits (z : Int) : Prop :=
  -((2 : Int) ^ 63) ≤ z ∧ z < (2 : Int) ^ 63

private theorem dc_cast_pow_two (n : Nat) :
    (((2 : Nat) ^ n : Nat) : Int) = (2 : Int) ^ n := by
  norm_num

theorem i64Fits_of_natAbs_lt {z : Int} (h : z.natAbs < 2 ^ 63) : I64Fits z := by
  unfold I64Fits
  have hcast : ((z.natAbs : Nat) : Int) < ((2 : Nat) ^ 63 : Int) := by
    exact_mod_cast h
  have hpow : ((2 : Nat) ^ 63 : Int) = (2 : Int) ^ 63 := dc_cast_pow_two 63
  rw [hpow] at hcast
  rcases Int.natAbs_eq z with hz | hz
  · rw [hz]
    constructor <;> omega
  · rw [hz]
    constructor <;> omega

/-- Rust `sum` 的 `i64` 加法单步：结果必须仍在 `i64` 范围内。 -/
def i64AddRust (a b : Int) : Option Int :=
  let s := a + b
  if I64Fits s then some s else none

theorem i64AddRust_eq_some_of_fits {a b : Int} (h : I64Fits (a + b)) :
    i64AddRust a b = some (a + b) := by
  unfold i64AddRust
  dsimp only
  split
  · rfl
  · rename_i hn
    exact (hn h).elim

/-- 按 `coeffs.iter().map(i64::from).sum()` 的左折叠顺序建模 `i64` 累加。 -/
def i64SumGo : List Int → Int → Option Int
  | [], acc => some acc
  | x :: xs, acc =>
      match i64AddRust acc x with
      | none => none
      | some next => i64SumGo xs next

/-- 从零累加一行系数。 -/
def i64SumRust (xs : List Int) : Option Int :=
  i64SumGo xs 0

/-- 行系数和的数学值（与 `List.sum` 相同）。 -/
def sumIntRust : List Int → Int
  | [] => 0
  | x :: xs => x + sumIntRust xs

theorem sumIntRust_eq_list_sum (xs : List Int) : sumIntRust xs = xs.sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [sumIntRust, ih]

/-- 若每一项绝对值 ≤ `B` 且总长度上界保证任一前缀不越过 `i64`，则
    `i64SumGo` 不溢出并等于 `acc + sumIntRust xs`。 -/
theorem i64SumGo_eq_some_of_bound (xs : List Int) (acc : Int) (B : Nat)
    (hx : ∀ x ∈ xs, x.natAbs ≤ B)
    (hbound : acc.natAbs + xs.length * B < 2 ^ 63) :
    i64SumGo xs acc = some (acc + sumIntRust xs) := by
  induction xs generalizing acc with
  | nil =>
      simp [i64SumGo, sumIntRust]
  | cons x xs ih =>
      have hxmem : x.natAbs ≤ B := hx x (by simp)
      have hxs : ∀ y ∈ xs, y.natAbs ≤ B := by
        intro y hy
        exact hx y (by simp [hy])
      have hbound' : (acc + x).natAbs + xs.length * B < 2 ^ 63 := by
        have hle : (acc + x).natAbs ≤ acc.natAbs + x.natAbs :=
          Int.natAbs_add_le acc x
        have hlen : (x :: xs).length = xs.length + 1 := rfl
        have hmul : (xs.length + 1) * B = xs.length * B + B :=
          Nat.succ_mul xs.length B
        have hb : acc.natAbs + (xs.length * B + B) < 2 ^ 63 := by
          simpa [hlen, hmul] using hbound
        omega
      have hstep : (acc + x).natAbs < 2 ^ 63 := by
        have hle : (acc + x).natAbs ≤ acc.natAbs + x.natAbs :=
          Int.natAbs_add_le acc x
        have hlen : (x :: xs).length = xs.length + 1 := rfl
        have hmul : (xs.length + 1) * B = xs.length * B + B :=
          Nat.succ_mul xs.length B
        have hb : acc.natAbs + (xs.length * B + B) < 2 ^ 63 := by
          simpa [hlen, hmul] using hbound
        have hxle : x.natAbs ≤ B := hxmem
        omega
      have hadd : i64AddRust acc x = some (acc + x) :=
        i64AddRust_eq_some_of_fits (i64Fits_of_natAbs_lt hstep)
      rw [i64SumGo]
      simp only [hadd]
      rw [ih (acc + x) hxs hbound']
      simp [sumIntRust, Int.add_assoc]

/-- 行级 `i64` 和的不溢出充分条件。 -/
theorem i64SumRust_eq_some_of_bound (xs : List Int) (B : Nat)
    (hx : ∀ x ∈ xs, x.natAbs ≤ B)
    (hbound : xs.length * B < 2 ^ 63) :
    i64SumRust xs = some (sumIntRust xs) := by
  have h := i64SumGo_eq_some_of_bound xs 0 B hx (by simpa using hbound)
  simpa [i64SumRust] using h

/-- 长度 ≤257 的 `i32` 行经 `i64` 累加不溢出，结果等于行和。 -/
theorem i64SumRust_eq_some_sum_of_i32_row {row : List Int}
    (hlen : row.length ≤ 257)
    (hrow : ∀ x ∈ row, I32Fits x) :
    i64SumRust row = some row.sum := by
  have hle : row.length * (2 ^ 31) ≤ 257 * (2 ^ 31) :=
    Nat.mul_le_mul_right (2 ^ 31) hlen
  have hbig : 257 * (2 ^ 31) < 2 ^ 63 := by norm_num
  have hbound : row.length * (2 ^ 31) < 2 ^ 63 :=
    Nat.lt_of_le_of_lt hle hbig
  have h := i64SumRust_eq_some_of_bound row (2 ^ 31)
    (fun x hx => i32Fits_natAbs_le (hrow x hx)) hbound
  rw [h, sumIntRust_eq_list_sum]

/-- 通用循环失败条件：`phaseLoop` 返回 `none` 当且仅当区间内有某一相返回 `none`。 -/
theorem phaseLoop_eq_none_iff {α : Type} (f : Nat → Option α) :
    ∀ (steps phase : Nat) (acc : List α),
      phaseLoop f steps phase acc = none ↔
        ∃ k < steps, f (phase + k) = none := by
  intro steps
  induction steps with
  | zero =>
      intro phase acc
      simp [phaseLoop]
  | succ steps ih =>
      intro phase acc
      unfold phaseLoop
      cases hf : f phase with
      | none =>
          constructor
          · intro _
            exact ⟨0, by omega, by simpa using hf⟩
          · intro _
            simp [hf]
      | some x =>
          simp only [hf]
          rw [ih (phase + 1) (acc ++ [x])]
          constructor
          · rintro ⟨k, hk, hknone⟩
            refine ⟨k + 1, by omega, ?_⟩
            have heq : phase + (k + 1) = (phase + 1) + k := by omega
            rw [heq]
            exact hknone
          · rintro ⟨k, hk, hknone⟩
            cases k with
            | zero =>
                simp at hknone
                rw [hf] at hknone
                simp at hknone
            | succ k' =>
                refine ⟨k', by omega, ?_⟩
                have heq : (phase + 1) + k' = phase + (k' + 1) := by omega
                rw [heq]
                exact hknone

/-- 从零开始循环的失败条件。 -/
theorem phaseLoopFromZero_eq_none_iff {α : Type} (f : Nat → Option α) (n : Nat) :
    phaseLoopFromZero f n = none ↔ ∃ k < n, f k = none := by
  unfold phaseLoopFromZero
  rw [phaseLoop_eq_none_iff]
  constructor
  · rintro ⟨k, hk, hknone⟩
    exact ⟨k, hk, by simpa using hknone⟩
  · rintro ⟨k, hk, hknone⟩
    exact ⟨k, hk, by simpa using hknone⟩

/-- 在 `up > 0` 时，通带相位准备循环返回 `none` 当且仅当 `d ≤ 0`。 -/
theorem preparePassPhasesRust_eq_none_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    preparePassPhasesRust u K flat b r d = none ↔ d ≤ 0 := by
  unfold preparePassPhasesRust
  rw [phaseLoopFromZero_eq_none_iff]
  constructor
  · rintro ⟨k, _hk, hkf⟩
    exact (preparePassPhaseRust_eq_none_iff u K k
      (rowAt (rowsOfFlat u K flat) k) b r d).mp hkf
  · intro hd
    refine ⟨0, hu, ?_⟩
    exact (preparePassPhaseRust_eq_none_iff u K 0
      (rowAt (rowsOfFlat u K flat) 0) b r d).mpr hd

/-- 在 `up > 0` 时，阻带相位准备循环返回 `none` 当且仅当 `d ≤ 0`。 -/
theorem prepareStopPhasesRust_eq_none_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    prepareStopPhasesRust u K flat b r d = none ↔ d ≤ 0 := by
  unfold prepareStopPhasesRust
  rw [phaseLoopFromZero_eq_none_iff]
  constructor
  · rintro ⟨k, _hk, hkf⟩
    exact (prepareStopPhaseRust_eq_none_iff
      (rowAt (rowsOfFlat u K flat) k) b r d).mp hkf
  · intro hd
    refine ⟨0, hu, ?_⟩
    exact (prepareStopPhaseRust_eq_none_iff
      (rowAt (rowsOfFlat u K flat) 0) b r d).mpr hd

/-- `up > 0` 时通带准备循环存在成功输出的精确条件。 -/
theorem preparePassPhasesRust_exists_some_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    (∃ pps : List BigPassPhase,
      preparePassPhasesRust u K flat b r d = some pps) ↔ 0 < d := by
  constructor
  · rintro ⟨pps, hpps⟩
    by_contra hnot
    have hle : d ≤ 0 := by omega
    have hnone := (preparePassPhasesRust_eq_none_iff (u := u) (K := K) (flat := flat) (b := b) (r := r) (d := d) hu).mpr hle
    rw [hnone] at hpps
    simp at hpps
  · intro hd
    have hnot : ¬ d ≤ 0 := by omega
    cases h : preparePassPhasesRust u K flat b r d with
    | none => exact False.elim (hnot ((preparePassPhasesRust_eq_none_iff hu).mp h))
    | some pps => exact ⟨pps, rfl⟩

/-- `up > 0` 时阻带准备循环存在成功输出的精确条件。 -/
theorem prepareStopPhasesRust_exists_some_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    (∃ pps : List BigPreparedPower,
      prepareStopPhasesRust u K flat b r d = some pps) ↔ 0 < d := by
  constructor
  · rintro ⟨pps, hpps⟩
    by_contra hnot
    have hle : d ≤ 0 := by omega
    have hnone := (prepareStopPhasesRust_eq_none_iff (u := u) (K := K)
      (flat := flat) (b := b) (r := r) (d := d) hu).mpr hle
    rw [hnone] at hpps
    simp at hpps
  · intro hd
    have hnot : ¬ d ≤ 0 := by omega
    cases h : prepareStopPhasesRust u K flat b r d with
    | none => exact False.elim (hnot ((prepareStopPhasesRust_eq_none_iff hu).mp h))
    | some pps => exact ⟨pps, rfl⟩

/-- 单个相位的 DC 和检查：`i64` 和成功且等于期望值。 -/
def dcRowCheckRust (u K : Nat) (flat : List Int) (expected : Int)
    (phase : Nat) : Bool :=
  decide (i64SumRust (rowAt (rowsOfFlat u K flat) phase) = some expected)

/-- `for phase in 0..up` 的 DC 和检查循环：所有相都等于 `expected` 才为真。 -/
def dcRowsCheckRust (u K : Nat) (flat : List Int) (expected : Int) : Bool :=
  (List.range u).all fun phase => dcRowCheckRust u K flat expected phase

/-- DC 和循环的控制流返回值：全部通过为 `some ()`，任一相不匹配为 `none`。 -/
def dcLoopRust (u K : Nat) (flat : List Int) (expected : Int) : Option Unit :=
  if dcRowsCheckRust u K flat expected then some () else none

private theorem dc_all_range_eq_true_iff {u : Nat} {f : Nat → Bool} :
    (List.range u).all f = true ↔ ∀ p < u, f p = true := by
  rw [List.all_eq_true]
  constructor
  · intro h p hp
    exact h p (List.mem_range.mpr hp)
  · intro h p hp
    exact h p (List.mem_range.mp hp)

theorem dcLoopRust_eq_none_iff (u K : Nat) (flat : List Int) (expected : Int) :
    dcLoopRust u K flat expected = none ↔
      dcRowsCheckRust u K flat expected = false := by
  unfold dcLoopRust
  by_cases h : dcRowsCheckRust u K flat expected = true
  · simp [h]
  · have hf : dcRowsCheckRust u K flat expected = false := by
      cases hv : dcRowsCheckRust u K flat expected <;> simp_all
    simp [hf]

theorem dcLoopRust_eq_some_unit_iff (u K : Nat) (flat : List Int) (expected : Int) :
    dcLoopRust u K flat expected = some () ↔
      dcRowsCheckRust u K flat expected = true := by
  unfold dcLoopRust
  by_cases h : dcRowsCheckRust u K flat expected = true <;> simp [h]

/-- 在长度≤257、逐项 `i32` 的相行上，DC 和检查循环为真当且仅当每一相行和
    都等于 `expected`。 -/
theorem dcRowsCheckRust_eq_true_iff
    {u K : Nat} {flat : List Int} {expected : Int}
    (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) :
    dcRowsCheckRust u K flat expected = true ↔
      ∀ p < u, (rowAt (rowsOfFlat u K flat) p).sum = expected := by
  unfold dcRowsCheckRust dcRowCheckRust
  rw [dc_all_range_eq_true_iff]
  constructor
  · intro h p hp
    have hrowLen := rowsOfFlat_row_length hflatLen hp
    have hle : (rowAt (rowsOfFlat u K flat) p).length ≤ 257 := by omega
    have hsumSome := i64SumRust_eq_some_sum_of_i32_row hle
      (rowsOfFlat_row_i32Fits hflat hp)
    have hdec := h p hp
    have heq : i64SumRust (rowAt (rowsOfFlat u K flat) p) = some expected :=
      of_decide_eq_true hdec
    rw [hsumSome] at heq
    exact Option.some.inj heq
  · intro h p hp
    have hrowLen := rowsOfFlat_row_length hflatLen hp
    have hle : (rowAt (rowsOfFlat u K flat) p).length ≤ 257 := by omega
    have hsumSome := i64SumRust_eq_some_sum_of_i32_row hle
      (rowsOfFlat_row_i32Fits hflat hp)
    apply decide_eq_true
    rw [hsumSome, h p hp]

/-- DC 循环返回 `none` 当且仅当存在某个相位的行和不等于期望值。 -/
theorem dcLoopRust_eq_none_iff_rows
    {u K : Nat} {flat : List Int}
    (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) :
    dcLoopRust u K flat (1073741824 : Int) = none ↔
      ∃ p < u, (rowAt (rowsOfFlat u K flat) p).sum ≠ (1073741824 : Int) := by
  rw [dcLoopRust_eq_none_iff]
  have hcheck := dcRowsCheckRust_eq_true_iff (u := u) (K := K)
    (flat := flat) (expected := (1073741824 : Int)) hK hflatLen hflat
  constructor
  · intro hfalse
    by_contra hno
    have htrue : dcRowsCheckRust u K flat (1073741824 : Int) = true := by
      apply hcheck.mpr
      intro p hp
      by_contra hne
      exact hno ⟨p, hp, hne⟩
    rw [htrue] at hfalse
    simp at hfalse
  · rintro ⟨p, hp, hne⟩
    have hnot : ¬ dcRowsCheckRust u K flat (1073741824 : Int) = true := by
      intro htrue
      exact hne ((hcheck.mp htrue) p hp)
    cases hv : dcRowsCheckRust u K flat (1073741824 : Int) <;> simp_all

/-- DC 循环返回 `some ()` 当且仅当所有相行和都等于 `1073741824`。 -/
theorem dcLoopRust_eq_some_unit_iff_rows
    {u K : Nat} {flat : List Int}
    (hK : K ≤ 128)
    (hflatLen : flat.length = u * (2 * K + 1))
    (hflat : I32FlatFits flat) :
    dcLoopRust u K flat (1073741824 : Int) = some () ↔
      ∀ p < u, (rowAt (rowsOfFlat u K flat) p).sum = (1073741824 : Int) := by
  rw [dcLoopRust_eq_some_unit_iff]
  exact dcRowsCheckRust_eq_true_iff hK hflatLen hflat

/-- DC 和检查与通带准备循环的串联控制流：先检查全部相行和，再准备通带相位。 -/
def certifyRowsStageRust (u K : Nat) (flat : List Int) (b r d : Int) :
    Option Unit :=
  match dcLoopRust u K flat (1073741824 : Int) with
  | none => none
  | some _ =>
      match preparePassPhasesRust u K flat b r d with
      | none => none
      | some _ => some ()

theorem certifyRowsStageRust_some_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    certifyRowsStageRust u K flat b r d = some () ↔
      dcRowsCheckRust u K flat (1073741824 : Int) = true ∧ 0 < d := by
  unfold certifyRowsStageRust
  cases hdc : dcLoopRust u K flat (1073741824 : Int) with
  | none =>
      constructor
      · intro h
        simp [hdc] at h
      · rintro ⟨hcheck, _hd⟩
        have hsome := (dcLoopRust_eq_some_unit_iff u K flat
          (1073741824 : Int)).mpr hcheck
        rw [hsome] at hdc
        simp at hdc
  | some uval =>
      have hcheck : dcRowsCheckRust u K flat (1073741824 : Int) = true := by
        have hsome : dcLoopRust u K flat (1073741824 : Int) = some () := by
          simpa using hdc
        exact (dcLoopRust_eq_some_unit_iff u K flat (1073741824 : Int)).mp hsome
      cases hpass : preparePassPhasesRust u K flat b r d with
      | none =>
          have hnonpos : d ≤ 0 :=
            (preparePassPhasesRust_eq_none_iff hu).mp hpass
          constructor
          · intro h
            simp [hdc, hpass] at h
          · rintro ⟨_, hpos⟩
            omega
      | some pps =>
          have hpos : 0 < d := by
            by_contra hnot
            have hle : d ≤ 0 := by omega
            have hnone := (preparePassPhasesRust_eq_none_iff (u := u) (K := K) (flat := flat) (b := b) (r := r) (d := d) hu).mpr hle
            rw [hnone] at hpass
            simp at hpass
          simp [hdc, hpass, hcheck, hpos]

theorem certifyRowsStageRust_eq_none_iff
    {u K : Nat} {flat : List Int} {b r d : Int} (hu : 0 < u) :
    certifyRowsStageRust u K flat b r d = none ↔
      dcRowsCheckRust u K flat (1073741824 : Int) = false ∨ d ≤ 0 := by
  unfold certifyRowsStageRust
  cases hdc : dcLoopRust u K flat (1073741824 : Int) with
  | none =>
      have hfalse : dcRowsCheckRust u K flat (1073741824 : Int) = false :=
        (dcLoopRust_eq_none_iff u K flat (1073741824 : Int)).mp hdc
      simp [hdc, hfalse]
  | some uval =>
      have hcheck : dcRowsCheckRust u K flat (1073741824 : Int) = true := by
        have hsome : dcLoopRust u K flat (1073741824 : Int) = some () := by
          simpa using hdc
        exact (dcLoopRust_eq_some_unit_iff u K flat (1073741824 : Int)).mp hsome
      cases hpass : preparePassPhasesRust u K flat b r d with
      | none =>
          have hle : d ≤ 0 :=
            (preparePassPhasesRust_eq_none_iff hu).mp hpass
          simp [hdc, hpass, hcheck, hle]
      | some pps =>
          have hpos : 0 < d := by
            by_contra hnot
            have hle : d ≤ 0 := by omega
            have hnone := (preparePassPhasesRust_eq_none_iff (u := u) (K := K) (flat := flat) (b := b) (r := r) (d := d) hu).mpr hle
            rw [hnone] at hpass
            simp at hpass
          have hnotle : ¬ d ≤ 0 := by omega
          simp [hdc, hpass, hcheck, hnotle]
