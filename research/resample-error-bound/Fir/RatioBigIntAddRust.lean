module

public import Fir.RatioBigIntCompare

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `BigInt` 的零/正判定、`abs` 与基于 `cmp_abs` 的精确 `add`/`sub` 控制流。

`Fir/RatioBigIntSigned.lean` 的 `BigIntModel.add` 用 `limbVal` 数值比较来分派异号相减；
本文件按 Rust `cert.rs` 的写法逐分支建模：

* `isZeroModel` / `isPositiveModel` 对应 `BigInt::is_zero` / `is_positive`；
* `absRustModel` 无条件写入 `neg = false` 并保留肢列表，证明与 `BigIntModel.abs` 相等；
* `addRustModel` 同号时做 `add_mag` 并在结果空时返回零；异号时直接
  `match cmpAbsRustModel self.limbs other.limbs`，按 `Less`/`Greater`/`Equal` 分派，
  证明其值语义 `addRustModel_value` 与良构闭包 `addRustModel_wellFormed`；
* `subRustModel` 建模为 `addRustModel(self, other.negated())`，并推出值语义与良构闭包。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- Rust `BigInt::is_zero`：肢列表为空。 -/
def isZeroModel (x : BigIntModel) : Bool := x.limbs.isEmpty

/-- Rust `BigInt::is_positive`：非负且肢列表非空。 -/
def isPositiveModel (x : BigIntModel) : Bool := !x.neg && !x.limbs.isEmpty

/-- Rust `BigInt::abs`：符号位直接写假并克隆肢列表。 -/
def absRustModel (x : BigIntModel) : BigIntModel :=
  ⟨false, x.limbs⟩

/-- Rust `BigInt::add` 的精确控制流：同号走 `add_mag`，异号走 `cmp_abs` 的三路分派。 -/
def addRustModel (x y : BigIntModel) : BigIntModel :=
  if x.neg = y.neg then
    let limbs := addMagModel x.limbs y.limbs
    if limbs = [] then BigIntModel.zero else ⟨x.neg, limbs⟩
  else
    match cmpAbsRustModel x.limbs y.limbs with
    | .lt =>
        let limbs := subMagModel y.limbs x.limbs
        if limbs = [] then BigIntModel.zero else ⟨y.neg, limbs⟩
    | .gt =>
        let limbs := subMagModel x.limbs y.limbs
        if limbs = [] then BigIntModel.zero else ⟨x.neg, limbs⟩
    | .eq => BigIntModel.zero

/-- Rust `BigInt::sub`：`self.add(&other.negated())`。 -/
def subRustModel (x y : BigIntModel) : BigIntModel :=
  addRustModel x y.negated

theorem isZeroModel_eq_true_iff {x : BigIntModel} (hx : x.WellFormed) :
    isZeroModel x = true ↔ x.value = 0 := by
  obtain ⟨neg, limbs⟩ := x
  obtain ⟨hlt, hcan⟩ := hx
  unfold isZeroModel BigIntModel.value
  cases limbs with
  | nil =>
      cases neg <;> simp [limbVal]
  | cons z zs =>
      have hpos : 0 < limbVal (z :: zs) :=
        limbVal_pos_of_canonical_nonempty hcan (by simp)
      have hne : (if neg = true then -(limbVal (z :: zs) : Int)
          else (limbVal (z :: zs) : Int)) ≠ 0 := by
        cases neg with
        | false =>
            simp only [Bool.false_eq_true, if_false]
            have hI : (0 : Int) < (limbVal (z :: zs) : Int) := by exact_mod_cast hpos
            omega
        | true =>
            simp only [if_true]
            have hI : (0 : Int) < (limbVal (z :: zs) : Int) := by exact_mod_cast hpos
            omega
      simp [hne]

theorem isPositiveModel_eq_true_iff {x : BigIntModel} (hx : x.WellFormed) :
    isPositiveModel x = true ↔ 0 < x.value := by
  obtain ⟨neg, limbs⟩ := x
  obtain ⟨hlt, hcan⟩ := hx
  unfold isPositiveModel BigIntModel.value
  cases neg with
  | true =>
      have hnonneg : (0 : Int) ≤ (limbVal limbs : Int) := Int.natCast_nonneg _
      have hnot : ¬ (0 : Int) < -(limbVal limbs : Int) := by omega
      simp [hnot]
  | false =>
      cases limbs with
      | nil =>
          simp [limbVal]
      | cons z zs =>
          have hpos : 0 < limbVal (z :: zs) :=
            limbVal_pos_of_canonical_nonempty hcan (by simp)
          have hposInt : (0 : Int) < (limbVal (z :: zs) : Int) := by exact_mod_cast hpos
          simp [hpos]

theorem absRustModel_eq_abs (x : BigIntModel) : absRustModel x = x.abs := by
  obtain ⟨neg, limbs⟩ := x
  unfold absRustModel BigIntModel.abs
  cases neg with
  | false => simp
  | true =>
      simp only [if_true]
      unfold BigIntModel.negated
      by_cases h : limbs = []
      · simp [h, BigIntModel.zero]
      · simp [h]

theorem addRustModel_wellFormed {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) : (addRustModel x y).WellFormed := by
  unfold addRustModel
  by_cases hsame : x.neg = y.neg
  · rw [if_pos hsame]
    by_cases hempty : addMagModel x.limbs y.limbs = []
    · rw [if_pos hempty]
      exact bigIntModel_wellFormed_zero
    · rw [if_neg hempty]
      exact ⟨limbsLtBase_addMagModel hx.1 hy.1,
        limbsCanonical_addMagModel hx.2 hy.2 hx.1 hy.1⟩
  · rw [if_neg hsame]
    cases hcab : cmpAbsRustModel x.limbs y.limbs with
    | eq => exact bigIntModel_wellFormed_zero
    | lt =>
        by_cases hempty : subMagModel y.limbs x.limbs = []
        · simp only [hempty, ↓reduceIte]
          exact bigIntModel_wellFormed_zero
        · simp only [hempty, ↓reduceIte]
          exact ⟨limbsLtBase_subMagModel hy.1 hx.1, limbsCanonical_subMagModel _ _⟩
    | gt =>
        by_cases hempty : subMagModel x.limbs y.limbs = []
        · simp only [hempty, ↓reduceIte]
          exact bigIntModel_wellFormed_zero
        · simp only [hempty, ↓reduceIte]
          exact ⟨limbsLtBase_subMagModel hx.1 hy.1, limbsCanonical_subMagModel _ _⟩

theorem addRustModel_value {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) :
    (addRustModel x y).value = x.value + y.value := by
  unfold addRustModel
  by_cases hsame : x.neg = y.neg
  · rw [if_pos hsame]
    by_cases hempty : addMagModel x.limbs y.limbs = []
    · rw [if_pos hempty]
      have hsum0 : limbVal x.limbs + limbVal y.limbs = 0 := by
        have hv := limbVal_addMagModel x.limbs y.limbs
        rw [hempty] at hv
        change (0 : Nat) = limbVal x.limbs + limbVal y.limbs at hv
        exact hv.symm
      have hx0 : limbVal x.limbs = 0 := by omega
      have hy0 : limbVal y.limbs = 0 := by omega
      simp [BigIntModel.zero, BigIntModel.value, limbVal, hx0, hy0]
    · rw [if_neg hempty]
      simp only [BigIntModel.value, limbVal_addMagModel]
      cases hxn : x.neg <;> cases hyn : y.neg <;>
        simp_all <;> ring
  · rw [if_neg hsame]
    have hcmp := cmpAbsRustModel_eq_compare_limbVal hx.1 hy.1 hx.2 hy.2
    cases hcab : cmpAbsRustModel x.limbs y.limbs with
    | eq =>
        have heq : limbVal x.limbs = limbVal y.limbs := by
          have hc : compare (limbVal x.limbs) (limbVal y.limbs) = .eq := by
            rw [← hcmp, hcab]
          exact compare_eq_iff_eq.mp hc
        simp only [BigIntModel.zero, BigIntModel.value, limbVal]
        cases hxn : x.neg <;> cases hyn : y.neg <;>
          simp_all [BigIntModel.value] <;> ring
    | lt =>
        have hlt : limbVal x.limbs < limbVal y.limbs := by
          have hc : compare (limbVal x.limbs) (limbVal y.limbs) = .lt := by
            rw [← hcmp, hcab]
          exact compare_lt_iff_lt.mp hc
        have hle : limbVal x.limbs ≤ limbVal y.limbs := by omega
        by_cases hempty : subMagModel y.limbs x.limbs = []
        · rw [if_pos hempty]
          have hsub := subMagModel_value_of_le hy.1 hx.1 hx.2 hle
          have hdiff0 : limbVal y.limbs - limbVal x.limbs = 0 := by
            have hv : limbVal (subMagModel y.limbs x.limbs) = 0 := by
              rw [hempty]; rfl
            rw [hsub] at hv
            exact hv
          exact False.elim (by omega)
        · rw [if_neg hempty]
          have hsub := subMagModel_value_of_le hy.1 hx.1 hx.2 hle
          have hcast : ((limbVal y.limbs - limbVal x.limbs : Nat) : Int) =
              (limbVal y.limbs : Int) - (limbVal x.limbs : Int) := Nat.cast_sub hle
          simp only [BigIntModel.value]
          rw [hsub]
          cases hxn : x.neg <;> cases hyn : y.neg <;>
            simp_all [BigIntModel.value, hcast] <;> ring
    | gt =>
        have hgt : limbVal y.limbs < limbVal x.limbs := by
          have hc : compare (limbVal x.limbs) (limbVal y.limbs) = .gt := by
            rw [← hcmp, hcab]
          exact compare_gt_iff_gt.mp hc
        have hle : limbVal y.limbs ≤ limbVal x.limbs := by omega
        by_cases hempty : subMagModel x.limbs y.limbs = []
        · rw [if_pos hempty]
          have hsub := subMagModel_value_of_le hx.1 hy.1 hy.2 hle
          have hdiff0 : limbVal x.limbs - limbVal y.limbs = 0 := by
            have hv : limbVal (subMagModel x.limbs y.limbs) = 0 := by
              rw [hempty]; rfl
            rw [hsub] at hv
            exact hv
          exact False.elim (by omega)
        · rw [if_neg hempty]
          have hsub := subMagModel_value_of_le hx.1 hy.1 hy.2 hle
          have hcast : ((limbVal x.limbs - limbVal y.limbs : Nat) : Int) =
              (limbVal x.limbs : Int) - (limbVal y.limbs : Int) := Nat.cast_sub hle
          simp only [BigIntModel.value]
          rw [hsub]
          cases hxn : x.neg <;> cases hyn : y.neg <;>
            simp_all [BigIntModel.value, hcast] <;> ring

theorem subRustModel_wellFormed {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) : (subRustModel x y).WellFormed := by
  unfold subRustModel
  exact addRustModel_wellFormed hx (bigIntModel_wellFormed_negated hy)

theorem subRustModel_value {x y : BigIntModel}
    (hx : x.WellFormed) (hy : y.WellFormed) :
    (subRustModel x y).value = x.value - y.value := by
  unfold subRustModel
  rw [addRustModel_value hx (bigIntModel_wellFormed_negated hy),
    bigIntModel_value_negated]
  ring

end Fir
