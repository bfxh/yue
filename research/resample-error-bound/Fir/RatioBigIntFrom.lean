module

public import Fir.RatioBigIntCanonical

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

/-!
Rust `BigInt::from_u64` / `from_i64` / `from_i128` 的逐肢构造模型。

Rust `cert.rs` 的三个整数构造器：

* `from_u64`：零返回零；否则把 `value` 拆成低 32 位 `[value as u32]`，高 32 位非零时再压入；
* `from_i64`：零返回零；否则取 `unsigned_abs()` 按同样两肢展开，符号位为 `value < 0`；
* `from_i128`：零返回零；否则按 `shift = 0,32,64,96` 压入四个 `u32` 肢，
  再 `while limbs.last() == Some(&0) { limbs.pop(); }` 去高零肢，符号位为 `value < 0`。

本文件用 `List Nat` 精确建模这三个分支：

* `u64Limbs`：低肢 `v % 2^32`，高肢非零时追加 `v / 2^32`；
* `i128Raw`：四个 `(m / 2^(32k)) % 2^32` 肢，`i128Limbs = trimZeros i128Raw`；
* 证明 `fromU64Rust_value` / `fromI64Rust_value` / `fromI128Rust_value` 的整数值语义，
  以及对应肢范围与规范形（`fromU64Rust_wellFormed` / `fromI64Rust_wellFormed` /
  `fromI128Rust_wellFormed`）。
-/

@[expose] public section

noncomputable section

namespace Fir

private theorem mod_add_div_nat' (t : Nat) :
    t % bigBase + bigBase * (t / bigBase) = t := by
  have h := Nat.div_add_mod t bigBase
  omega

/-- Rust `from_u64` / `from_i64` 的两肢展开（零值由调用方特判）。 -/
def u64Limbs (v : Nat) : List Nat :=
  let low := v % bigBase
  let high := v / bigBase
  if high = 0 then [low] else [low, high]

/-- Rust `BigInt::from_u64` 的模型。 -/
def fromU64Rust (v : Nat) : BigIntModel :=
  if v = 0 then BigIntModel.zero
  else ⟨false, u64Limbs v⟩

/-- Rust `BigInt::from_i64` 的模型。 -/
def fromI64Rust (z : Int) : BigIntModel :=
  if z = 0 then BigIntModel.zero
  else if z < 0 then ⟨true, u64Limbs z.natAbs⟩
  else ⟨false, u64Limbs z.natAbs⟩

/-- Rust `from_i128` 的四肢展开：
    `[(m>>0)&mask, (m>>32)&mask, (m>>64)&mask, (m>>96)&mask]`。 -/
def i128Raw (m : Nat) : List Nat :=
  [ m % bigBase,
    (m / bigBase) % bigBase,
    ((m / bigBase) / bigBase) % bigBase,
    (((m / bigBase) / bigBase) / bigBase) % bigBase ]

/-- Rust `from_i128` 末尾的 `while limbs.last() == Some(&0) { limbs.pop(); }`。 -/
def i128Limbs (m : Nat) : List Nat :=
  trimZeros (i128Raw m)

/-- Rust `BigInt::from_i128` 的模型。 -/
def fromI128Rust (z : Int) : BigIntModel :=
  if z = 0 then BigIntModel.zero
  else if z < 0 then ⟨true, i128Limbs z.natAbs⟩
  else ⟨false, i128Limbs z.natAbs⟩

private theorem limbVal_u64Limbs (v : Nat) : limbVal (u64Limbs v) = v := by
  unfold u64Limbs
  by_cases hhigh : v / bigBase = 0
  · rw [if_pos hhigh]
    have hlt : v < bigBase :=
      (Nat.div_eq_zero_iff.mp hhigh).resolve_left (Nat.pos_iff_ne_zero.mp bigBase_pos)
    simp [limbVal, Nat.mod_eq_of_lt hlt]
  · rw [if_neg hhigh]
    simp only [limbVal]
    have h := mod_add_div_nat' v
    omega

private theorem limbsCanonical_u64Limbs {v : Nat} (hv : v ≠ 0) :
    limbsCanonical (u64Limbs v) := by
  unfold u64Limbs
  by_cases hhigh : v / bigBase = 0
  · rw [if_pos hhigh]
    have hlt : v < bigBase :=
      (Nat.div_eq_zero_iff.mp hhigh).resolve_left (Nat.pos_iff_ne_zero.mp bigBase_pos)
    have hlow : v % bigBase ≠ 0 := by
      rw [Nat.mod_eq_of_lt hlt]
      exact hv
    simpa [limbsCanonical] using hlow
  · rw [if_neg hhigh]
    have hcan : limbsCanonical [v / bigBase] := by
      simpa [limbsCanonical] using hhigh
    exact limbsCanonical_cons_cons.mpr hcan

private theorem limbsLtBase_u64Limbs {v : Nat} (hv : v < bigBase ^ 2) :
    limbsLtBase (u64Limbs v) := by
  unfold u64Limbs
  have hv' : v < bigBase * bigBase := by simpa [pow_two] using hv
  have hhigh : v / bigBase < bigBase := by
    apply Nat.div_lt_of_lt_mul
    rw [Nat.mul_comm]
    exact hv'
  by_cases hzero : v / bigBase = 0
  · rw [if_pos hzero]
    exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos) limbsLtBase_nil
  · rw [if_neg hzero]
    exact limbsLtBase_cons (Nat.mod_lt _ bigBase_pos)
      (limbsLtBase_cons hhigh limbsLtBase_nil)

theorem fromU64Rust_value (v : Nat) :
    (fromU64Rust v).value = (v : Int) := by
  unfold fromU64Rust
  by_cases hv : v = 0
  · rw [if_pos hv]
    simp [BigIntModel.zero, BigIntModel.value, limbVal, hv]
  · rw [if_neg hv]
    simp [BigIntModel.value, limbVal_u64Limbs]

theorem fromU64Rust_wellFormed {v : Nat} (hv : v < bigBase ^ 2) :
    (fromU64Rust v).WellFormed := by
  unfold fromU64Rust
  by_cases h0 : v = 0
  · rw [if_pos h0]
    exact bigIntModel_wellFormed_zero
  · rw [if_neg h0]
    exact ⟨limbsLtBase_u64Limbs hv, limbsCanonical_u64Limbs h0⟩

theorem fromI64Rust_value (z : Int) :
    (fromI64Rust z).value = z := by
  unfold fromI64Rust
  cases z with
  | ofNat n =>
      by_cases hn : n = 0
      · have hz0 : (Int.ofNat n) = 0 := by simp [hn]
        rw [if_pos hz0]
        simp [BigIntModel.zero, BigIntModel.value, limbVal, hn]
      · have hz0 : ¬ (Int.ofNat n = 0) := by simp [hn]
        rw [if_neg hz0]
        have hneg : ¬ (Int.ofNat n < 0) := by simp
        rw [if_neg hneg]
        simp [BigIntModel.value, limbVal_u64Limbs]
  | negSucc n =>
      have hz0 : ¬ (Int.negSucc n = 0) := by simp
      rw [if_neg hz0]
      have hneg : Int.negSucc n < 0 := by
        rw [Int.negSucc_eq]
        omega
      rw [if_pos hneg]
      have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
      simp [BigIntModel.value, hnat, limbVal_u64Limbs]
      rw [Int.negSucc_eq]
      push_cast
      ring

theorem fromI64Rust_wellFormed {z : Int} (hz : z.natAbs < bigBase ^ 2) :
    (fromI64Rust z).WellFormed := by
  unfold fromI64Rust
  by_cases h0 : z = 0
  · rw [if_pos h0]
    exact bigIntModel_wellFormed_zero
  · rw [if_neg h0]
    have hnz : z.natAbs ≠ 0 := by
      intro h
      apply h0
      exact Int.natAbs_eq_zero.mp h
    have hlt := limbsLtBase_u64Limbs hz
    have hcan := limbsCanonical_u64Limbs hnz
    by_cases hneg : z < 0
    · rw [if_pos hneg]
      exact ⟨hlt, hcan⟩
    · rw [if_neg hneg]
      exact ⟨hlt, hcan⟩

theorem limbsLtBase_i128Raw (m : Nat) : limbsLtBase (i128Raw m) := by
  intro x hx
  simp [i128Raw] at hx
  rcases hx with rfl | rfl | rfl | rfl <;> exact Nat.mod_lt _ bigBase_pos

private theorem limbVal_i128Raw_decomp (m : Nat) :
    m = limbVal (i128Raw m) +
      bigBase ^ 4 * ((((m / bigBase) / bigBase) / bigBase) / bigBase) := by
  let q1 := m / bigBase
  let q2 := q1 / bigBase
  let q3 := q2 / bigBase
  let q4 := q3 / bigBase
  have hm : m = m % bigBase + bigBase * q1 := by
    have h := mod_add_div_nat' m
    show m = m % bigBase + bigBase * (m / bigBase)
    omega
  have hq1 : q1 = q1 % bigBase + bigBase * q2 := by
    have h := mod_add_div_nat' q1
    show q1 = q1 % bigBase + bigBase * (q1 / bigBase)
    omega
  have hq2 : q2 = q2 % bigBase + bigBase * q3 := by
    have h := mod_add_div_nat' q2
    show q2 = q2 % bigBase + bigBase * (q2 / bigBase)
    omega
  have hq3 : q3 = q3 % bigBase + bigBase * q4 := by
    have h := mod_add_div_nat' q3
    show q3 = q3 % bigBase + bigBase * (q3 / bigBase)
    omega
  calc
    m = m % bigBase + bigBase * q1 := hm
    _ = m % bigBase + bigBase * (q1 % bigBase + bigBase * q2) := by
      conv_lhs => rw [hq1]
    _ = m % bigBase +
        bigBase * (q1 % bigBase + bigBase * (q2 % bigBase + bigBase * q3)) := by
          conv_lhs => rw [hq2]
    _ = m % bigBase +
        bigBase * (q1 % bigBase +
          bigBase * (q2 % bigBase + bigBase * (q3 % bigBase + bigBase * q4))) := by
            conv_lhs => rw [hq3]
    _ = limbVal (i128Raw m) + bigBase ^ 4 * q4 := by
      simp [i128Raw, q1, q2, q3, q4, limbVal]
      ring

theorem limbVal_i128Raw_eq_of_lt {m : Nat} (hm : m < bigBase ^ 4) :
    limbVal (i128Raw m) = m := by
  have hdecomp := limbVal_i128Raw_decomp m
  have hlt : limbVal (i128Raw m) < bigBase ^ 4 := by
    have hb := limbVal_lt_pow_base (limbsLtBase_i128Raw m)
    simpa [i128Raw] using hb
  have hq0 : ((((m / bigBase) / bigBase) / bigBase) / bigBase) = 0 := by
    by_contra hq
    have hqpos : 1 ≤ ((((m / bigBase) / bigBase) / bigBase) / bigBase) :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero hq)
    have hmul : bigBase ^ 4 * 1 ≤
        bigBase ^ 4 * ((((m / bigBase) / bigBase) / bigBase) / bigBase) :=
      Nat.mul_le_mul_left _ hqpos
    have hmul' : bigBase ^ 4 ≤
        bigBase ^ 4 * ((((m / bigBase) / bigBase) / bigBase) / bigBase) := by
      simpa using hmul
    omega
  rw [hq0, Nat.mul_zero, Nat.add_zero] at hdecomp
  exact hdecomp.symm

theorem limbVal_i128Limbs_eq_of_lt {m : Nat} (hm : m < bigBase ^ 4) :
    limbVal (i128Limbs m) = m := by
  unfold i128Limbs
  rw [limbVal_trimZeros]
  exact limbVal_i128Raw_eq_of_lt hm

theorem fromI128Rust_wellFormed (z : Int) :
    (fromI128Rust z).WellFormed := by
  unfold fromI128Rust i128Limbs
  by_cases h0 : z = 0
  · rw [if_pos h0]
    exact bigIntModel_wellFormed_zero
  · rw [if_neg h0]
    have hlt : limbsLtBase (trimZeros (i128Raw z.natAbs)) :=
      limbsLtBase_trimZeros (limbsLtBase_i128Raw z.natAbs)
    have hcan : limbsCanonical (trimZeros (i128Raw z.natAbs)) :=
      limbsCanonical_trimZeros (i128Raw z.natAbs)
    by_cases hneg : z < 0
    · rw [if_pos hneg]
      exact ⟨hlt, hcan⟩
    · rw [if_neg hneg]
      exact ⟨hlt, hcan⟩

theorem fromI128Rust_value {z : Int} (hz : z.natAbs < bigBase ^ 4) :
    (fromI128Rust z).value = z := by
  unfold fromI128Rust
  cases z with
  | ofNat n =>
      by_cases hn : n = 0
      · have hz0 : (Int.ofNat n) = 0 := by simp [hn]
        rw [if_pos hz0]
        simp [BigIntModel.zero, BigIntModel.value, limbVal, hn]
      · have hz0 : ¬ (Int.ofNat n = 0) := by simp [hn]
        rw [if_neg hz0]
        have hneg : ¬ (Int.ofNat n < 0) := by simp
        rw [if_neg hneg]
        have hbound : n < bigBase ^ 4 := by simpa using hz
        have hval := limbVal_i128Limbs_eq_of_lt hbound
        simp [BigIntModel.value, hval]
  | negSucc n =>
      have hz0 : ¬ (Int.negSucc n = 0) := by simp
      rw [if_neg hz0]
      have hneg : Int.negSucc n < 0 := by
        rw [Int.negSucc_eq]
        omega
      rw [if_pos hneg]
      have hnat : (Int.negSucc n).natAbs = n + 1 := rfl
      have hbound : n + 1 < bigBase ^ 4 := by simpa [hnat] using hz
      have hval := limbVal_i128Limbs_eq_of_lt hbound
      simp [BigIntModel.value, hnat, hval]
      rw [Int.negSucc_eq]
      push_cast
      ring

end Fir
