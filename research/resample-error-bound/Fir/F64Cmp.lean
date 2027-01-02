module

public import Fir.RatioThreshold

set_option maxRecDepth 20000

/-!
`Rational::cmp_nonneg_f64` and `Rational::le_f64` 的位级比较模型。

Rust 的 `cmp_nonneg_f64` 先拆出 binary64 的指数域和尾数域，再按指数正负把
交叉相乘化为 128 位整数的移位比较；溢出/过大移位走快捷方向。本文件在
`F64Bits` 上逐分支建模这套整数算法，并证明它恰好等于 `num/den` 与位模式
精确值的交叉相乘比较。模型覆盖零值快路径、次正规数、正规数负指数与正指数
分支，以及 128 位检查/前导零溢出分支；不执行真实 `to_bits` 指令，符号位
固定为 0 的合法有限位模式（`WellFormed`）为输入前提。
-/

@[expose] public section

noncomputable section

namespace Fir

/-- 非负有限 binary64 位模式：指数域 `exp` 与尾数域 `frac`。 -/
structure F64Bits where
  exp : Nat
  frac : Nat
deriving DecidableEq, Repr

namespace F64Bits

/-- 合法非负有限位模式：指数域不超过最大有限指数 `2046`，尾数域不超过 `2^52 - 1`。 -/
def WellFormed (b : F64Bits) : Prop :=
  b.exp ≤ 2046 ∧ b.frac ≤ 2 ^ 52 - 1

/-- 位模式所代表精确值的 `2^1074` 倍缩放整数。 -/
def scaled (b : F64Bits) : Nat :=
  if b.exp = 0 then b.frac
  else (b.frac + 2 ^ 52) * 2 ^ (b.exp - 1)

end F64Bits

/-- 128 位无符号数的前导零个数（输入需满足 `0 < x < 2^128`）。 -/
def leadingZeros128 (x : Nat) : Nat :=
  if x = 0 then 128 else 127 - Nat.log2 x

/-- `u128::checked_mul` 的数学模型。 -/
def checkedMul128 (a b : Nat) : Option Nat :=
  if a * b < 2 ^ 128 then some (a * b) else none

/-- `Rational::cmp_nonneg_f64` 的整数位级模型：输入为非负有限位模式。 -/
def cmpNonnegF64 (num den : Nat) (b : F64Bits) : Ordering :=
  if b.exp = 0 ∧ b.frac = 0 then
    compare num 0
  else if b.exp = 0 then
    let mantissa := b.frac
    let shift := 1074
    if num = 0 then Ordering.lt
    else if shift ≥ 128 ∨ leadingZeros128 num < shift then Ordering.gt
    else compare (num * 2 ^ shift) (den * mantissa)
  else
    let mantissa := b.frac + 2 ^ 52
    if 1075 ≤ b.exp then
      match checkedMul128 den mantissa with
      | none => Ordering.lt
      | some product =>
          let shift := b.exp - 1075
          if shift ≥ 128 ∨ leadingZeros128 product < shift then Ordering.lt
          else compare num (product * 2 ^ shift)
    else
      let shift := 1075 - b.exp
      if num = 0 then Ordering.lt
      else if shift ≥ 128 ∨ leadingZeros128 num < shift then Ordering.gt
      else compare (num * 2 ^ shift) (den * mantissa)

/-- `Rational::le_f64`：仅拒绝精确比较结果为 `Greater` 的情形。 -/
def leF64 (num den : Nat) (b : F64Bits) : Bool :=
  match cmpNonnegF64 num den b with
  | Ordering.gt => false
  | _ => true

/-- 精确有理比较：`num/den` 与位模式精确值的交叉相乘。 -/
def exactCmp (num den : Nat) (b : F64Bits) : Ordering :=
  compare (num * 2 ^ 1074) (b.scaled * den)

private theorem compare_mul_pos {a b p : Nat} (hp : 0 < p) :
    compare (a * p) (b * p) = compare a b := by
  rcases Nat.lt_trichotomy a b with h | heq | h
  · rw [Nat.compare_eq_lt.mpr h,
      Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]
  · subst heq
    rw [Nat.compare_eq_eq.mpr rfl, Nat.compare_eq_eq.mpr rfl]
  · rw [Nat.compare_eq_gt.mpr h,
      Nat.compare_eq_gt.mpr (Nat.mul_lt_mul_of_pos_right h hp)]

private theorem mul_lt_two_pow {a b m n : Nat} (ha : a < 2 ^ m) (hb : b < 2 ^ n) :
    a * b < 2 ^ (m + n) := by
  rcases Nat.eq_zero_or_pos b with rfl | hbpos
  · simp [Nat.pow_pos (by decide : 0 < 2)]
  · calc
      a * b < 2 ^ m * b := Nat.mul_lt_mul_of_pos_right ha hbpos
      _ < 2 ^ m * 2 ^ n :=
        Nat.mul_lt_mul_of_pos_left hb (Nat.pow_pos (by decide : 0 < 2))
      _ = 2 ^ (m + n) := (Nat.pow_add 2 m n).symm

private theorem checkedMul128_eq_some {a b : Nat} (h : a * b < 2 ^ 128) :
    checkedMul128 a b = some (a * b) := by
  unfold checkedMul128
  rw [if_pos h]

private theorem pow128_le_of_leadingZeros_lt {x shift : Nat}
    (hx0 : 0 < x) (hx128 : x < 2 ^ 128) (hlt : leadingZeros128 x < shift) :
    2 ^ 128 ≤ x * 2 ^ shift := by
  unfold leadingZeros128 at hlt
  have hxne : x ≠ 0 := by omega
  simp only [hxne, ↓reduceIte] at hlt
  have hlog : x.log2 < 128 := (Nat.log2_lt hxne).mpr hx128
  have hsum : 128 ≤ x.log2 + shift := by omega
  have hpow : 2 ^ (x.log2 + shift) ≤ x * 2 ^ shift := by
    rw [Nat.pow_add]
    exact Nat.mul_le_mul_right _ (Nat.log2_self_le hxne)
  exact Nat.le_trans (Nat.pow_le_pow_right (by decide : 0 < 2) hsum) hpow

private theorem pow128_le_of_shift_ge {x shift : Nat} (hx1 : 1 ≤ x) (hs : 128 ≤ shift) :
    2 ^ 128 ≤ x * 2 ^ shift := by
  have hx : 2 ^ 128 ≤ x * 2 ^ 128 := by
    have := Nat.mul_le_mul_right (2 ^ 128) hx1
    simpa using this
  have hp : 2 ^ 128 ≤ 2 ^ shift :=
    Nat.pow_le_pow_right (by decide : 0 < 2) hs
  calc
    2 ^ 128 ≤ x * 2 ^ 128 := hx
    _ ≤ x * 2 ^ shift := Nat.mul_le_mul_left x hp

/-- `cmp_nonneg_f64` 的位级模型等于精确交叉相乘比较（合法非负有限位模式、
`u32` 范围内的正分母）。 -/
theorem cmpNonnegF64_eq_exact {num den : Nat} {b : F64Bits}
    (hnum : num ≤ 2 ^ 32 - 1) (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1)
    (hb : b.WellFormed) :
    cmpNonnegF64 num den b = exactCmp num den b := by
  have hdenpos : 0 < den := by omega
  have hdenlt : den < 2 ^ 32 := by omega
  have hnumlt : num < 2 ^ 32 := by omega
  have hfrac_lt : b.frac < 2 ^ 52 := by have := hb.2; omega
  unfold exactCmp
  by_cases hzero : b.exp = 0 ∧ b.frac = 0
  · rcases hzero with ⟨he, hf⟩
    unfold cmpNonnegF64
    simp [he, hf]
    have hscaled : b.scaled = 0 := by simp [F64Bits.scaled, he, hf]
    rw [hscaled, Nat.zero_mul]
    have hp : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
    exact (compare_mul_pos (a := num) (b := 0) (p := 2 ^ 1074) hp).symm
  · unfold cmpNonnegF64
    rw [ite_eq_right hzero]
    by_cases he0 : b.exp = 0
    · simp only [he0, ↓reduceIte]
      have hfpos : b.frac ≠ 0 := by
        intro hf; exact hzero ⟨he0, hf⟩
      have hfposn : 0 < b.frac := Nat.pos_of_ne_zero hfpos
      have hscaled : b.scaled = b.frac := by simp [F64Bits.scaled, he0]
      rw [hscaled]
      by_cases hn0 : num = 0
      · subst hn0
        simp only [↓reduceIte, Nat.zero_mul]
        exact (Nat.compare_eq_lt.mpr (Nat.mul_pos hfposn hdenpos)).symm
      · have hnpos : 0 < num := Nat.pos_of_ne_zero hn0
        simp only [hn0, ↓reduceIte]
        have hshort : (1074 : Nat) ≥ 128 ∨ leadingZeros128 num < 1074 := Or.inl (by decide)
        simp only [hshort, ↓reduceIte]
        have hprod := mul_lt_two_pow (a := b.frac) (b := den)
          (m := 52) (n := 32) hfrac_lt hdenlt
        have hprod' : b.frac * den < 2 ^ 84 := by simpa using hprod
        have hpow : 2 ^ 84 < 2 ^ 1074 :=
          Nat.pow_lt_pow_right (by decide : 1 < 2) (by decide : 84 < 1074)
        have hnle := Nat.mul_le_mul_right (2 ^ 1074) hnpos
        have hleft : 2 ^ 84 < num * 2 ^ 1074 := by
          simpa using Nat.lt_of_lt_of_le hpow hnle
        exact (Nat.compare_eq_gt.mpr (Nat.lt_trans hprod' hleft)).symm
    · rw [ite_eq_right he0]
      have hexp_pos : 1 ≤ b.exp := Nat.one_le_iff_ne_zero.mpr he0
      let mantissa := b.frac + 2 ^ 52
      have hmant_fold : mantissa = b.frac + 2 ^ 52 := rfl
      rw [← hmant_fold]
      have hmant_pos : 0 < mantissa := by
        have hpow : 0 < 2 ^ 52 := Nat.pow_pos (by decide : 0 < 2)
        exact Nat.lt_of_lt_of_le hpow (Nat.le_add_left _ _)
      have hmant_lt : mantissa < 2 ^ 53 := by
        have h2 : (2 : Nat) ^ 53 = 2 ^ 52 * 2 := by rw [← Nat.pow_succ]
        simp [mantissa, h2]; omega
      have hprod_lt : den * mantissa < 2 ^ 85 := by
        have h := mul_lt_two_pow (a := den) (b := mantissa) (m := 32) (n := 53)
          hdenlt hmant_lt
        simpa using h
      have hprod_lt128 : den * mantissa < 2 ^ 128 :=
        Nat.lt_trans hprod_lt (by decide)
      have hscaled : b.scaled = mantissa * 2 ^ (b.exp - 1) := by
        simp [F64Bits.scaled, he0, mantissa]
      rw [hscaled]
      by_cases hbig : 1075 ≤ b.exp
      · rw [ite_eq_left hbig]
        simp only [checkedMul128_eq_some hprod_lt128]
        let shift := b.exp - 1075
        by_cases hshort : shift ≥ 128 ∨ leadingZeros128 (den * mantissa) < shift
        · dsimp only [shift] at hshort ⊢
          rw [ite_eq_left hshort]
          have hprodpos : 0 < den * mantissa := Nat.mul_pos hdenpos hmant_pos
          have hge : 2 ^ 128 ≤ (den * mantissa) * 2 ^ shift := by
            rcases hshort with hs | hl
            · exact pow128_le_of_shift_ge (by omega) hs
            · exact pow128_le_of_leadingZeros_lt hprodpos hprod_lt128 hl
          have hnum_lt_prod : num < (den * mantissa) * 2 ^ shift := by
            have hpow : 2 ^ 32 ≤ 2 ^ 128 :=
              Nat.pow_le_pow_right (by decide : 0 < 2) (by decide : 32 ≤ 128)
            exact Nat.lt_of_lt_of_le hnumlt (Nat.le_trans hpow hge)
          have hp : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
          have hexp_eq : b.exp - 1 = shift + 1074 := by omega
          have hrew : mantissa * 2 ^ (b.exp - 1) * den =
              ((den * mantissa) * 2 ^ shift) * 2 ^ 1074 := by
            rw [hexp_eq, Nat.pow_add]
            ac_rfl
          rw [hrew]
          exact (Nat.compare_eq_lt.mpr (Nat.mul_lt_mul_of_pos_right hnum_lt_prod hp)).symm
        · dsimp only [shift] at hshort ⊢
          rw [ite_eq_right hshort]
          have hexp_eq : b.exp - 1 = shift + 1074 := by omega
          have hrew : mantissa * 2 ^ (b.exp - 1) * den =
              ((den * mantissa) * 2 ^ shift) * 2 ^ 1074 := by
            rw [hexp_eq, Nat.pow_add]
            ac_rfl
          rw [hrew]
          have hp : 0 < 2 ^ 1074 := Nat.pow_pos (by decide : 0 < 2)
          exact (compare_mul_pos (a := num) (b := (den * mantissa) * 2 ^ shift)
            (p := 2 ^ 1074) hp).symm
      · have hsmall : ¬ 1075 ≤ b.exp := hbig
        rw [ite_eq_right hsmall]
        let shift := 1075 - b.exp
        have hrew : mantissa * 2 ^ (b.exp - 1) * den =
            (den * mantissa) * 2 ^ (b.exp - 1) := by ac_rfl
        rw [hrew]
        have hexp_eq : shift + (b.exp - 1) = 1074 := by omega
        by_cases hn0 : num = 0
        · simp only [hn0, ↓reduceIte, Nat.zero_mul]
          exact (Nat.compare_eq_lt.mpr (Nat.mul_pos (Nat.mul_pos hdenpos hmant_pos)
            (Nat.pow_pos (by decide : 0 < 2)))).symm
        · have hnpos : 0 < num := Nat.pos_of_ne_zero hn0
          rw [ite_eq_right hn0]
          by_cases hshort : shift ≥ 128 ∨ leadingZeros128 num < shift
          · dsimp only [shift] at hshort ⊢
            rw [ite_eq_left hshort]
            have hge : 2 ^ 128 ≤ num * 2 ^ shift := by
              rcases hshort with hs | hl
              · exact pow128_le_of_shift_ge (by omega) hs
              · exact pow128_le_of_leadingZeros_lt hnpos (by omega) hl
            have hp : 0 < 2 ^ (b.exp - 1) := Nat.pow_pos (by decide : 0 < 2)
            have hleft_eq : num * 2 ^ 1074 = (num * 2 ^ shift) * 2 ^ (b.exp - 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_add, hexp_eq]
            have hprod_le : den * mantissa < 2 ^ 128 := hprod_lt128
            have hgt : (den * mantissa) * 2 ^ (b.exp - 1) < num * 2 ^ 1074 := by
              rw [hleft_eq]
              exact Nat.mul_lt_mul_of_pos_right
                (Nat.lt_of_lt_of_le hprod_le hge) hp
            exact (Nat.compare_eq_gt.mpr hgt).symm
          · dsimp only [shift] at hshort ⊢
            rw [ite_eq_right hshort]
            have hleft_eq : num * 2 ^ 1074 = (num * 2 ^ shift) * 2 ^ (b.exp - 1) := by
              rw [Nat.mul_assoc, ← Nat.pow_add, hexp_eq]
            rw [hleft_eq]
            exact (compare_mul_pos (a := num * 2 ^ shift) (b := den * mantissa)
              (p := 2 ^ (b.exp - 1)) (Nat.pow_pos (by decide : 0 < 2))).symm

/-- `Rational::ge_f64`：仅拒绝精确比较结果为 `Less` 的情形。 -/
def geF64 (num den : Nat) (b : F64Bits) : Bool :=
  match cmpNonnegF64 num den b with
  | Ordering.lt => false
  | _ => true

/-- `le_f64` 的位级布尔模型与精确有理比较一致：在 `u32` 范围内且
    `b` 合法时，`leF64 num den b = true` 当且仅当
    `num/den ≤ value(b)`（交叉相乘写为 `num * 2^1074 ≤ b.scaled * den`）。 -/
theorem leF64_eq_true_iff {num den : Nat} {b : F64Bits}
    (hnum : num ≤ 2 ^ 32 - 1) (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1)
    (hb : b.WellFormed) :
    leF64 num den b = true ↔ num * 2 ^ 1074 ≤ b.scaled * den := by
  have hcmp := cmpNonnegF64_eq_exact hnum hden0 hden hb
  unfold leF64
  rw [hcmp]
  rw [show exactCmp num den b =
    compare (num * 2 ^ 1074) (b.scaled * den) from rfl]
  rcases Nat.lt_trichotomy (num * 2 ^ 1074) (b.scaled * den) with hlt | heq | hgt
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.lt :=
      Nat.compare_eq_lt.mpr hlt
    simp [hc, Nat.le_of_lt hlt]
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.eq := by
      rw [Nat.compare_eq_eq]
      exact heq
    simp [hc, Nat.le_of_eq heq]
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.gt :=
      Nat.compare_eq_gt.mpr hgt
    have hnot : ¬ num * 2 ^ 1074 ≤ b.scaled * den := by omega
    simp [hc, hnot]


/-- `ge_f64` 的位级布尔模型与精确有理比较一致：在 `u32` 范围内且
    `b` 合法时，`geF64 num den b = true` 当且仅当
    `value(b) ≤ num/den`（交叉相乘写为 `b.scaled * den ≤ num * 2^1074`）。 -/
theorem geF64_eq_true_iff {num den : Nat} {b : F64Bits}
    (hnum : num ≤ 2 ^ 32 - 1) (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1)
    (hb : b.WellFormed) :
    geF64 num den b = true ↔ b.scaled * den ≤ num * 2 ^ 1074 := by
  have hcmp := cmpNonnegF64_eq_exact hnum hden0 hden hb
  unfold geF64
  rw [hcmp]
  rw [show exactCmp num den b =
    compare (num * 2 ^ 1074) (b.scaled * den) from rfl]
  rcases Nat.lt_trichotomy (num * 2 ^ 1074) (b.scaled * den) with hlt | heq | hgt
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.lt :=
      Nat.compare_eq_lt.mpr hlt
    have hnot : ¬ b.scaled * den ≤ num * 2 ^ 1074 := by omega
    simp [hc, hnot]
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.eq := by
      rw [Nat.compare_eq_eq]
      exact heq
    have hle : b.scaled * den ≤ num * 2 ^ 1074 := by omega
    simp [hc, hle]
  · have hc : compare (num * 2 ^ 1074) (b.scaled * den) = Ordering.gt :=
      Nat.compare_eq_gt.mpr hgt
    have hle : b.scaled * den ≤ num * 2 ^ 1074 := Nat.le_of_lt hgt
    simp [hc, hle]

end Fir
