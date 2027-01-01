import Yue.F64Upper

set_option exponentiation.threshold 4096
set_option maxRecDepth 20000

/-!
`Rational::value` 的 binary64 除法舍入模型与 `upper_f64` 的端到端精化。

在 `Yue.F64Upper` 的位模式模型上补充 round-to-nearest-even 除法模型：
`u32` 分子/分母可被 binary64 精确表示，除法商按 53 位有效数做“最近、平局取偶”
舍入得到 `rneDivBits num den`，并证明它满足 `IsRNE`；由此 `upperStep`
（对应 `Rational::upper_f64` 的精确比较/必要时 `next_up` 决策）给出覆盖该
有理数的最小合法 binary64 位模式。硬件除法指令本身不在本模型中执行，模型
给出的是其 IEEE-754 round-to-nearest-even 规格。
-/

namespace Yue

section F64Round

open F64Bits

/-- 两个自然数之差的绝对值。 -/
def absDiff (a b : Nat) : Nat :=
  if a ≤ b then b - a else a - b

/-- 位模式到 `num/den` 的缩放整数距离（真实距离再除以 `den * 2^1074`）。 -/
def f64Distance (num den : Nat) (b : F64Bits) : Nat :=
  absDiff (b.scaled * den) (num * 2 ^ 1074)

/-- `b` 是所有合法非负有限 binary64 中距离 `num/den` 最近者。 -/
def IsNearest (num den : Nat) (b : F64Bits) : Prop :=
  b.WellFormed ∧
    ∀ c : F64Bits, c.WellFormed →
      f64Distance num den b ≤ f64Distance num den c

/-- 平局时选择尾数末位为偶数的位模式（`frac` 最低位为 0）。 -/
def IsTieEven (num den : Nat) (b : F64Bits) : Prop :=
  ∀ c : F64Bits, c.WellFormed → c ≠ b →
    f64Distance num den c = f64Distance num den b →
      b.frac % 2 = 0

/-- IEEE-754 round-to-nearest-even 的精确整数关系模型。 -/
def IsRNE (num den : Nat) (b : F64Bits) : Prop :=
  IsNearest num den b ∧ IsTieEven num den b

/-- 把打包整数还原为 `F64Bits`（指数域/尾数域拆分）。 -/
def unpack (p : Nat) : F64Bits :=
  { exp := p / 2 ^ 52, frac := p % 2 ^ 52 }

/-- `unpack` 与 `packed` 互逆。 -/
theorem packed_unpack (p : Nat) : (unpack p).packed = p := by
  unfold unpack packed
  rw [Nat.mul_comm]
  exact Nat.div_add_mod p (2 ^ 52)

theorem packed_lt_bound {b : F64Bits} (hb : b.WellFormed) :
    b.packed < 2047 * 2 ^ 52 := by
  unfold packed
  have h1 : b.exp + 1 ≤ 2047 := by have := hb.1; omega
  have hf : b.frac ≤ 2 ^ 52 - 1 := hb.2
  have hm := Nat.mul_le_mul_right (2 ^ 52) h1
  rw [Nat.add_mul, Nat.one_mul] at hm
  omega

theorem unpack_wellFormed {p : Nat} (hp : p < 2047 * 2 ^ 52) :
    (unpack p).WellFormed := by
  have hpos : 0 < 2 ^ 52 := by decide
  have hdiv : p / 2 ^ 52 ≤ 2046 := by
    have h := (Nat.div_lt_iff_lt_mul hpos).mpr hp
    omega
  have hmod : p % 2 ^ 52 ≤ 2 ^ 52 - 1 := by
    have h := Nat.mod_lt p hpos
    omega
  exact ⟨hdiv, hmod⟩

theorem unpack_packed {b : F64Bits} (hb : b.WellFormed) :
    unpack b.packed = b := by
  apply packed_injective
  · exact unpack_wellFormed (by
      have := packed_lt_bound hb
      omega)
  · exact hb
  · rw [packed_unpack]

/-- `nextUp` 对应打包位模式恰好加一。 -/
theorem unpack_nextUp {b : F64Bits} (hb : b.WellFormed) :
    unpack (b.packed + 1) = b.nextUp := by
  have hp : 0 < 2 ^ 52 := by decide
  have hfrac := hb.2
  by_cases hlt : b.frac < 2 ^ 52 - 1
  · rw [nextUp_of_lt hlt]
    unfold unpack packed
    have hdiv : (b.exp * 2 ^ 52 + b.frac + 1) / 2 ^ 52 = b.exp := by
      rw [Nat.add_assoc, Nat.mul_comm b.exp (2 ^ 52), Nat.mul_add_div hp]
      have : b.frac + 1 < 2 ^ 52 := by omega
      rw [Nat.div_eq_of_lt this, Nat.add_zero]
    have hmod : (b.exp * 2 ^ 52 + b.frac + 1) % 2 ^ 52 = b.frac + 1 := by
      rw [Nat.add_assoc, Nat.mul_comm b.exp (2 ^ 52), Nat.mul_add_mod]
      have : b.frac + 1 < 2 ^ 52 := by omega
      exact Nat.mod_eq_of_lt this
    simp only [hdiv, hmod]
  · have heq : b.frac = 2 ^ 52 - 1 := by omega
    rw [nextUp_of_ge hlt]
    unfold unpack packed
    have hsum : b.exp * 2 ^ 52 + b.frac + 1 = (b.exp + 1) * 2 ^ 52 := by
      rw [heq]; omega
    rw [hsum, Nat.mul_comm (b.exp + 1) (2 ^ 52), Nat.mul_div_cancel_left _ hp,
      Nat.mul_mod_right]

/-- 相邻打包位模式的 `scaled` 值严格递增。 -/
theorem scaled_unpack_succ {p : Nat} (hp : p + 1 < 2047 * 2 ^ 52) :
    (unpack p).scaled < (unpack (p + 1)).scaled := by
  have hw : (unpack p).WellFormed := unpack_wellFormed (by omega)
  have hnext : unpack (p + 1) = (unpack p).nextUp := by
    have := unpack_nextUp (b := unpack p) hw
    rw [packed_unpack] at this
    exact this
  rw [hnext]
  exact scaled_nextUp_gt (unpack p) hw

/-- 打包值严格递增的合法位模式，其缩放值也严格递增。 -/
theorem scaled_unpack_lt {p q : Nat} (hpq : p < q) (hq : q < 2047 * 2 ^ 52) :
    (unpack p).scaled < (unpack q).scaled := by
  induction q with
  | zero => omega
  | succ q ih =>
      by_cases heq : p = q
      · subst heq
        exact scaled_unpack_succ (by omega)
      · have hlt : p < q := by omega
        have h1 : (unpack p).scaled < (unpack q).scaled := ih hlt (by omega)
        have h2 : (unpack q).scaled < (unpack (q + 1)).scaled :=
          scaled_unpack_succ (by omega)
        exact Nat.lt_trans h1 h2

theorem scaled_packed_lt {b c : F64Bits} (hb : b.WellFormed) (hc : c.WellFormed)
    (hlt : b.packed < c.packed) : b.scaled < c.scaled := by
  have hb_eq : unpack b.packed = b := unpack_packed hb
  have hc_eq : unpack c.packed = c := unpack_packed hc
  have hqmax : c.packed < 2047 * 2 ^ 52 := packed_lt_bound hc
  have h := scaled_unpack_lt hlt hqmax
  rw [hb_eq, hc_eq] at h
  exact h


/-- `num/den` 按 `2^32` 放大后的二进制位指数：`⌊log2 (num·2^32/den)⌋`。 -/
def floorK (num den : Nat) : Nat :=
  Nat.log2 ((num * 2 ^ 32) / den)

theorem floorK_bounds {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    den * 2 ^ (floorK num den) ≤ num * 2 ^ 32 ∧
      num * 2 ^ 32 < den * 2 ^ (floorK num den + 1) ∧
      floorK num den ≤ 63 := by
  let y := (num * 2 ^ 32) / den
  have hdenpos : 0 < den := by omega
  have hypos : 0 < y := by
    apply Nat.div_pos
    · omega
    · exact hdenpos
  have hyge : den * y ≤ num * 2 ^ 32 := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self (num * 2 ^ 32) den
  have hylt : num * 2 ^ 32 < den * (y + 1) := by
    have hmod := Nat.div_add_mod (num * 2 ^ 32) den
    have hrem := Nat.mod_lt (num * 2 ^ 32) hdenpos
    calc num * 2 ^ 32 = den * y + num * 2 ^ 32 % den := hmod.symm
      _ < den * y + den := Nat.add_lt_add_left hrem (den * y)
      _ = den * (y + 1) := by rw [Nat.mul_add, Nat.mul_one]
  have hloglo : 2 ^ y.log2 ≤ y := Nat.log2_self_le (by omega)
  have hloghi : y < 2 ^ (y.log2 + 1) :=
    (Nat.log2_lt (n := y) (k := y.log2 + 1) (by omega)).mp (Nat.lt_succ_self _)
  have hy64 : y < 2 ^ 64 := by
    have hmax : num * 2 ^ 32 < 2 ^ 64 := by
      have : num < 2 ^ 32 := by omega
      calc num * 2 ^ 32 < 2 ^ 32 * 2 ^ 32 :=
          Nat.mul_lt_mul_of_pos_right this (Nat.pow_pos (by decide))
        _ = 2 ^ 64 := by rw [← Nat.pow_add]
    have hdiv : y ≤ num * 2 ^ 32 := Nat.div_le_self _ _
    omega
  have hKl : den * 2 ^ y.log2 ≤ num * 2 ^ 32 := by
    calc den * 2 ^ y.log2 ≤ den * y := Nat.mul_le_mul_left den hloglo
      _ ≤ num * 2 ^ 32 := hyge
  have hKu : num * 2 ^ 32 < den * 2 ^ (y.log2 + 1) := by
    have hle : y + 1 ≤ 2 ^ (y.log2 + 1) := by omega
    calc num * 2 ^ 32 < den * (y + 1) := hylt
      _ ≤ den * 2 ^ (y.log2 + 1) := Nat.mul_le_mul_left den hle
  have hK63 : y.log2 ≤ 63 := by
    have hlog64 : y.log2 < 64 :=
      (Nat.log2_lt (n := y) (k := 64) (by omega)).mpr hy64
    omega
  exact ⟨hKl, hKu, hK63⟩

/-- 归一化后的 53 位有效数分子 `A = num · 2^(84-K)`。 -/
def normNumerator (num den : Nat) : Nat :=
  num * 2 ^ (84 - floorK num den)

/-- `normNumerator / den` 落在 `[2^52, 2^53)`，即有效数正好 53 位。 -/
theorem normNumerator_bounds {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    den * 2 ^ 52 ≤ normNumerator num den ∧
      normNumerator num den < den * 2 ^ 53 := by
  obtain ⟨hKl, hKu, hK63⟩ := floorK_bounds hnum0 hnum hden0 hden
  let K := floorK num den
  have hK84 : K ≤ 84 := by omega
  let A := num * 2 ^ (84 - K)
  constructor
  · -- 下界：两边乘 2^(84-K)
    have hm := Nat.mul_le_mul_right (2 ^ (84 - K)) hKl
    have hleft : den * 2 ^ K * 2 ^ (84 - K) = den * 2 ^ 52 * 2 ^ 32 := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : K + (84 - K) = 52 + 32 := by omega
      rw [hexp, Nat.pow_add]
      rw [← Nat.mul_assoc]
    have hright : num * 2 ^ 32 * 2 ^ (84 - K) = A * 2 ^ 32 := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : 32 + (84 - K) = (84 - K) + 32 := by omega
      rw [hexp, Nat.pow_add]
      rw [← Nat.mul_assoc]
    rw [hleft, hright] at hm
    exact Nat.le_of_mul_le_mul_right hm (by decide)
  · -- 上界
    have hm := Nat.mul_lt_mul_of_pos_right hKu (Nat.pow_pos (n := 84 - K) (by decide : 0 < 2))
    have hleft : num * 2 ^ 32 * 2 ^ (84 - K) = A * 2 ^ 32 := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : 32 + (84 - K) = (84 - K) + 32 := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
    have hright : den * 2 ^ (K + 1) * 2 ^ (84 - K) = den * 2 ^ 53 * 2 ^ 32 := by
      rw [Nat.mul_assoc, ← Nat.pow_add]
      have hexp : K + 1 + (84 - K) = 53 + 32 := by omega
      rw [hexp, Nat.pow_add, ← Nat.mul_assoc]
    rw [hleft, hright] at hm
    exact Nat.lt_of_mul_lt_mul_right hm


/-- 53 位有效数的最近舍入：`q = A/den`，余数过半进位，余数正好一半时取偶数。 -/
def roundSig (A den : Nat) : Nat :=
  if 2 * (A % den) < den then A / den
  else if den < 2 * (A % den) then A / den + 1
  else if (A / den) % 2 = 0 then A / den
  else A / den + 1

/-- 由归一化指数 `K` 与已舍入的 53 位有效数 `R` 组装 binary64 位模式。 -/
def ofSig (K R : Nat) : F64Bits :=
  if R < 2 ^ 53 then
    { exp := K + 991, frac := R - 2 ^ 52 }
  else
    { exp := K + 992, frac := 0 }

/-- 把有理数 `num/den` 按 IEEE-754 round-to-nearest-even 做 binary64 除法舍入。 -/
def rneDivBits (num den : Nat) : F64Bits :=
  ofSig (floorK num den) (roundSig (normNumerator num den) den)

theorem roundSig_bounds {A den : Nat} (hden : 0 < den)
    (hlo : den * 2 ^ 52 ≤ A) (hhi : A < den * 2 ^ 53) :
    2 ^ 52 ≤ roundSig A den ∧ roundSig A den ≤ 2 ^ 53 ∧
      (roundSig A den = A / den ∨ roundSig A den = A / den + 1) := by
  have hqlo : 2 ^ 52 ≤ A / den := by
    rw [Nat.le_div_iff_mul_le hden]
    rw [Nat.mul_comm]
    exact hlo
  have hqhi : A / den < 2 ^ 53 := by
    rw [Nat.div_lt_iff_lt_mul hden]
    rw [Nat.mul_comm]
    exact hhi
  unfold roundSig
  split
  · exact ⟨hqlo, by omega, Or.inl rfl⟩
  · split
    · exact ⟨by omega, hqhi, Or.inr rfl⟩
    · split
      · exact ⟨hqlo, by omega, Or.inl rfl⟩
      · exact ⟨by omega, by omega, Or.inr rfl⟩

theorem ofSig_scaled {K R : Nat} (hlo : 2 ^ 52 ≤ R) (hhi : R ≤ 2 ^ 53) :
    (ofSig K R).scaled = R * 2 ^ (K + 990) := by
  unfold ofSig
  by_cases hlt : R < 2 ^ 53
  · simp only [hlt, ↓reduceIte]
    unfold scaled
    have hne : ¬ (K + 991 = 0) := by omega
    simp only [hne, ↓reduceIte]
    have hsub : K + 991 - 1 = K + 990 := by omega
    have hfrac : R - 2 ^ 52 + 2 ^ 52 = R := by omega
    rw [hsub, hfrac]
  · have heq : R = 2 ^ 53 := by omega
    simp only [hlt, ↓reduceIte]
    unfold scaled
    have hne : ¬ (K + 992 = 0) := by omega
    simp only [hne, ↓reduceIte, Nat.zero_add]
    have hsub : K + 992 - 1 = K + 990 + 1 := by omega
    rw [hsub, Nat.pow_succ 2 (K + 990), heq]
    have hpow : 2 ^ 53 = 2 ^ 52 * 2 := by rw [← Nat.pow_succ]
    rw [hpow, ← Nat.mul_assoc, Nat.mul_comm (2 ^ 52 * 2 ^ (K + 990)) 2,
      ← Nat.mul_assoc, Nat.mul_comm 2 (2 ^ 52)]

theorem rneDivBits_wellFormed {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    (rneDivBits num den).WellFormed := by
  have hK63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  have hdenpos : 0 < den := by omega
  obtain ⟨hRlo, hRhi, _⟩ := roundSig_bounds hdenpos hAlo hAhi
  unfold rneDivBits ofSig
  by_cases hlt : roundSig (normNumerator num den) den < 2 ^ 53
  · simp only [hlt, ↓reduceIte]
    constructor
    · change floorK num den + 991 ≤ 2046
      omega
    · change roundSig (normNumerator num den) den - 2 ^ 52 ≤ 2 ^ 52 - 1
      omega
  · simp only [hlt, ↓reduceIte]
    constructor
    · change floorK num den + 992 ≤ 2046
      omega
    · change 0 ≤ 2 ^ 52 - 1
      omega

theorem rneDivBits_scaled {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    (rneDivBits num den).scaled =
      roundSig (normNumerator num den) den * 2 ^ (floorK num den + 990) := by
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  have hdenpos : 0 < den := by omega
  obtain ⟨hRlo, hRhi, _⟩ := roundSig_bounds hdenpos hAlo hAhi
  unfold rneDivBits
  exact ofSig_scaled hRlo hRhi

theorem normNumerator_mul_pow {num den : Nat} (hK84 : floorK num den ≤ 84) :
    normNumerator num den * 2 ^ (floorK num den + 990) = num * 2 ^ 1074 := by
  unfold normNumerator
  rw [Nat.mul_assoc, ← Nat.pow_add]
  have hexp : 84 - floorK num den + (floorK num den + 990) = 1074 := by omega
  rw [hexp]


/-- 合法位模式打包值不增时缩放值也不增。 -/
theorem scaled_packed_le {b c : F64Bits} (hb : b.WellFormed) (hc : c.WellFormed)
    (hle : b.packed ≤ c.packed) : b.scaled ≤ c.scaled := by
  rcases Nat.lt_or_eq_of_le hle with hlt | heq
  · exact Nat.le_of_lt (scaled_packed_lt hb hc hlt)
  · have hbc : b = c := packed_injective hb hc heq
    subst hbc
    exact Nat.le_refl _

/-- 有效数加一时，如果未从 `2^53` 进位到下一指数，位模式就是 `ofSig` 的结果。 -/
theorem ofSig_nextUp {K R : Nat} (hlo : 2 ^ 52 ≤ R) (hhi : R < 2 ^ 53) :
    (ofSig K R).nextUp = ofSig K (R + 1) := by
  by_cases hcarry : R + 1 < 2 ^ 53
  · have hlt : R < 2 ^ 53 := hhi
    simp only [ofSig, hlt, hcarry, ↓reduceIte]
    have hfrac : R - 2 ^ 52 < 2 ^ 52 - 1 := by omega
    rw [nextUp_of_lt (b := { exp := K + 991, frac := R - 2 ^ 52 }) hfrac]
    have hfield : R - 2 ^ 52 + 1 = R + 1 - 2 ^ 52 := by omega
    rw [hfield]
  · have heq : R = 2 ^ 53 - 1 := by omega
    have hlt : R < 2 ^ 53 := hhi
    simp only [ofSig, hlt, hcarry, ↓reduceIte]
    have hfrac : ¬ (R - 2 ^ 52 < 2 ^ 52 - 1) := by omega
    rw [nextUp_of_ge (b := { exp := K + 991, frac := R - 2 ^ 52 }) hfrac]

theorem mul_pow_le_iff {a b P : Nat} (hP : 0 < P) : a * P ≤ b * P ↔ a ≤ b :=
  ⟨fun h => Nat.le_of_mul_le_mul_right h hP, fun h => Nat.mul_le_mul_right P h⟩

theorem rneDivBits_covers_iff {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    (rneDivBits num den).Covers num den ↔
      normNumerator num den ≤ roundSig (normNumerator num den) den * den := by
  let K := floorK num den
  have hK63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  have hnorm := normNumerator_mul_pow (num := num) (den := den) (by omega : K ≤ 84)
  have hscaled := rneDivBits_scaled hnum0 hnum hden0 hden
  have hP : 0 < 2 ^ (K + 990) := Nat.pow_pos (by decide : 0 < 2)
  unfold Covers
  rw [hscaled]
  have hlhs : num * 2 ^ 1074 = normNumerator num den * 2 ^ (K + 990) := hnorm.symm
  have hrhs : roundSig (normNumerator num den) den * 2 ^ (K + 990) * den =
      roundSig (normNumerator num den) den * den * 2 ^ (K + 990) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (K + 990)) den, ← Nat.mul_assoc]
  rw [hlhs, hrhs]
  exact mul_pow_le_iff hP


theorem ofSig_wellFormed {K R : Nat} (hK : K ≤ 63)
    (hlo : 2 ^ 52 ≤ R) (hhi : R ≤ 2 ^ 53) : (ofSig K R).WellFormed := by
  unfold ofSig
  by_cases hlt : R < 2 ^ 53
  · simp only [hlt, ↓reduceIte]
    constructor
    · change K + 991 ≤ 2046
      omega
    · change R - 2 ^ 52 ≤ 2 ^ 52 - 1
      omega
  · simp only [hlt, ↓reduceIte]
    constructor
    · change K + 992 ≤ 2046
      omega
    · change 0 ≤ 2 ^ 52 - 1
      omega

theorem ofSig_covers_iff {num den K S : Nat}
    (hSlo : 2 ^ 52 ≤ S) (hShi : S ≤ 2 ^ 53)
    (hnorm : normNumerator num den * 2 ^ (K + 990) = num * 2 ^ 1074) :
    (ofSig K S).Covers num den ↔ normNumerator num den ≤ S * den := by
  have hscaled := ofSig_scaled (K := K) (R := S) hSlo hShi
  have hP : 0 < 2 ^ (K + 990) := Nat.pow_pos (by decide : 0 < 2)
  unfold Covers
  rw [hscaled]
  have hlhs : num * 2 ^ 1074 = normNumerator num den * 2 ^ (K + 990) := hnorm.symm
  have hrhs : S * 2 ^ (K + 990) * den = S * den * 2 ^ (K + 990) := by
    rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (K + 990)) den, ← Nat.mul_assoc]
  rw [hlhs, hrhs]
  exact mul_pow_le_iff hP

theorem roundSig_eq_succ_pos {A den : Nat} (hden : 0 < den)
    (h : roundSig A den = A / den + 1) : 0 < A % den := by
  unfold roundSig at h
  split at h
  · omega
  · split at h
    · omega
    · split at h
      · omega
      · omega

theorem normNumerator_div_mod_eq {num den : Nat} :
    normNumerator num den = den * (normNumerator num den / den) +
      normNumerator num den % den :=
  (Nat.div_add_mod (normNumerator num den) den).symm

theorem rneDivBits_cover_or_next {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    (rneDivBits num den).Covers num den ∨
      (rneDivBits num den).nextUp.Covers num den := by
  let K := floorK num den
  let A := normNumerator num den
  let q := A / den
  let r := A % den
  let R := roundSig A den
  have hK63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  have hdenpos : 0 < den := by omega
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  obtain ⟨hRlo, hRhi, hRcase⟩ := roundSig_bounds hdenpos hAlo hAhi
  have hqlo : 2 ^ 52 ≤ q := by
    rw [Nat.le_div_iff_mul_le hdenpos, Nat.mul_comm]
    exact hAlo
  have hqhi : q < 2 ^ 53 := by
    rw [Nat.div_lt_iff_lt_mul hdenpos, Nat.mul_comm]
    exact hAhi
  have hqle : q ≤ 2 ^ 53 := by omega
  have hnorm : normNumerator num den * 2 ^ (K + 990) = num * 2 ^ 1074 :=
    normNumerator_mul_pow (num := num) (den := den) (by omega : K ≤ 84)
  have hmod : normNumerator num den = den * q + r :=
    (Nat.div_add_mod (normNumerator num den) den).symm
  have hrem : r < den := Nat.mod_lt A hdenpos
  unfold rneDivBits
  change (ofSig K (roundSig (normNumerator num den) den)).Covers num den ∨
    (ofSig K (roundSig (normNumerator num den) den)).nextUp.Covers num den
  rcases hRcase with hRq | hRsucc
  · have hRq' : roundSig (normNumerator num den) den = q := hRq
    rw [hRq']
    by_cases hr0 : r = 0
    · left
      rw [ofSig_covers_iff hqlo hqle hnorm]
      rw [Nat.mul_comm q den]
      omega
    · right
      rw [ofSig_nextUp (K := K) hqlo hqhi]
      rw [ofSig_covers_iff (K := K) (S := q + 1) (by omega) (by omega) hnorm]
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q den]
      omega
  · have hRsucc' : roundSig (normNumerator num den) den = q + 1 := hRsucc
    left
    rw [hRsucc']
    rw [ofSig_covers_iff (K := K) (S := q + 1) (by omega) (by omega) hnorm]
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm q den]
    omega

theorem rneDivBits_prev_no_cover {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1)
    {c : F64Bits} (hc : c.WellFormed)
    (hlt : c.packed < (rneDivBits num den).packed) :
    ¬ c.Covers num den := by
  let K := floorK num den
  let A := normNumerator num den
  let q := A / den
  let r := A % den
  let R := roundSig A den
  have hK63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  have hdenpos : 0 < den := by omega
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  obtain ⟨hRlo, hRhi, hRcase⟩ := roundSig_bounds hdenpos hAlo hAhi
  have hqlo : 2 ^ 52 ≤ q := by
    rw [Nat.le_div_iff_mul_le hdenpos, Nat.mul_comm]
    exact hAlo
  have hqhi : q < 2 ^ 53 := by
    rw [Nat.div_lt_iff_lt_mul hdenpos, Nat.mul_comm]
    exact hAhi
  have hqle : q ≤ 2 ^ 53 := by omega
  have hnorm : normNumerator num den * 2 ^ (K + 990) = num * 2 ^ 1074 :=
    normNumerator_mul_pow (num := num) (den := den) (by omega : K ≤ 84)
  have hmod : normNumerator num den = den * q + r :=
    (Nat.div_add_mod (normNumerator num den) den).symm
  have hrem : r < den := Nat.mod_lt A hdenpos
  have hqW : (ofSig K q).WellFormed := ofSig_wellFormed hK63 hqlo hqle
  have hqscaled : (ofSig K q).scaled = q * 2 ^ (K + 990) :=
    ofSig_scaled hqlo hqle
  have hP : 0 < 2 ^ (K + 990) := Nat.pow_pos (by decide : 0 < 2)
  unfold rneDivBits at hlt
  change ¬ c.Covers num den
  unfold Covers
  rcases hRcase with hRq | hRsucc
  · -- R = q：c.packed < (ofSig K q).packed
    have hRq' : roundSig (normNumerator num den) den = q := hRq
    have hltq : c.packed < (ofSig K q).packed := by
      rw [hRq'] at hlt
      exact hlt
    have hclt : c.scaled < q * 2 ^ (K + 990) := by
      have := scaled_packed_lt hc hqW hltq
      simpa [hqscaled] using this
    have hmul := Nat.mul_lt_mul_of_pos_right hclt hdenpos
    have hprod : q * 2 ^ (K + 990) * den = den * q * 2 ^ (K + 990) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (K + 990)) den, ← Nat.mul_assoc,
        Nat.mul_comm q den]
    have hleA : den * q ≤ normNumerator num den := by omega
    have hleP := Nat.mul_le_mul_right (2 ^ (K + 990)) hleA
    have hltN : c.scaled * den < normNumerator num den * 2 ^ (K + 990) := by
      rw [hprod] at hmul
      omega
    rw [hnorm] at hltN
    exact Nat.not_le.mpr hltN
  · -- R = q + 1：c.packed ≤ (ofSig K q).packed
    have hRsucc' : roundSig (normNumerator num den) den = q + 1 := hRsucc
    have hsuccQ : (ofSig K q).nextUp = ofSig K (q + 1) :=
      ofSig_nextUp hqlo hqhi
    have hsuccPacked : (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 := by
      rw [← hsuccQ]
      exact packed_nextUp (ofSig K q) hqW
    have hleQ : c.packed ≤ (ofSig K q).packed := by
      have hlt' : c.packed < (ofSig K (q + 1)).packed := by
        rw [hRsucc'] at hlt
        exact hlt
      omega
    have hcle : c.scaled ≤ q * 2 ^ (K + 990) := by
      have := scaled_packed_le hc hqW hleQ
      simpa [hqscaled] using this
    have hrpos : 0 < r := by
      apply roundSig_eq_succ_pos hdenpos
      exact hRsucc'
    have hdenqlt : den * q < A := by omega
    have hmul := Nat.mul_le_mul_right den hcle
    have hprod : q * 2 ^ (K + 990) * den = den * q * 2 ^ (K + 990) := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ (K + 990)) den, ← Nat.mul_assoc,
        Nat.mul_comm q den]
    rw [hprod] at hmul
    have hltP := Nat.mul_lt_mul_of_pos_right hdenqlt hP
    have hltN : c.scaled * den < A * 2 ^ (K + 990) :=
      Nat.lt_of_le_of_lt hmul hltP
    rw [hnorm] at hltN
    exact Nat.not_le.mpr hltN

theorem rneDivBits_upperStep_least_cover {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    (upperStep num den (rneDivBits num den)).Covers num den ∧
      ∀ c : F64Bits, c.WellFormed →
        c.packed < (upperStep num den (rneDivBits num den)).packed →
          ¬ c.Covers num den := by
  have hw := rneDivBits_wellFormed hnum0 hnum hden0 hden
  have hcover := rneDivBits_cover_or_next hnum0 hnum hden0 hden
  have hprev : ∀ c : F64Bits, c.WellFormed →
      c.packed < (rneDivBits num den).packed → ¬ c.Covers num den :=
    fun c hc hlt => rneDivBits_prev_no_cover hnum0 hnum hden0 hden hc hlt
  exact upperStep_minimal hw hcover hprev


theorem roundSig_eq_div_rem_le {A den : Nat}
    (h : roundSig A den = A / den) : 2 * (A % den) ≤ den := by
  unfold roundSig at h
  by_cases h1 : 2 * (A % den) < den
  · simp only [h1, ↓reduceIte] at h
    omega
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : den < 2 * (A % den)
    · simp only [h2, ↓reduceIte] at h
      omega
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (A / den) % 2 = 0
      · simp only [h3, ↓reduceIte] at h
        omega
      · simp only [h3, ↓reduceIte] at h
        omega

theorem roundSig_eq_succ_rem_ge {A den : Nat}
    (h : roundSig A den = A / den + 1) : den ≤ 2 * (A % den) := by
  unfold roundSig at h
  by_cases h1 : 2 * (A % den) < den
  · simp only [h1, ↓reduceIte] at h
    omega
  · simp only [h1, ↓reduceIte] at h
    by_cases h2 : den < 2 * (A % den)
    · simp only [h2, ↓reduceIte] at h
      omega
    · simp only [h2, ↓reduceIte] at h
      by_cases h3 : (A / den) % 2 = 0
      · simp only [h3, ↓reduceIte] at h
        omega
      · simp only [h3, ↓reduceIte] at h
        omega

theorem roundSig_tie_cases {A den : Nat} (ht : 2 * (A % den) = den) :
    (roundSig A den = A / den ∧ (A / den) % 2 = 0) ∨
      (roundSig A den = A / den + 1 ∧ (A / den + 1) % 2 = 0) := by
  unfold roundSig
  have h1 : ¬ (2 * (A % den) < den) := by omega
  have h2 : ¬ (den < 2 * (A % den)) := by omega
  simp only [h1, h2, ↓reduceIte]
  by_cases he : (A / den) % 2 = 0
  · simp [he]
  · have hodd : (A / den) % 2 = 1 := by omega
    have hsucc : (A / den + 1) % 2 = 0 := by omega
    simp [he, hsucc]

theorem absDiff_eq_sub_left {x N : Nat} (h : x ≤ N) : absDiff x N = N - x := by
  unfold absDiff
  simp only [h, ↓reduceIte]

theorem absDiff_eq_sub_right {x N : Nat} (h : N ≤ x) : absDiff x N = x - N := by
  unfold absDiff
  rcases Nat.lt_or_eq_of_le h with hlt | heq
  · have hnot : ¬ (x ≤ N) := Nat.not_le.mpr hlt
    simp only [hnot, ↓reduceIte]
  · subst heq
    simp only [Nat.le_refl, ↓reduceIte, Nat.sub_self]

theorem scaled_den_rearrange (R P den : Nat) :
    R * P * den = R * den * P := by
  rw [Nat.mul_assoc, Nat.mul_comm P den, ← Nat.mul_assoc]

theorem ofSig_succ_packed {K q : Nat} (hK : K ≤ 63)
    (hlo : 2 ^ 52 ≤ q) (hhi : q < 2 ^ 53) :
    (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 := by
  have hw : (ofSig K q).WellFormed :=
    ofSig_wellFormed (K := K) (R := q) hK hlo (by omega)
  rw [← ofSig_nextUp hlo hhi]
  exact packed_nextUp (ofSig K q) hw

theorem frac_even_of_sig {K R : Nat} (hlo : 2 ^ 52 ≤ R) (hhi : R ≤ 2 ^ 53)
    (heven : R % 2 = 0) : (ofSig K R).frac % 2 = 0 := by
  unfold ofSig
  by_cases hlt : R < 2 ^ 53
  · simp only [hlt, ↓reduceIte]
    have hpow : (2 ^ 52) % 2 = 0 := by decide
    omega
  · simp only [hlt, ↓reduceIte]


theorem AP_eq (A den q r P : Nat) (h : A = den * q + r) :
    A * P = den * q * P + r * P := by
  rw [h, Nat.add_mul]

theorem qdenP_le_AP (A den q r P : Nat) (h : A = den * q + r) :
    q * den * P ≤ A * P := by
  have hle : den * q ≤ A := by omega
  have hm := Nat.mul_le_mul_right P hle
  have heq : q * den * P = den * q * P := by rw [Nat.mul_comm q den]
  rw [heq]
  exact hm

theorem AP_sub_qdenP (A den q r P : Nat) (h : A = den * q + r) :
    A * P - q * den * P = r * P := by
  have heq : q * den * P = den * q * P := by rw [Nat.mul_comm q den]
  rw [heq, AP_eq A den q r P h, Nat.add_sub_cancel_left]

theorem succ_qdenP_eq (q den P : Nat) :
    (q + 1) * den * P = den * q * P + den * P := by
  have h1 : (q + 1) * den = q * den + den := by
    rw [Nat.add_mul, Nat.one_mul]
  rw [h1, Nat.add_mul]
  have hq : q * den * P = den * q * P := by rw [Nat.mul_comm q den]
  rw [hq]

theorem AP_lt_succ_qdenP (A den q r P : Nat) (h : A = den * q + r)
    (hrem : r < den) (hP : 0 < P) :
    A * P < (q + 1) * den * P := by
  rw [succ_qdenP_eq, AP_eq A den q r P h]
  apply Nat.add_lt_add_left
  exact Nat.mul_lt_mul_of_pos_right hrem hP

theorem succ_qdenP_sub_AP (A den q r P : Nat) (h : A = den * q + r)
    (_hrem : r < den) (_hP : 0 < P) :
    (q + 1) * den * P - A * P = (den - r) * P := by
  rw [succ_qdenP_eq, AP_eq A den q r P h]
  have hsub : den * P - r * P = (den - r) * P := (Nat.sub_mul den r P).symm
  omega

theorem mul_lt_mul_right_den {a b den : Nat} (h : a < b) (hden : 0 < den) :
    a * den < b * den := Nat.mul_lt_mul_of_pos_right h hden


theorem rneDivBits_isNearest {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    IsNearest num den (rneDivBits num den) := by
  refine ⟨rneDivBits_wellFormed hnum0 hnum hden0 hden, ?_⟩
  intro c hc
  have hK63 : floorK num den ≤ 63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  have hdenpos : 0 < den := by omega
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  obtain ⟨hRlo, hRhi, hRcase⟩ := roundSig_bounds hdenpos hAlo hAhi
  let K := floorK num den
  let A := normNumerator num den
  let q := A / den
  let r := A % den
  let R := roundSig A den
  let P := 2 ^ (K + 990)
  have hP : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hmod : A = den * q + r := (Nat.div_add_mod A den).symm
  have hrem : r < den := Nat.mod_lt A hdenpos
  have hqlo : 2 ^ 52 ≤ q := by
    change 2 ^ 52 ≤ A / den
    rw [Nat.le_div_iff_mul_le hdenpos, Nat.mul_comm]
    exact hAlo
  have hqhi : q < 2 ^ 53 := by
    change A / den < 2 ^ 53
    rw [Nat.div_lt_iff_lt_mul hdenpos, Nat.mul_comm]
    exact hAhi
  have hqle : q ≤ 2 ^ 53 := by omega
  have hnorm : A * P = num * 2 ^ 1074 :=
    normNumerator_mul_pow (num := num) (den := den) (by omega : floorK num den ≤ 84)
  have hb_scaled : (rneDivBits num den).scaled = R * P :=
    rneDivBits_scaled hnum0 hnum hden0 hden
  have hbW : (ofSig K R).WellFormed := ofSig_wellFormed hK63 hRlo hRhi
  have hRcase' : R = q ∨ R = q + 1 := hRcase
  unfold f64Distance
  change absDiff ((rneDivBits num den).scaled * den) (num * 2 ^ 1074) ≤
    absDiff (c.scaled * den) (num * 2 ^ 1074)
  rw [hb_scaled, ← hnorm]
  rcases Nat.lt_trichotomy c.packed (ofSig K R).packed with hlt | heq | hgt
  · have hcsc_lt : c.scaled < R * P := by
      have h1 := scaled_packed_lt hc hbW hlt
      rwa [ofSig_scaled (K := K) (R := R) hRlo hRhi] at h1
    rcases hRcase' with hRq | hRsucc
    · have hbden : R * P * den = q * den * P := by
        rw [hRq, scaled_den_rearrange q P den]
      have hb_le : R * P * den ≤ A * P := by
        rw [hbden]
        exact qdenP_le_AP A den q r P hmod
      have hc_lt : c.scaled * den < R * P * den :=
        Nat.mul_lt_mul_of_pos_right hcsc_lt hdenpos
      have hc_le : c.scaled * den ≤ A * P :=
        Nat.le_trans (Nat.le_of_lt hc_lt) hb_le
      rw [absDiff_eq_sub_left hb_le, absDiff_eq_sub_left hc_le]
      omega
    · have hof : ofSig K R = ofSig K (q + 1) := by rw [hRsucc]
      have hsuccpack : (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 :=
        ofSig_succ_packed hK63 hqlo hqhi
      have hlt' : c.packed < (ofSig K (q + 1)).packed := by
        rw [hof] at hlt
        exact hlt
      have hcle_pack : c.packed ≤ (ofSig K q).packed := by
        rw [hsuccpack] at hlt'
        omega
      have hqW : (ofSig K q).WellFormed := ofSig_wellFormed hK63 hqlo hqle
      have hcle_scaled : c.scaled ≤ q * P := by
        have h1 := scaled_packed_le hc hqW hcle_pack
        rwa [ofSig_scaled (K := K) (R := q) hqlo hqle] at h1
      have hc_le : c.scaled * den ≤ A * P := by
        have hm := Nat.mul_le_mul_right den hcle_scaled
        rw [scaled_den_rearrange q P den] at hm
        exact Nat.le_trans hm (qdenP_le_AP A den q r P hmod)
      have hb_eqden : R * P * den = (q + 1) * den * P := by
        rw [hRsucc, scaled_den_rearrange (q + 1) P den]
      have hb_ge : A * P ≤ R * P * den := by
        rw [hb_eqden]
        exact Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)
      rw [absDiff_eq_sub_right hb_ge, absDiff_eq_sub_left hc_le]
      have hL : R * P * den - A * P = (den - r) * P := by
        rw [hb_eqden]
        exact succ_qdenP_sub_AP A den q r P hmod hrem hP
      rw [hL]
      have hRsucc0 : roundSig A den = A / den + 1 := hRsucc
      have hrem_ge : den ≤ 2 * r := roundSig_eq_succ_rem_ge hRsucc0
      have hdr : (den - r) * P ≤ r * P := by
        have hle : den - r ≤ r := by omega
        exact Nat.mul_le_mul_right P hle
      have hcden_le_q : c.scaled * den ≤ q * den * P := by
        have hm := Nat.mul_le_mul_right den hcle_scaled
        rwa [scaled_den_rearrange q P den] at hm
      have hsub := Nat.sub_le_sub_left hcden_le_q (A * P)
      rw [AP_sub_qdenP A den q r P hmod] at hsub
      exact Nat.le_trans hdr hsub
  · have hcb : c = ofSig K R := packed_injective hc hbW heq
    rw [hcb, ofSig_scaled (K := K) (R := R) hRlo hRhi]
    exact Nat.le_refl _
  · have hcsc_gt : R * P < c.scaled := by
      have h1 := scaled_packed_lt hbW hc hgt
      rwa [ofSig_scaled (K := K) (R := R) hRlo hRhi] at h1
    rcases hRcase' with hRq | hRsucc
    · have hbden : R * P * den = q * den * P := by
        rw [hRq, scaled_den_rearrange q P den]
      have hb_le : R * P * den ≤ A * P := by
        rw [hbden]
        exact qdenP_le_AP A den q r P hmod
      have hof : ofSig K R = ofSig K q := by rw [hRq]
      have hsuccpack : (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 :=
        ofSig_succ_packed hK63 hqlo hqhi
      have hgt' : (ofSig K q).packed < c.packed := by
        rw [hof] at hgt
        exact hgt
      have hp_le : (ofSig K (q + 1)).packed ≤ c.packed := by omega
      have hq1hi : q + 1 ≤ 2 ^ 53 := by omega
      have hq1W : (ofSig K (q + 1)).WellFormed :=
        ofSig_wellFormed hK63 (by omega : 2 ^ 52 ≤ q + 1) hq1hi
      have hc_ge_scaled : (q + 1) * P ≤ c.scaled := by
        have h1 := scaled_packed_le hq1W hc hp_le
        rwa [ofSig_scaled (K := K) (R := q + 1) (by omega) hq1hi] at h1
      have hc_ge : (q + 1) * den * P ≤ c.scaled * den := by
        have hm := Nat.mul_le_mul_right den hc_ge_scaled
        rwa [scaled_den_rearrange (q + 1) P den] at hm
      have hc_geN : A * P ≤ c.scaled * den :=
        Nat.le_trans (Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)) hc_ge
      rw [absDiff_eq_sub_left hb_le, absDiff_eq_sub_right hc_geN]
      have hb_sub : A * P - R * P * den = r * P := by
        rw [hbden]
        exact AP_sub_qdenP A den q r P hmod
      rw [hb_sub]
      have hRq0 : roundSig A den = A / den := hRq
      have hrem_le : 2 * r ≤ den := roundSig_eq_div_rem_le hRq0
      have hr_le : r * P ≤ (den - r) * P := by
        have hle : r ≤ den - r := by omega
        exact Nat.mul_le_mul_right P hle
      have hsub : (q + 1) * den * P - A * P ≤ c.scaled * den - A * P :=
        Nat.sub_le_sub_right hc_ge (A * P)
      rw [succ_qdenP_sub_AP A den q r P hmod hrem hP] at hsub
      exact Nat.le_trans hr_le hsub
    · have hb_eqden : R * P * den = (q + 1) * den * P := by
        rw [hRsucc, scaled_den_rearrange (q + 1) P den]
      have hb_ge : A * P ≤ R * P * den := by
        rw [hb_eqden]
        exact Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)
      have hc_gt_den : R * P * den < c.scaled * den :=
        Nat.mul_lt_mul_of_pos_right hcsc_gt hdenpos
      have hc_ge : A * P ≤ c.scaled * den :=
        Nat.le_trans hb_ge (Nat.le_of_lt hc_gt_den)
      rw [absDiff_eq_sub_right hb_ge, absDiff_eq_sub_right hc_ge]
      omega


theorem rneDivBits_isTieEven {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    IsTieEven num den (rneDivBits num den) := by
  intro c hc hne hdist
  have hK63 : floorK num den ≤ 63 := (floorK_bounds hnum0 hnum hden0 hden).2.2
  have hdenpos : 0 < den := by omega
  obtain ⟨hAlo, hAhi⟩ := normNumerator_bounds hnum0 hnum hden0 hden
  obtain ⟨hRlo, hRhi, hRcase⟩ := roundSig_bounds hdenpos hAlo hAhi
  let K := floorK num den
  let A := normNumerator num den
  let q := A / den
  let r := A % den
  let R := roundSig A den
  let P := 2 ^ (K + 990)
  have hP : 0 < P := Nat.pow_pos (by decide : 0 < 2)
  have hmod : A = den * q + r := (Nat.div_add_mod A den).symm
  have hrem : r < den := Nat.mod_lt A hdenpos
  have hqlo : 2 ^ 52 ≤ q := by
    change 2 ^ 52 ≤ A / den
    rw [Nat.le_div_iff_mul_le hdenpos, Nat.mul_comm]
    exact hAlo
  have hqhi : q < 2 ^ 53 := by
    change A / den < 2 ^ 53
    rw [Nat.div_lt_iff_lt_mul hdenpos, Nat.mul_comm]
    exact hAhi
  have hqle : q ≤ 2 ^ 53 := by omega
  have hnorm : A * P = num * 2 ^ 1074 :=
    normNumerator_mul_pow (num := num) (den := den) (by omega : floorK num den ≤ 84)
  have hb_scaled : (rneDivBits num den).scaled = R * P :=
    rneDivBits_scaled hnum0 hnum hden0 hden
  have hbW : (ofSig K R).WellFormed := ofSig_wellFormed hK63 hRlo hRhi
  have hRcase' : R = q ∨ R = q + 1 := hRcase
  have hdist' : absDiff (c.scaled * den) (num * 2 ^ 1074) =
      absDiff ((rneDivBits num den).scaled * den) (num * 2 ^ 1074) := hdist
  rw [hb_scaled, ← hnorm] at hdist'
  have hRpar : R % 2 = 0 := by
    rcases Nat.lt_trichotomy c.packed (ofSig K R).packed with hlt | heq | hgt
    · have hcsc_lt : c.scaled < R * P := by
        have h1 := scaled_packed_lt hc hbW hlt
        rwa [ofSig_scaled (K := K) (R := R) hRlo hRhi] at h1
      rcases hRcase' with hRq | hRsucc
      · have hbden : R * P * den = q * den * P := by
          rw [hRq, scaled_den_rearrange q P den]
        have hb_le : R * P * den ≤ A * P := by
          rw [hbden]
          exact qdenP_le_AP A den q r P hmod
        have hc_lt : c.scaled * den < R * P * den :=
          Nat.mul_lt_mul_of_pos_right hcsc_lt hdenpos
        have hc_le : c.scaled * den ≤ A * P :=
          Nat.le_trans (Nat.le_of_lt hc_lt) hb_le
        rw [absDiff_eq_sub_left hc_le, absDiff_eq_sub_left hb_le] at hdist'
        omega
      · have hof : ofSig K R = ofSig K (q + 1) := by rw [hRsucc]
        have hsuccpack : (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 :=
          ofSig_succ_packed hK63 hqlo hqhi
        have hlt' : c.packed < (ofSig K (q + 1)).packed := by
          rw [hof] at hlt
          exact hlt
        have hcle_pack : c.packed ≤ (ofSig K q).packed := by
          rw [hsuccpack] at hlt'
          omega
        have hqW : (ofSig K q).WellFormed := ofSig_wellFormed hK63 hqlo hqle
        have hcle_scaled : c.scaled ≤ q * P := by
          have h1 := scaled_packed_le hc hqW hcle_pack
          rwa [ofSig_scaled (K := K) (R := q) hqlo hqle] at h1
        have hc_le : c.scaled * den ≤ A * P := by
          have hm := Nat.mul_le_mul_right den hcle_scaled
          rw [scaled_den_rearrange q P den] at hm
          exact Nat.le_trans hm (qdenP_le_AP A den q r P hmod)
        have hb_eqden : R * P * den = (q + 1) * den * P := by
          rw [hRsucc, scaled_den_rearrange (q + 1) P den]
        have hb_ge : A * P ≤ R * P * den := by
          rw [hb_eqden]
          exact Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)
        rw [absDiff_eq_sub_left hc_le, absDiff_eq_sub_right hb_ge] at hdist'
        have hb_sub : R * P * den - A * P = (den - r) * P := by
          rw [hb_eqden]
          exact succ_qdenP_sub_AP A den q r P hmod hrem hP
        rw [hb_sub] at hdist'
        have hcden_le_q : c.scaled * den ≤ q * den * P := by
          have hm := Nat.mul_le_mul_right den hcle_scaled
          rwa [scaled_den_rearrange q P den] at hm
        have hsub := Nat.sub_le_sub_left hcden_le_q (A * P)
        rw [AP_sub_qdenP A den q r P hmod] at hsub
        have hr_le : r * P ≤ (den - r) * P := by
          rw [← hdist']
          exact hsub
        have hrle : r ≤ den - r := Nat.le_of_mul_le_mul_right hr_le hP
        have hRsucc0 : roundSig A den = A / den + 1 := hRsucc
        have hrem_ge : den ≤ 2 * r := roundSig_eq_succ_rem_ge hRsucc0
        have htie : 2 * r = den := by omega
        rcases roundSig_tie_cases (A := A) (den := den) htie with ⟨hdiv, _⟩ | ⟨_, hsucceven⟩
        · have hRsuccq : R = q + 1 := hRsucc
          rw [show roundSig A den = R from rfl] at hdiv
          omega
        · rw [hRsucc]
          exact hsucceven
    · exfalso
      have hcb : c = ofSig K R := packed_injective hc hbW heq
      apply hne
      rw [hcb]
      rfl
    · have hcsc_gt : R * P < c.scaled := by
        have h1 := scaled_packed_lt hbW hc hgt
        rwa [ofSig_scaled (K := K) (R := R) hRlo hRhi] at h1
      rcases hRcase' with hRq | hRsucc
      · have hbden : R * P * den = q * den * P := by
          rw [hRq, scaled_den_rearrange q P den]
        have hb_le : R * P * den ≤ A * P := by
          rw [hbden]
          exact qdenP_le_AP A den q r P hmod
        have hof : ofSig K R = ofSig K q := by rw [hRq]
        have hsuccpack : (ofSig K (q + 1)).packed = (ofSig K q).packed + 1 :=
          ofSig_succ_packed hK63 hqlo hqhi
        have hgt' : (ofSig K q).packed < c.packed := by
          rw [hof] at hgt
          exact hgt
        have hp_le : (ofSig K (q + 1)).packed ≤ c.packed := by omega
        have hq1hi : q + 1 ≤ 2 ^ 53 := by omega
        have hq1W : (ofSig K (q + 1)).WellFormed :=
          ofSig_wellFormed hK63 (by omega : 2 ^ 52 ≤ q + 1) hq1hi
        have hc_ge_scaled : (q + 1) * P ≤ c.scaled := by
          have h1 := scaled_packed_le hq1W hc hp_le
          rwa [ofSig_scaled (K := K) (R := q + 1) (by omega) hq1hi] at h1
        have hc_ge : (q + 1) * den * P ≤ c.scaled * den := by
          have hm := Nat.mul_le_mul_right den hc_ge_scaled
          rwa [scaled_den_rearrange (q + 1) P den] at hm
        have hc_geN : A * P ≤ c.scaled * den :=
          Nat.le_trans (Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)) hc_ge
        rw [absDiff_eq_sub_right hc_geN, absDiff_eq_sub_left hb_le] at hdist'
        have hb_sub : A * P - R * P * den = r * P := by
          rw [hbden]
          exact AP_sub_qdenP A den q r P hmod
        rw [hb_sub] at hdist'
        have hsub : (q + 1) * den * P - A * P ≤ c.scaled * den - A * P :=
          Nat.sub_le_sub_right hc_ge (A * P)
        rw [succ_qdenP_sub_AP A den q r P hmod hrem hP] at hsub
        have hr_le : (den - r) * P ≤ r * P := by
          rw [← hdist']
          exact hsub
        have hrle : den - r ≤ r := Nat.le_of_mul_le_mul_right hr_le hP
        have hRq0 : roundSig A den = A / den := hRq
        have hrem_le : 2 * r ≤ den := roundSig_eq_div_rem_le hRq0
        have htie : 2 * r = den := by omega
        rcases roundSig_tie_cases (A := A) (den := den) htie with ⟨_, hdiveven⟩ | ⟨hsuccdiv, _⟩
        · rw [hRq]
          exact hdiveven
        · have hRsuccq : R = q := hRq
          rw [show roundSig A den = R from rfl] at hsuccdiv
          omega
      · have hb_eqden : R * P * den = (q + 1) * den * P := by
          rw [hRsucc, scaled_den_rearrange (q + 1) P den]
        have hb_ge : A * P ≤ R * P * den := by
          rw [hb_eqden]
          exact Nat.le_of_lt (AP_lt_succ_qdenP A den q r P hmod hrem hP)
        have hc_gt_den : R * P * den < c.scaled * den :=
          Nat.mul_lt_mul_of_pos_right hcsc_gt hdenpos
        have hc_ge : A * P ≤ c.scaled * den :=
          Nat.le_trans hb_ge (Nat.le_of_lt hc_gt_den)
        rw [absDiff_eq_sub_right hc_ge, absDiff_eq_sub_right hb_ge] at hdist'
        omega
  have hb_eq : rneDivBits num den = ofSig K R := rfl
  rw [hb_eq]
  exact frac_even_of_sig (K := K) (R := R) hRlo hRhi hRpar

theorem rneDivBits_isRNE {num den : Nat}
    (hnum0 : 1 ≤ num) (hnum : num ≤ 2 ^ 32 - 1)
    (hden0 : 1 ≤ den) (hden : den ≤ 2 ^ 32 - 1) :
    IsRNE num den (rneDivBits num den) :=
  ⟨rneDivBits_isNearest hnum0 hnum hden0 hden,
    rneDivBits_isTieEven hnum0 hnum hden0 hden⟩

/-- 同打包值且合法则位模式相等。 -/
theorem eq_of_packed_eq {b c : F64Bits} (hb : b.WellFormed) (hc : c.WellFormed)
    (h : b.packed = c.packed) : b = c :=
  packed_injective hb hc h

end F64Round

end Yue
