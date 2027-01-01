import Yue.Basic

set_option exponentiation.threshold 2048

/-!
非负有限 binary64 位模式的 `Rational::upper_f64` 精化模型。

本文件把非负有限 `f64` 建模为 11 位指数域 `exp` 与 52 位尾数域 `frac`
（符号位固定为 0，打包为 `packed = exp * 2^52 + frac`，对应 Rust
`f64::to_bits()` 去掉符号位后的 63 位）。`scaled` 给出该位模式所代表精确值乘以
`2^1074` 后的自然数，涵盖次正规数（`exp = 0`）与正规数（`exp >= 1`）。
有理比较 `Covers num den b` 等价于 Rust `Rational::cmp_nonneg_f64` 的交叉相乘。
`nextUp` 对应 `f64::next_up()` 在正有限数上的位模式加一。

`upperStep` 建模 `upper_f64` 的决策部分：若近似位模式已覆盖有理数则保留，
否则上移一个相邻位模式。`upperStep_minimal` 证明：只要近似值的严格前驱都不
覆盖且 `{近似值, 下一相邻值}` 中存在覆盖者，输出就是覆盖该有理数的最小
binary64 位模式。

尚未形式化的部分：硬件浮点除法 `f64::from(num) / f64::from(den)` 的
round-to-nearest-even 舍入与 `Rational::value` 的精确关系；该关系是 Rust
与 Lean 之间剩余的 trusted assumption。
-/

namespace Yue

section F64Upper

/-- binary64 非负位模式的指数域与尾数域。 -/
structure F64Bits where
  exp : Nat
  frac : Nat
deriving DecidableEq, Repr

namespace F64Bits

/-- 位模式合法：指数域不超过最大有限指数 `2046`，尾数域不超过 `2^52 - 1`。 -/
def WellFormed (b : F64Bits) : Prop :=
  b.exp ≤ 2046 ∧ b.frac ≤ 2 ^ 52 - 1

/-- 打包后的 63 位无符号整数（对应 `to_bits()` 去掉符号位）。 -/
def packed (b : F64Bits) : Nat :=
  b.exp * 2 ^ 52 + b.frac

/-- 非负有限 binary64 位模式所代表精确值的 `2^1074` 倍缩放整数。 -/
def scaled (b : F64Bits) : Nat :=
  if b.exp = 0 then b.frac
  else (b.frac + 2 ^ 52) * 2 ^ (b.exp - 1)

/-- 正有限数上的 `f64::next_up()`：尾数未满时尾数加一，否则指数加一、尾数归零。 -/
def nextUp (b : F64Bits) : F64Bits :=
  if b.frac < 2 ^ 52 - 1 then
    { exp := b.exp, frac := b.frac + 1 }
  else
    { exp := b.exp + 1, frac := 0 }

/-- 尾数未满时 `nextUp` 只把尾数加一。 -/
theorem nextUp_of_lt {b : F64Bits} (h : b.frac < 2 ^ 52 - 1) :
    b.nextUp = { exp := b.exp, frac := b.frac + 1 } := by
  unfold nextUp; simp [h]

/-- 尾数全满时 `nextUp` 进位为指数加一、尾数归零。 -/
theorem nextUp_of_ge {b : F64Bits} (h : ¬ b.frac < 2 ^ 52 - 1) :
    b.nextUp = { exp := b.exp + 1, frac := 0 } := by
  unfold nextUp; simp [h]

/-- 打包位模式在合法输入上恰好加一，对应 IEEE-754 正数相邻值的位模式递增。 -/
theorem packed_nextUp (b : F64Bits) (h : b.WellFormed) :
    (b.nextUp).packed = b.packed + 1 := by
  have hfrac : b.frac ≤ 2 ^ 52 - 1 := h.2
  by_cases hlt : b.frac < 2 ^ 52 - 1
  · rw [nextUp_of_lt hlt]
    simp [packed]
    omega
  · have heq : b.frac = 2 ^ 52 - 1 := by omega
    rw [nextUp_of_ge hlt]
    simp only [packed, heq]
    omega

/-- 合法位模式的打包值唯一确定指数域与尾数域。 -/
theorem packed_injective {a b : F64Bits} (ha : a.WellFormed) (hb : b.WellFormed)
    (h : a.packed = b.packed) : a = b := by
  unfold packed at h
  have hfa : a.frac ≤ 2 ^ 52 - 1 := ha.2
  have hfb : b.frac ≤ 2 ^ 52 - 1 := hb.2
  have hpos : 0 < 2 ^ 52 := Nat.pow_pos (by decide)
  have hdiv : a.exp = b.exp := by
    have := congrArg (fun x => x / 2 ^ 52) h
    have hfa_lt : a.frac < 2 ^ 52 := by omega
    have hfb_lt : b.frac < 2 ^ 52 := by omega
    rw [Nat.mul_comm a.exp (2 ^ 52), Nat.mul_comm b.exp (2 ^ 52)] at this
    simp [Nat.mul_add_div hpos, Nat.div_eq_of_lt hfa_lt, Nat.div_eq_of_lt hfb_lt] at this
    exact this
  have hfrac : a.frac = b.frac := by
    rw [hdiv] at h
    omega
  cases a; cases b; simp_all

/-- 零位模式（指数 0、尾数 0）代表精确零。 -/
theorem scaled_zero : (F64Bits.mk 0 0).scaled = 0 := by
  simp [scaled]

/-- 最小次正规位模式代表 `2^-1074`（缩放后为 1）。 -/
theorem scaled_smallest_subnormal : (F64Bits.mk 0 1).scaled = 1 := by
  simp [scaled]

/-- 1.0 的位模式（指数 1023、尾数 0）缩放后为 `2^1074`。 -/
theorem scaled_one : (F64Bits.mk 1023 0).scaled = 2 ^ 1074 := by
  have h : 1023 - 1 = 1022 := by decide
  simp only [scaled, h, Nat.zero_add]
  calc
    (2 ^ 52 : Nat) * 2 ^ 1022 = 2 ^ (52 + 1022) := (Nat.pow_add 2 52 1022).symm
    _ = 2 ^ 1074 := by rw [show 52 + 1022 = 1074 by decide]

/-- 0.5 的位模式（指数 1022、尾数 0）缩放后为 `2^1073`。 -/
theorem scaled_half : (F64Bits.mk 1022 0).scaled = 2 ^ 1073 := by
  have h : 1022 - 1 = 1021 := by decide
  simp only [scaled, h, Nat.zero_add]
  calc
    (2 ^ 52 : Nat) * 2 ^ 1021 = 2 ^ (52 + 1021) := (Nat.pow_add 2 52 1021).symm
    _ = 2 ^ 1073 := by rw [show 52 + 1021 = 1073 by decide]

/-- 合法输入且下一模式仍有限时，`nextUp` 仍合法。 -/
theorem nextUp_wellFormed (b : F64Bits) (hb : b.WellFormed)
    (hfin : b.nextUp.exp ≤ 2046) : b.nextUp.WellFormed := by
  have hf := hb.2
  by_cases hlt : b.frac < 2 ^ 52 - 1
  · rw [nextUp_of_lt hlt] at hfin ⊢
    change b.exp ≤ 2046 at hfin
    show b.exp ≤ 2046 ∧ b.frac + 1 ≤ 2 ^ 52 - 1
    exact ⟨hfin, by omega⟩
  · rw [nextUp_of_ge hlt] at hfin ⊢
    change b.exp + 1 ≤ 2046 at hfin
    show b.exp + 1 ≤ 2046 ∧ 0 ≤ 2 ^ 52 - 1
    exact ⟨hfin, Nat.zero_le _⟩

/-- `nextUp` 严格增大位模式所代表的缩放数值（最大有限值上移一位到指数 2047，
此时 `scaled` 仍按同一公式给出更大的扩展值）。 -/
theorem scaled_nextUp_gt (b : F64Bits) (hb : b.WellFormed) :
    b.scaled < b.nextUp.scaled := by
  have hf := hb.2
  by_cases hlt : b.frac < 2 ^ 52 - 1
  · rw [nextUp_of_lt hlt]
    by_cases hzero : b.exp = 0
    · simp [scaled, hzero]
    · simp only [scaled, hzero, ↓reduceIte]
      have hpowpos : 0 < 2 ^ (b.exp - 1) := Nat.pow_pos (by decide)
      exact Nat.mul_lt_mul_of_pos_right (by omega) hpowpos
  · have heq : b.frac = 2 ^ 52 - 1 := by omega
    rw [nextUp_of_ge hlt]
    by_cases hzero : b.exp = 0
    · have hpos : 0 < 2 ^ 52 := Nat.pow_pos (by decide)
      simp [scaled, hzero, heq]
    · have hne : b.exp + 1 ≠ 0 := by omega
      simp only [scaled, hzero, hne, ↓reduceIte, Nat.zero_add]
      have hexp : 1 ≤ b.exp := Nat.one_le_iff_ne_zero.mpr hzero
      have hpow : 2 ^ (b.exp + 1 - 1) = 2 * 2 ^ (b.exp - 1) := by
        have : b.exp + 1 - 1 = (b.exp - 1) + 1 := by omega
        rw [this, Nat.pow_succ]
        omega
      have hpos : 0 < 2 ^ (b.exp - 1) := Nat.pow_pos (by decide)
      have hinside : b.frac + 2 ^ 52 < 2 ^ 52 * 2 := by omega
      have hmul := Nat.mul_lt_mul_of_pos_right hinside hpos
      rw [hpow]
      have hright : (2 ^ 52 * 2) * 2 ^ (b.exp - 1) =
          2 ^ 52 * (2 * 2 ^ (b.exp - 1)) := by
        rw [Nat.mul_assoc]
      rw [hright] at hmul
      exact hmul

/-- 有理界 `num/den` 被位模式 `b` 覆盖：`num/den ≤ value(b)`（交叉相乘）。 -/
def Covers (num den : Nat) (b : F64Bits) : Prop :=
  num * 2 ^ 1074 ≤ b.scaled * den

/-- 覆盖关系对被比较的位模式数值单调：若 `b` 已覆盖且 `scaled b ≤ scaled c`，则 `c` 也覆盖。 -/
theorem covers_mono_scaled {num den : Nat} {b c : F64Bits}
    (hcov : b.Covers num den) (hle : b.scaled ≤ c.scaled) :
    c.Covers num den := by
  unfold Covers at hcov ⊢
  exact Nat.le_trans hcov (Nat.mul_le_mul_right den hle)

/-- `upper_f64` 的决策模型：近似位模式覆盖有理界则保留，否则上移一个相邻值。 -/
def upperStep (num den : Nat) (guess : F64Bits) : F64Bits :=
  if num * 2 ^ 1074 ≤ guess.scaled * den then guess else guess.nextUp

/-- 若近似值已覆盖，`upperStep` 原样返回。 -/
theorem upperStep_eq_self {num den : Nat} {guess : F64Bits}
    (hcov : guess.Covers num den) : upperStep num den guess = guess := by
  unfold upperStep
  unfold Covers at hcov
  exact ite_eq_left hcov

/-- `0.5` 的 binary64 位模式精确覆盖有理数 `1/2`。 -/
theorem covers_half_bits : (F64Bits.mk 1022 0).Covers 1 2 := by
  unfold Covers
  rw [scaled_half]
  have h2 : 2 ^ 1073 * 2 = 2 ^ 1074 := by
    rw [← Nat.pow_succ 2 1073]
  rw [h2]
  simp

/-- 对精确可表示的 `1/2`，`upperStep` 保持其位模式不变。 -/
theorem upperStep_half_exact :
    upperStep 1 2 (F64Bits.mk 1022 0) = F64Bits.mk 1022 0 :=
  upperStep_eq_self covers_half_bits

/-- 若近似值未覆盖，`upperStep` 上移一个相邻位模式。 -/
theorem upperStep_eq_next {num den : Nat} {guess : F64Bits}
    (hfail : ¬ guess.Covers num den) : upperStep num den guess = guess.nextUp := by
  unfold upperStep
  unfold Covers at hfail
  exact ite_eq_right hfail

/-- 输出只可能等于近似值或其后继。 -/
theorem upperStep_cases (num den : Nat) (guess : F64Bits) :
    upperStep num den guess = guess ∨ upperStep num den guess = guess.nextUp := by
  unfold upperStep
  split
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- 输出位模式的打包整数最多增加一。 -/
theorem upperStep_packed_le (num den : Nat) (guess : F64Bits) (h : guess.WellFormed) :
    (upperStep num den guess).packed ≤ guess.packed + 1 := by
  unfold upperStep
  split
  · exact Nat.le_succ _
  · simp [guess.packed_nextUp h]

/-- 输出覆盖输入有理界的充分条件：近似值或其后继至少有一个覆盖。 -/
theorem upperStep_covers {num den : Nat} {guess : F64Bits}
    (h : guess.Covers num den ∨ guess.nextUp.Covers num den) :
    (upperStep num den guess).Covers num den := by
  unfold upperStep
  unfold Covers at h ⊢
  split
  · assumption
  · rename_i hnot
    rcases h with hcov | hnext
    · exact absurd hcov hnot
    · exact hnext

/-- 若近似值未覆盖但后继覆盖，则输出后继并覆盖。 -/
theorem upperStep_of_fail_covers {num den : Nat} {guess : F64Bits}
    (hfail : ¬ guess.Covers num den) (hnext : guess.nextUp.Covers num den) :
    upperStep num den guess = guess.nextUp ∧
      (upperStep num den guess).Covers num den := by
  rw [upperStep_eq_next hfail]
  exact ⟨rfl, hnext⟩

/-- 近似值已覆盖且所有严格更小的合法位模式都不覆盖时，近似值就是最小覆盖者。 -/
theorem upperStep_self_minimal {num den : Nat} {guess : F64Bits}
    (hcov : guess.Covers num den)
    (hprev : ∀ b : F64Bits, b.WellFormed → b.packed < guess.packed → ¬ b.Covers num den) :
    (upperStep num den guess).Covers num den ∧
      ∀ b : F64Bits, b.WellFormed → b.packed < (upperStep num den guess).packed →
        ¬ b.Covers num den := by
  rw [upperStep_eq_self hcov]
  exact ⟨hcov, hprev⟩

/-- 近似值未覆盖、后继覆盖、且近似值之前所有合法位模式都不覆盖时，
后继是最小覆盖位模式。这是 `upper_f64` 单步进位分支的核心正确性定理。 -/
theorem upperStep_next_minimal {num den : Nat} {guess : F64Bits}
    (hguess : guess.WellFormed)
    (hfail : ¬ guess.Covers num den)
    (hnext : guess.nextUp.Covers num den)
    (hprev : ∀ b : F64Bits, b.WellFormed → b.packed < guess.packed → ¬ b.Covers num den) :
    (upperStep num den guess).Covers num den ∧
      ∀ b : F64Bits, b.WellFormed → b.packed < (upperStep num den guess).packed →
        ¬ b.Covers num den := by
  rw [upperStep_eq_next hfail]
  refine ⟨hnext, ?_⟩
  intro b hb hlt
  have hpacked := guess.packed_nextUp hguess
  rw [hpacked] at hlt
  have hle : b.packed ≤ guess.packed := by omega
  by_cases hstrict : b.packed < guess.packed
  · exact hprev b hb hstrict
  · have heq : b.packed = guess.packed := by omega
    have hbeq : b = guess := packed_injective hb hguess heq
    subst hbeq
    exact hfail

/-- 合并两种分支：近似值已覆盖或后继覆盖时，只要严格前驱全部不覆盖，
`upperStep` 的输出必覆盖且是所有合法 binary64 位模式中的最小覆盖者。 -/
theorem upperStep_minimal {num den : Nat} {guess : F64Bits}
    (hguess : guess.WellFormed)
    (hcover : guess.Covers num den ∨ guess.nextUp.Covers num den)
    (hprev : ∀ b : F64Bits, b.WellFormed → b.packed < guess.packed → ¬ b.Covers num den) :
    (upperStep num den guess).Covers num den ∧
      ∀ b : F64Bits, b.WellFormed →
        b.packed < (upperStep num den guess).packed → ¬ b.Covers num den := by
  by_cases hcov : guess.Covers num den
  · exact upperStep_self_minimal hcov hprev
  · have hnext : guess.nextUp.Covers num den := hcover.resolve_left hcov
    exact upperStep_next_minimal hguess hcov hnext hprev

/-- 合法输入且近似值未覆盖时，输出打包位模式恰增加一。 -/
theorem upperStep_advances_on_fail {num den : Nat} {guess : F64Bits}
    (hwell : guess.WellFormed)
    (hfail : ¬ guess.Covers num den) :
    (upperStep num den guess).packed = guess.packed + 1 := by
  rw [upperStep_eq_next hfail]
  exact guess.packed_nextUp hwell

/-- 已覆盖时输出与近似值相同；若该近似值严格前驱都不覆盖，则它恰是最小覆盖者。 -/
theorem upperStep_result_packed_bounds {num den : Nat} {guess : F64Bits}
    (hwell : guess.WellFormed) :
    (upperStep num den guess).packed = guess.packed ∨
      (upperStep num den guess).packed = guess.packed + 1 := by
  rcases upperStep_cases num den guess with h | h
  · rw [h]; exact Or.inl rfl
  · rw [h]; exact Or.inr (guess.packed_nextUp hwell)

/-- 近似值已覆盖时，输出必然是覆盖者（用于已收敛分支）。 -/
theorem upperStep_preserves_cover {num den : Nat} {guess : F64Bits}
    (hcov : guess.Covers num den) : (upperStep num den guess).Covers num den := by
  rw [upperStep_eq_self hcov]
  exact hcov

/-- 位模式模型与 `Rational::upper_f64` 的对应说明：
Rust 实现先取近似 `f64`，再经 `le_f64` 精确检查并在必要时 `next_up()`；
本模块的 `upperStep` 是这一决策的 Lean 模型，`upperStep_minimal` 给出其
最小覆盖正确性。硬件浮点除法舍入是尚未证明的接口前提。 -/
theorem upperStep_is_least_cover {num den : Nat} {guess : F64Bits}
    (hguess : guess.WellFormed)
    (hcover : guess.Covers num den ∨ guess.nextUp.Covers num den)
    (hprev : ∀ b : F64Bits, b.WellFormed → b.packed < guess.packed → ¬ b.Covers num den) :
    (upperStep num den guess).Covers num den ∧
      (∀ b : F64Bits, b.WellFormed →
        b.packed < (upperStep num den guess).packed → ¬ b.Covers num den) ∧
      (upperStep num den guess).packed ≤ guess.packed + 1 := by
  have hmin := upperStep_minimal hguess hcover hprev
  exact ⟨hmin.1, hmin.2, upperStep_packed_le num den guess hguess⟩

end F64Bits

end F64Upper

end Yue
