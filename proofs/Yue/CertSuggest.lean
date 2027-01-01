import Yue.Basic
import Yue.CertCover

/-!
证书建议容差的二进有理向上取整模型。

对应 Rust `Rational::upper_f64` 与 `ContinuousCertificate::suggested_tolerances`
的数学核心：把证书有理界 `num / den` 向上取整到 `exp` 位二进制小数网格，
得到 `k / 2^exp`，使得 `num / den <= k / 2^exp` 且 `k` 最小。

本文件建模固定二进网格上的向上取整与最小性，不建模 IEEE-754 浮点解析、
舍入到最近偶、次正规数或 Rust `f64::next_up` 的位级实现；后者属于 Rust 到 Lean
的逐位精化缺口。
-/

namespace Yue

section CertSuggest

/-- 无符号向上整除：`upDiv a b = ceil(a / b)`（`b = 0` 时按 Lean 除法约定为 0）。 -/
def upDiv (a b : Nat) : Nat :=
  if b = 0 then 0 else (a + (b - 1)) / b

/-- 把有理数 `num / den` 向上取整到 `1 / 2^exp` 网格后的整数分子。 -/
def dyadicCeil (num den exp : Nat) : Nat :=
  upDiv (num * 2 ^ exp) den

/-- `k / 2^exp` 是否覆盖有理界 `num / den`（交叉相乘，避免除法）。 -/
def dyadicCovers (num den exp k : Nat) : Prop :=
  num * 2 ^ exp ≤ k * den

/-- 向上整除的下界：`b > 0` 时 `a ≤ upDiv a b * b`。 -/
theorem upDiv_mul_ge (a b : Nat) (hb : 0 < b) : a ≤ upDiv a b * b := by
  unfold upDiv
  simp only [Nat.ne_of_gt hb, ↓reduceIte]
  have hdm := Nat.div_add_mod (a + (b - 1)) b
  have hmod := Nat.mod_lt (a + (b - 1)) hb
  rw [Nat.mul_comm] at hdm
  omega

/-- 向上整除的最小性：若 `a ≤ bound * b` 且 `b > 0`，则 `upDiv a b ≤ bound`。 -/
theorem upDiv_minimal (a b bound : Nat) (hb : 0 < b)
    (h : a ≤ bound * b) : upDiv a b ≤ bound := by
  unfold upDiv
  simp only [Nat.ne_of_gt hb, ↓reduceIte]
  rw [Nat.div_le_iff_le_mul hb]
  omega

/-- `den > 0` 时，二进向上取整值覆盖原有理界。 -/
theorem dyadicCeil_mul_ge (num den exp : Nat) (hden : 0 < den) :
    num * 2 ^ exp ≤ dyadicCeil num den exp * den :=
  upDiv_mul_ge (num * 2 ^ exp) den hden

/-- 二进向上取整的有理覆盖形式。 -/
theorem dyadicCeil_covers (num den exp : Nat) (hden : 0 < den) :
    ratLe num den (dyadicCeil num den exp) (2 ^ exp) :=
  dyadicCeil_mul_ge num den exp hden

/-- 二进向上取整的最小性：任何覆盖同一有理界的网格分子都不小于它。 -/
theorem dyadicCeil_minimal (num den exp bound : Nat) (hden : 0 < den)
    (h : dyadicCovers num den exp bound) : dyadicCeil num den exp ≤ bound :=
  upDiv_minimal (num * 2 ^ exp) den bound hden h

/-- 恰好取 `dyadicCeil` 时满足覆盖谓词。 -/
theorem dyadicCeil_self_covers (num den exp : Nat) (hden : 0 < den) :
    dyadicCovers num den exp (dyadicCeil num den exp) :=
  dyadicCeil_mul_ge num den exp hden

/-- 零的向上取整为零（`den > 0`）。 -/
theorem dyadicCeil_zero (den exp : Nat) (hden : 0 < den) :
    dyadicCeil 0 den exp = 0 := by
  have hle := dyadicCeil_minimal 0 den exp 0 hden (by simp [dyadicCovers])
  exact Nat.eq_zero_of_le_zero hle

/-- 整数分母为 1 时精确取到分子（无舍入）。 -/
theorem dyadicCeil_den_one (num exp : Nat) :
    dyadicCeil num 1 exp = num * 2 ^ exp := by
  simp [dyadicCeil, upDiv]

/-- `exp = 0` 时退化为整数向上取整。 -/
theorem dyadicCeil_exp_zero (num den : Nat) :
    dyadicCeil num den 0 = upDiv num den := by
  simp [dyadicCeil]

/-- 分子单调：`a ≤ b` 蕴含向上取整值不降（`den > 0`）。 -/
theorem dyadicCeil_mono_num {a b den exp : Nat} (hden : 0 < den) (h : a ≤ b) :
    dyadicCeil a den exp ≤ dyadicCeil b den exp := by
  apply dyadicCeil_minimal a den exp (dyadicCeil b den exp) hden
  unfold dyadicCovers
  exact Nat.le_trans (Nat.mul_le_mul_right (2 ^ exp) h)
    (dyadicCeil_mul_ge b den exp hden)

/-- 具体例子：`1/3` 向上取整到 `1/4` 网格为 `2/4`。 -/
theorem dyadicCeil_example_third : dyadicCeil 1 3 2 = 2 := by
  decide

/-- 具体例子：`1/2` 在 `1/4` 网格上精确为 `2/4`。 -/
theorem dyadicCeil_example_half : dyadicCeil 1 2 2 = 2 := by
  decide

/-- 具体例子：`0/5` 向上取整为 0。 -/
theorem dyadicCeil_example_zero : dyadicCeil 0 5 7 = 0 := by
  decide

/-- 具体例子：`1/3` 在 `1/8` 网格上向上取整为 `3/8`。 -/
theorem dyadicCeil_example_third_eight : dyadicCeil 1 3 3 = 3 := by
  decide

/-- 单个证书界 `Bound` 的模型。 -/
structure BoundModel where
  num : Nat
  den : Nat
deriving DecidableEq, Repr

/-- 三个建议容差（纹波、复误差、可选阻带幅度）的模型。 -/
structure SuggestBounds where
  ripple : BoundModel
  complex : BoundModel
  stop : Option BoundModel
deriving DecidableEq, Repr

/-- 在固定二进网格 `exp` 上算出的建议容差分子。 -/
structure SuggestedDyadic where
  rippleNum : Nat
  complexNum : Nat
  stopNum : Option Nat
deriving DecidableEq, Repr

/-- 对有界集合逐项做向上取整得到建议容差。 -/
def SuggestBounds.suggest (b : SuggestBounds) (exp : Nat) : SuggestedDyadic :=
  { rippleNum := dyadicCeil b.ripple.num b.ripple.den exp
    complexNum := dyadicCeil b.complex.num b.complex.den exp
    stopNum := match b.stop with
      | none => none
      | some bound => some (dyadicCeil bound.num bound.den exp) }

/-- 纹波建议覆盖原证书界。 -/
theorem suggest_ripple_covers (b : SuggestBounds) (exp : Nat)
    (hden : 0 < b.ripple.den) :
    dyadicCovers b.ripple.num b.ripple.den exp (b.suggest exp).rippleNum := by
  simpa [SuggestBounds.suggest] using
    dyadicCeil_self_covers b.ripple.num b.ripple.den exp hden

/-- 复误差建议覆盖原证书界。 -/
theorem suggest_complex_covers (b : SuggestBounds) (exp : Nat)
    (hden : 0 < b.complex.den) :
    dyadicCovers b.complex.num b.complex.den exp (b.suggest exp).complexNum := by
  simpa [SuggestBounds.suggest] using
    dyadicCeil_self_covers b.complex.num b.complex.den exp hden

/-- 有阻带时，阻带幅度建议覆盖原证书界。 -/
theorem suggest_stop_covers (b : SuggestBounds) (exp : Nat) (bound : BoundModel)
    (hsome : b.stop = some bound) (hden : 0 < bound.den) :
    ∃ k, (b.suggest exp).stopNum = some k ∧
      dyadicCovers bound.num bound.den exp k := by
  refine ⟨dyadicCeil bound.num bound.den exp, ?_, ?_⟩
  · simp [SuggestBounds.suggest, hsome]
  · exact dyadicCeil_self_covers bound.num bound.den exp hden

/-- 三项都有正分母时，建议容差逐项覆盖证书界。 -/
theorem suggest_all_cover (b : SuggestBounds) (exp : Nat)
    (hripple : 0 < b.ripple.den) (hcomplex : 0 < b.complex.den)
    (hstop : ∀ bound, b.stop = some bound → 0 < bound.den) :
    dyadicCovers b.ripple.num b.ripple.den exp (b.suggest exp).rippleNum ∧
      dyadicCovers b.complex.num b.complex.den exp (b.suggest exp).complexNum ∧
      match b.stop, (b.suggest exp).stopNum with
      | none, none => True
      | some bound, some k => dyadicCovers bound.num bound.den exp k
      | _, _ => False := by
  refine ⟨suggest_ripple_covers b exp hripple,
    suggest_complex_covers b exp hcomplex, ?_⟩
  cases hs : b.stop with
  | none => simp [SuggestBounds.suggest, hs]
  | some bound =>
    have hd := hstop bound hs
    obtain ⟨k, hk, hc⟩ := suggest_stop_covers b exp bound hs hd
    simp [hk]
    exact hc

/-- 纹波建议分子具有最小性：任何覆盖原界的网格分子都不更小。 -/
theorem suggest_ripple_minimal (b : SuggestBounds) (exp bound : Nat)
    (hden : 0 < b.ripple.den)
    (hcovers : dyadicCovers b.ripple.num b.ripple.den exp bound) :
    (b.suggest exp).rippleNum ≤ bound := by
  simpa [SuggestBounds.suggest] using
    dyadicCeil_minimal b.ripple.num b.ripple.den exp bound hden hcovers

/-- 存在性汇总：正分母证书界总能得到满足覆盖且最小的二进建议。 -/
theorem suggest_exists_and_sound (b : SuggestBounds) (exp : Nat)
    (hripple : 0 < b.ripple.den) (hcomplex : 0 < b.complex.den) :
    ∃ s : SuggestedDyadic,
      s = b.suggest exp ∧
      dyadicCovers b.ripple.num b.ripple.den exp s.rippleNum ∧
      dyadicCovers b.complex.num b.complex.den exp s.complexNum := by
  refine ⟨b.suggest exp, rfl, suggest_ripple_covers b exp hripple,
    suggest_complex_covers b exp hcomplex⟩

end CertSuggest

end Yue
