import Yue.CertSearch

/-!
# 斜率误差界分子与 `minimum_slope` 下界的整数模型

本模块建模 `crates/yue-resample/src/cert.rs` 中与斜率有关的三个函数：

* `error_bound_num(pass_n, slope)`：把 `(2π f / slope)` 向上取整到
  `1e-9` 网格，`err = ceil((710 · pass_n · 1e9) / (113 · 4096 · slope))`，
  `0 < err < 1e9` 时返回 `some err`，否则返回 `None`；
* `minimum_slope(pass_n)`：由误差界上界分支 `fromErr` 与 `2π f < slope`
  分支 `fromPi` 取最大值，得到 Rust 搜索的起始下界；
* `required_slope(pass_n, limit)`：在 `[minimum_slope, MAX_GAIN_DEN]`
  上二分搜索满足 `err / 1e9 ≤ limit` 的最小 `slope`。

与 `Yue.CertSearch` 一样，这里只建模**精确整数运算链**：`Rational` 比较被抽象为
交叉相乘 `RatioLe`，`f64` 容差到精确有理数的转换不在模型内。所有算术都在
`Nat` 中进行，因此显式忽略了 Rust `u64`/`u128` 的溢出边界；`pass_n = 0` 的
退化情形也不在 `required_slope` 的定理范围内（实际调用前 `quantize_pass_ceil`
保证 `pass_n > 0`）。
-/

namespace Yue

namespace CertSlope

open CertPrune CertSearch

/-- Rust `cert.rs` 中的 `2π` 有理上界分子。 -/
def TWO_PI_NUM : Nat := 710

/-- Rust `cert.rs` 中的 `2π` 有理上界分母。 -/
def TWO_PI_DEN : Nat := 113

/-- 频带量化刻度。 -/
def BAND_SCALE : Nat := 4096

/-- 误差界量化刻度。 -/
def ERROR_SCALE : Nat := 1_000_000_000

/-- Rust `MAX_GAIN_DEN`。 -/
def MAX_GAIN_DEN : Nat := 1_000_000_000

/-- 自然数向上取整除法 `ceil(a / b)`。仅在 `0 < b` 时使用。 -/
def ceilDiv (a b : Nat) : Nat := (a + b - 1) / b

/-- 向上取整除法的基本刻画：`ceil(a/b) ≤ c ↔ a ≤ c·b`（`b > 0`）。 -/
theorem ceilDiv_le_iff {a b c : Nat} (hb : 0 < b) :
    ceilDiv a b ≤ c ↔ a ≤ c * b := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul hb]
  omega

/-- 被除数与除数都为正时，向上取整结果为正。 -/
theorem ceilDiv_pos {a b : Nat} (ha : 0 < a) (hb : 0 < b) :
    0 < ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hb

/-- 向上取整对分母反单调：分母越大结果越小。 -/
theorem ceilDiv_mono_den {a b1 b2 : Nat} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : b1 ≤ b2) : ceilDiv a b2 ≤ ceilDiv a b1 := by
  have h1 : a ≤ ceilDiv a b1 * b1 := (ceilDiv_le_iff hb1).mp (Nat.le_refl _)
  have h2 : ceilDiv a b1 * b1 ≤ ceilDiv a b1 * b2 :=
    Nat.mul_le_mul_left (ceilDiv a b1) h
  exact (ceilDiv_le_iff hb2).mpr (Nat.le_trans h1 h2)

/-- 向上取整对分子单调：分子越大结果越大。 -/
theorem ceilDiv_mono_num {a1 a2 b : Nat} (hb : 0 < b) (h : a1 ≤ a2) :
    ceilDiv a1 b ≤ ceilDiv a2 b := by
  unfold ceilDiv
  exact Nat.div_le_div_right (by omega)

/-- `error_bound_num(pass_n, slope)` 的整数模型。 -/
def errorBoundNum (passN slope : Nat) : Option Nat :=
  if slope = 0 then none
  else
    let a := TWO_PI_NUM * passN * ERROR_SCALE
    let b := TWO_PI_DEN * BAND_SCALE * slope
    let err := ceilDiv a b
    if err = 0 ∨ ERROR_SCALE ≤ err then none else some err

/-- `minimum_slope` 的误差界分支 `from_err`。 -/
def fromErrNum (passN : Nat) : Nat :=
  ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
    (TWO_PI_DEN * BAND_SCALE * (ERROR_SCALE - 1))

/-- `minimum_slope` 的 `2π f < slope` 分支 `from_pi`。 -/
def fromPiNum (passN : Nat) : Nat :=
  (TWO_PI_NUM * passN) / (TWO_PI_DEN * BAND_SCALE) + 1

/-- `minimum_slope` 的整数模型：取 `from_err`、`from_pi` 与 `1` 的最大值。 -/
def minimumSlope (passN : Nat) : Nat :=
  Nat.max (Nat.max (fromErrNum passN) (fromPiNum passN)) 1

/-- 斜率阈值对应的误差界请求：存在 `errorBoundNum` 返回值 `e` 且 `e/1e9 ≤ Ln/Ld`。 -/
def SlopeOK (passN Ln Ld slope : Nat) : Prop :=
  ∃ e, errorBoundNum passN slope = some e ∧ RatioLe e ERROR_SCALE Ln Ld

/-- `required_slope` 闭包中 `ok(slope)` 的布尔模型。 -/
def slopeOKB (passN Ln Ld slope : Nat) : Bool :=
  match errorBoundNum passN slope with
  | none => false
  | some e => decide (e * Ld ≤ Ln * ERROR_SCALE)

theorem slopeOKB_eq_true {passN Ln Ld slope : Nat} :
    slopeOKB passN Ln Ld slope = true ↔ SlopeOK passN Ln Ld slope := by
  unfold slopeOKB SlopeOK
  cases h : errorBoundNum passN slope with
  | none =>
      simp
  | some e =>
      simp only [decide_eq_true_eq, RatioLe]
      constructor
      · intro he
        exact ⟨e, rfl, he⟩
      · intro hle
        obtain ⟨e', he', hratio⟩ := hle
        injection he' with heq
        subst heq
        exact hratio

/-- 给定正 `slope` 与返回值时，`errorBoundNum` 的精确刻画。 -/
theorem errorBoundNum_eq_some_iff {passN slope e : Nat} (hs : 0 < slope) :
    errorBoundNum passN slope = some e ↔
      e = ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
            (TWO_PI_DEN * BAND_SCALE * slope) ∧
      0 < e ∧ e < ERROR_SCALE := by
  unfold errorBoundNum
  have hsne : slope ≠ 0 := by omega
  simp only [hsne, ↓reduceIte]
  by_cases hbad : ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
      (TWO_PI_DEN * BAND_SCALE * slope) = 0 ∨
      ERROR_SCALE ≤ ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
        (TWO_PI_DEN * BAND_SCALE * slope)
  · simp only [hbad, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    cases hbad with
    | inl h0 => omega
    | inr hle => omega
  · have hgood : 0 < ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
        (TWO_PI_DEN * BAND_SCALE * slope) ∧
        ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
          (TWO_PI_DEN * BAND_SCALE * slope) < ERROR_SCALE := by
      constructor <;> omega
    simp only [hbad, ↓reduceIte]
    constructor
    · intro heq
      injection heq with he
      subst he
      exact ⟨rfl, hgood⟩
    · intro h
      rw [h.1]

/-- 正 `pass_n` 下，`error_bound_num` 返回 `some` 当且仅当 `slope ≥ from_err`。 -/
theorem errorBoundNum_some_iff_fromErr_le {passN slope : Nat} (hn : 0 < passN) :
    (∃ e, errorBoundNum passN slope = some e) ↔ fromErrNum passN ≤ slope := by
  by_cases hs : slope = 0
  · subst hs
    simp only [errorBoundNum, ite_true]
    constructor
    · intro h
      obtain ⟨e, he⟩ := h
      contradiction
    · intro h
      have hpos : 0 < fromErrNum passN := by
        unfold fromErrNum ceilDiv
        apply Nat.div_pos
        · unfold TWO_PI_NUM ERROR_SCALE
          omega
        · unfold TWO_PI_DEN BAND_SCALE ERROR_SCALE
          omega
      omega
  · have hspos : 0 < slope := by omega
    have hnum : 0 < TWO_PI_NUM * passN * ERROR_SCALE := by
      unfold TWO_PI_NUM ERROR_SCALE
      omega
    have hden : 0 < TWO_PI_DEN * BAND_SCALE * slope := by
      unfold TWO_PI_DEN BAND_SCALE
      omega
    have hden2 : 0 < TWO_PI_DEN * BAND_SCALE * (ERROR_SCALE - 1) := by
      unfold TWO_PI_DEN BAND_SCALE ERROR_SCALE
      omega
    have herrpos : 0 < ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
        (TWO_PI_DEN * BAND_SCALE * slope) := ceilDiv_pos hnum hden
    constructor
    · intro h
      obtain ⟨e, he⟩ := h
      have heq := (errorBoundNum_eq_some_iff hspos).mp he
      have hle : ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
          (TWO_PI_DEN * BAND_SCALE * slope) ≤ ERROR_SCALE - 1 := by
        have hlt := heq.2.2
        have hval := heq.1
        rw [← hval]
        unfold ERROR_SCALE at hlt ⊢
        omega
      have hbound : TWO_PI_NUM * passN * ERROR_SCALE ≤
          (ERROR_SCALE - 1) * (TWO_PI_DEN * BAND_SCALE * slope) :=
        (ceilDiv_le_iff hden).mp hle
      unfold fromErrNum
      rw [ceilDiv_le_iff hden2]
      calc
        TWO_PI_NUM * passN * ERROR_SCALE
            ≤ (ERROR_SCALE - 1) * (TWO_PI_DEN * BAND_SCALE * slope) := hbound
        _ = slope * (TWO_PI_DEN * BAND_SCALE * (ERROR_SCALE - 1)) := by
          ac_rfl
    · intro hF
      have hle : ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
          (TWO_PI_DEN * BAND_SCALE * slope) ≤ ERROR_SCALE - 1 := by
        unfold fromErrNum at hF
        rw [ceilDiv_le_iff hden2] at hF
        rw [ceilDiv_le_iff hden]
        calc
          TWO_PI_NUM * passN * ERROR_SCALE
              ≤ slope * (TWO_PI_DEN * BAND_SCALE * (ERROR_SCALE - 1)) := hF
          _ = (ERROR_SCALE - 1) * (TWO_PI_DEN * BAND_SCALE * slope) := by
            ac_rfl
      have hlt : ceilDiv (TWO_PI_NUM * passN * ERROR_SCALE)
          (TWO_PI_DEN * BAND_SCALE * slope) < ERROR_SCALE := by
        unfold ERROR_SCALE at hle ⊢
        omega
      refine ⟨_, (errorBoundNum_eq_some_iff hspos).mpr ⟨rfl, herrpos, hlt⟩⟩

/-- `from_pi` 的整数刻画：`slope ≥ from_pi` 当且仅当 `710·n < (113·4096)·slope`。 -/
theorem fromPiNum_le_iff {passN slope : Nat} :
    fromPiNum passN ≤ slope ↔ TWO_PI_NUM * passN < (TWO_PI_DEN * BAND_SCALE) * slope := by
  have hC : 0 < TWO_PI_DEN * BAND_SCALE := by
    unfold TWO_PI_DEN BAND_SCALE
    omega
  unfold fromPiNum
  constructor
  · intro h
    have hlt : (TWO_PI_NUM * passN) / (TWO_PI_DEN * BAND_SCALE) < slope := by omega
    have h' : TWO_PI_NUM * passN < slope * (TWO_PI_DEN * BAND_SCALE) :=
      (Nat.div_lt_iff_lt_mul hC).mp hlt
    rw [Nat.mul_comm slope (TWO_PI_DEN * BAND_SCALE)] at h'
    exact h'
  · intro h
    have h' : TWO_PI_NUM * passN < slope * (TWO_PI_DEN * BAND_SCALE) := by
      rw [Nat.mul_comm slope (TWO_PI_DEN * BAND_SCALE)]
      exact h
    have hlt : (TWO_PI_NUM * passN) / (TWO_PI_DEN * BAND_SCALE) < slope :=
      (Nat.div_lt_iff_lt_mul hC).mpr h'
    omega

/-- 正 `pass_n` 时 `from_err` 覆盖 `from_pi`：`from_pi ≤ from_err`。 -/
theorem fromPiNum_le_fromErrNum {passN : Nat} (hn : 0 < passN) :
    fromPiNum passN ≤ fromErrNum passN := by
  unfold fromPiNum fromErrNum
  let q := TWO_PI_NUM * passN
  let C := TWO_PI_DEN * BAND_SCALE
  let S := ERROR_SCALE
  change q / C + 1 ≤ ceilDiv (q * S) (C * (S - 1))
  have hCpos : 0 < C := by
    dsimp only [C]
    unfold TWO_PI_DEN BAND_SCALE
    omega
  have hSpos : 0 < S := by
    dsimp only [S]
    unfold ERROR_SCALE
    omega
  have hS1 : 0 < S - 1 := by
    dsimp only [S]
    unfold ERROR_SCALE
    omega
  have hden : 0 < C * (S - 1) := Nat.mul_pos hCpos hS1
  have hqpos : 0 < q := by
    dsimp only [q]
    unfold TWO_PI_NUM
    omega
  by_cases h : q / C + 1 ≤ ceilDiv (q * S) (C * (S - 1))
  · exact h
  · exfalso
    have hle : ceilDiv (q * S) (C * (S - 1)) ≤ q / C := by omega
    have hle' : q * S ≤ (q / C) * (C * (S - 1)) :=
      (ceilDiv_le_iff hden).mp hle
    have hdiv : q / C * C ≤ q := Nat.div_mul_le_self q C
    have hmul : (q / C) * (C * (S - 1)) = (q / C * C) * (S - 1) := by
      ac_rfl
    have h1 : (q / C) * (C * (S - 1)) ≤ q * (S - 1) := by
      rw [hmul]
      exact Nat.mul_le_mul_right (S - 1) hdiv
    have h2 : q * (S - 1) < q * S := by
      have hSlt : S - 1 < S := by
        dsimp only [S]
        unfold ERROR_SCALE
        omega
      exact Nat.mul_lt_mul_of_pos_left hSlt hqpos
    omega

/-- 正 `pass_n` 时 `minimum_slope` 化简为 `from_err`。 -/
theorem minimumSlope_eq_fromErrNum {passN : Nat} (hn : 0 < passN) :
    minimumSlope passN = fromErrNum passN := by
  unfold minimumSlope
  have hpi := fromPiNum_le_fromErrNum hn
  have herr : 1 ≤ fromErrNum passN := by
    unfold fromErrNum
    have h := ceilDiv_pos (a := TWO_PI_NUM * passN * ERROR_SCALE)
      (b := TWO_PI_DEN * BAND_SCALE * (ERROR_SCALE - 1))
      (by unfold TWO_PI_NUM ERROR_SCALE; omega)
      (by unfold TWO_PI_DEN BAND_SCALE ERROR_SCALE; omega)
    omega
  have hmax1 : Nat.max (fromErrNum passN) (fromPiNum passN) = fromErrNum passN :=
    Nat.max_eq_left hpi
  rw [hmax1]
  exact Nat.max_eq_left herr

/-- 正 `pass_n` 时 `slope ≥ minimum_slope` 恰好等价于 `errorBoundNum` 有返回值。 -/
theorem errorBoundNum_some_iff_minimumSlope_le {passN slope : Nat} (hn : 0 < passN) :
    (∃ e, errorBoundNum passN slope = some e) ↔ minimumSlope passN ≤ slope := by
  rw [minimumSlope_eq_fromErrNum hn]
  exact errorBoundNum_some_iff_fromErr_le hn

/-- 误差界分子随 `slope` 增大不增：两者都有返回值时后者不大于前者。 -/
theorem errorBoundNum_antitone {passN s1 s2 e1 e2 : Nat} (hs : s1 ≤ s2)
    (h1 : errorBoundNum passN s1 = some e1)
    (h2 : errorBoundNum passN s2 = some e2) : e2 ≤ e1 := by
  have hs1 : 0 < s1 := by
    by_cases hzero : s1 = 0
    · subst hzero
      simp [errorBoundNum] at h1
    · omega
  have hs2 : 0 < s2 := by omega
  have he1 := (errorBoundNum_eq_some_iff hs1).mp h1
  have he2 := (errorBoundNum_eq_some_iff hs2).mp h2
  rw [he1.1, he2.1]
  apply ceilDiv_mono_den
  · unfold TWO_PI_DEN BAND_SCALE
    omega
  · unfold TWO_PI_DEN BAND_SCALE
    omega
  · unfold TWO_PI_DEN BAND_SCALE
    omega

/-- 低于 `minimum_slope` 的 `slope` 不会让 `errorBoundNum` 返回 `some`。 -/
theorem errorBoundNum_none_of_lt_minimumSlope {passN slope : Nat} (hn : 0 < passN)
    (hlt : slope < minimumSlope passN) :
    errorBoundNum passN slope = none := by
  cases h : errorBoundNum passN slope with
  | none => rfl
  | some e =>
      exfalso
      have hle : minimumSlope passN ≤ slope :=
        (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e, h⟩
      omega

/-- 低于 `minimum_slope` 时 `slopeOKB` 为假。 -/
theorem slopeOKB_below_minimumSlope_false {passN Ln Ld slope : Nat} (hn : 0 < passN)
    (hlt : slope < minimumSlope passN) :
    slopeOKB passN Ln Ld slope = false := by
  unfold slopeOKB
  rw [errorBoundNum_none_of_lt_minimumSlope hn hlt]

/-- `slopeOKB` 在正 `pass_n` 下向上单调。 -/
theorem slopeOKB_mono {passN Ln Ld : Nat} (hn : 0 < passN) :
    ∀ a b, a ≤ b → slopeOKB passN Ln Ld a = true →
      slopeOKB passN Ln Ld b = true := by
  intro a b hab ha
  rw [slopeOKB_eq_true] at ha ⊢
  obtain ⟨e1, he1, hratio⟩ := ha
  have haMin : minimumSlope passN ≤ a :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e1, he1⟩
  have hbMin : minimumSlope passN ≤ b := by omega
  have hbsome : ∃ e2, errorBoundNum passN b = some e2 :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mpr hbMin
  obtain ⟨e2, he2⟩ := hbsome
  have hle : e2 ≤ e1 := errorBoundNum_antitone hab he1 he2
  refine ⟨e2, he2, ?_⟩
  unfold RatioLe at hratio ⊢
  exact Nat.le_trans (Nat.mul_le_mul_right Ld hle) hratio

/-- `required_slope` 的模型：若上界满足请求则返回二分结果，否则返回 `None`。 -/
def requiredSlopeModel (passN Ln Ld hi : Nat) : Option Nat :=
  if slopeOKB passN Ln Ld hi then
    some (searchMin (fun s => slopeOKB passN Ln Ld s) (minimumSlope passN) hi)
  else none

/-- 正 `pass_n` 且上界可行时，`requiredSlopeModel` 返回的正是满足
`SlopeOK` 的最小 `slope`（从 `minimum_slope` 到 `hi` 的二分搜索）。 -/
theorem requiredSlopeModel_leastOK {passN Ln Ld hi : Nat} (hn : 0 < passN)
    (hhi : slopeOKB passN Ln Ld hi = true) :
    ∃ s, requiredSlopeModel passN Ln Ld hi = some s ∧ LeastOK (SlopeOK passN Ln Ld) s := by
  have hsome := (slopeOKB_eq_true).mp hhi
  obtain ⟨e, he, _⟩ := hsome
  have hminhi : minimumSlope passN ≤ hi :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e, he⟩
  have hleastB := searchMin_leastOK (fun s => slopeOKB passN Ln Ld s)
    (slopeOKB_mono (passN := passN) (Ln := Ln) (Ld := Ld) hn) hminhi hhi
    (by
      intro y hy
      exact slopeOKB_below_minimumSlope_false hn hy)
  refine ⟨searchMin (fun s => slopeOKB passN Ln Ld s) (minimumSlope passN) hi, ?_, ?_⟩
  · unfold requiredSlopeModel
    rw [ite_eq_left hhi]
  · refine ⟨(slopeOKB_eq_true).mp hleastB.ok, ?_⟩
    intro y hy
    exact hleastB.least y ((slopeOKB_eq_true).mpr hy)

/-- 具体取 `hi = MAX_GAIN_DEN = 1e9` 时的 `required_slope` 模型。 -/
def requiredSlopeRustModel (passN Ln Ld : Nat) : Option Nat :=
  requiredSlopeModel passN Ln Ld MAX_GAIN_DEN

theorem requiredSlopeRustModel_leastOK {passN Ln Ld : Nat} (hn : 0 < passN)
    (hhi : slopeOKB passN Ln Ld MAX_GAIN_DEN = true) :
    ∃ s, requiredSlopeRustModel passN Ln Ld = some s ∧
      LeastOK (SlopeOK passN Ln Ld) s :=
  requiredSlopeModel_leastOK hn hhi

end CertSlope

end Yue
