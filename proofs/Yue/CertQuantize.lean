import Yue.CertCover

/-!
# 频带量化函数的整数模型

本模块建模 `crates/yue-resample/src/cert.rs` 中的四个频带量化函数：

* `quantize_pass`：向下取整，结果必须落在 `[1, 2047]`，否则 `None`；
* `quantize_pass_ceil`：向上取整后运行 `while n < 2048 && n/4096 < passband` 修正循环，
  结果必须落在 `[1, 2047]`，否则 `None`；
* `quantize_stop_floor`：向下取整后运行 `while n > 0 && n/4096 > stopband` 修正循环，
  结果必须落在 `[1, 2047]`，否则 `None`；
* `quantize_stop`：向上取整后截到 `2048`，结果必须落在 `[1, 2047]`，否则 `None`。

输入 `f64` 被抽象为精确正有理数 `num / den`（`0 < num/den ≤ 1/2`，即
`validBand num den`）；`f64` 乘法、`floor`/`ceil`、`is_finite`、`as` 转换与
`f64::from(u32)` 舍入不在模型内。在精确有理数模型下，`gridCeil`/`gridFloor`
已经满足修正循环的停止条件，两个循环都是空转；模块仍显式建模循环并证明其
在 `gridCeil`/`gridFloor` 上不动。
-/

namespace Yue

namespace CertQuantize

/-- 合法频带输入：`0 < num/den ≤ 1/2`（`den > 0`）。 -/
def validBand (num den : Nat) : Prop :=
  0 < den ∧ 0 < num ∧ 2 * num ≤ den

instance (num den : Nat) : Decidable (validBand num den) := by
  unfold validBand
  infer_instance

/-- `quantize_pass_ceil` 的修正循环：`n < 2048` 且 `n/4096 < num/den` 时加一。 -/
def passCeilLoop (num den : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
      if n < bandHalf ∧ n * den < num * bandScale then
        passCeilLoop num den fuel (n + 1)
      else n

/-- `quantize_stop_floor` 的修正循环：`n > 0` 且 `n/4096 > num/den` 时减一。 -/
def stopFloorLoop (num den : Nat) : Nat → Nat → Nat
  | 0, n => n
  | fuel + 1, n =>
      if 0 < n ∧ num * bandScale < n * den then
        stopFloorLoop num den fuel (n - 1)
      else n

/-- `quantize_pass` 的精确有理数模型：向下量化并检查 `[1, 2047]`。 -/
def quantizePass (num den : Nat) : Option Nat :=
  if validBand num den then
    let n := gridFloor num den
    if 1 ≤ n ∧ n < bandHalf then some n else none
  else none

/-- `quantize_pass_ceil` 的精确有理数模型：向上量化、运行修正循环并检查 `[1, 2047]`。 -/
def quantizePassCeil (num den : Nat) : Option Nat :=
  if validBand num den then
    let n := passCeilLoop num den bandHalf (gridCeil num den)
    if 0 < n ∧ n < bandHalf then some n else none
  else none

/-- `quantize_stop_floor` 的精确有理数模型：向下量化、运行修正循环并检查 `[1, 2047]`。 -/
def quantizeStopFloor (num den : Nat) : Option Nat :=
  if validBand num den then
    let n := stopFloorLoop num den bandHalf (gridFloor num den)
    if 0 < n ∧ n < bandHalf then some n else none
  else none

/-- `quantize_stop` 的精确有理数模型：向上量化、截到 `2048` 并检查 `[1, 2047]`。 -/
def quantizeStop (num den : Nat) : Option Nat :=
  if validBand num den then
    let n := Nat.min (gridCeil num den) bandHalf
    if 0 < n ∧ n < bandHalf then some n else none
  else none

/-- 在 `gridCeil` 上，`passCeilLoop` 的停止条件已成立，循环不改变结果。 -/
theorem passCeilLoop_fixed {num den : Nat} (hden : 0 < den) :
    ∀ fuel, passCeilLoop num den fuel (gridCeil num den) = gridCeil num den := by
  intro fuel
  have hge := gridCeil_mul_ge num den hden
  have hnot : ¬ (gridCeil num den < bandHalf ∧
      gridCeil num den * den < num * bandScale) := by
    intro h
    omega
  cases fuel with
  | zero => rfl
  | succ fuel =>
      unfold passCeilLoop
      rw [ite_eq_right hnot]

/-- 在 `gridFloor` 上，`stopFloorLoop` 的停止条件已成立，循环不改变结果。 -/
theorem stopFloorLoop_fixed (num den : Nat) :
    ∀ fuel, stopFloorLoop num den fuel (gridFloor num den) = gridFloor num den := by
  intro fuel
  have hle := gridFloor_mul_le num den
  have hnot : ¬ (0 < gridFloor num den ∧
      num * bandScale < gridFloor num den * den) := by
    intro h
    omega
  cases fuel with
  | zero => rfl
  | succ fuel =>
      unfold stopFloorLoop
      rw [ite_eq_right hnot]

/-- 合法正有理数的 `gridCeil` 严格为正。 -/
theorem gridCeil_pos {num den : Nat} (hv : validBand num den) :
    0 < gridCeil num den := by
  have hden := hv.1
  have hnum := hv.2.1
  have hge := gridCeil_mul_ge num den hden
  have hpos : 0 < num * bandScale := by
    apply Nat.mul_pos hnum
    unfold bandScale
    omega
  by_cases hz : gridCeil num den = 0
  · rw [hz] at hge
    simp only [Nat.zero_mul] at hge
    omega
  · omega

/-- 非法输入下 `quantizePass` 返回 `None`。 -/
theorem quantizePass_eq_none_of_not_valid {num den : Nat} (h : ¬ validBand num den) :
    quantizePass num den = none := by
  unfold quantizePass
  rw [ite_eq_right h]

/-- 合法输入下 `quantizePass` 返回 `some n` 当且仅当 `n` 是 `[1, 2047]` 内的向下量化值。 -/
theorem quantizePass_eq_some_iff {num den n : Nat} (hv : validBand num den) :
    quantizePass num den = some n ↔
      n = gridFloor num den ∧ 1 ≤ n ∧ n < bandHalf := by
  unfold quantizePass
  rw [ite_eq_left hv]
  dsimp only
  by_cases hc : 1 ≤ gridFloor num den ∧ gridFloor num den < bandHalf
  · rw [ite_eq_left hc]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_⟩
      constructor <;> omega
    · intro h
      have hn : n = gridFloor num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hc
      have hg := h.1
      constructor <;> omega

/-- 合法输入下 `quantizePass` 返回 `None` 当且仅当向下量化值不在 `[1, 2047]`。 -/
theorem quantizePass_eq_none_iff {num den : Nat} (hv : validBand num den) :
    quantizePass num den = none ↔
      ¬ (1 ≤ gridFloor num den ∧ gridFloor num den < bandHalf) := by
  unfold quantizePass
  rw [ite_eq_left hv]
  dsimp only
  by_cases hc : 1 ≤ gridFloor num den ∧ gridFloor num den < bandHalf
  · rw [ite_eq_left hc]
    constructor
    · intro h; cases h
    · intro h; exfalso; exact h hc
  · rw [ite_eq_right hc]
    constructor
    · intro _; exact hc
    · intro _; rfl

/-- 合法输入下 `quantizePass` 的输出是向下量化：`n/4096 ≤ num/den`。 -/
theorem quantizePass_sound {num den n : Nat} (hv : validBand num den)
    (h : quantizePass num den = some n) : n * den ≤ num * bandScale := by
  have hn := (quantizePass_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridFloor_mul_le num den

/-- 合法输入下 `quantizePassCeil` 返回 `some n` 当且仅当 `n` 是 `[1, 2047]` 内的向上量化值。 -/
theorem quantizePassCeil_eq_some_iff {num den n : Nat} (hv : validBand num den) :
    quantizePassCeil num den = some n ↔
      n = gridCeil num den ∧ n < bandHalf := by
  unfold quantizePassCeil
  rw [ite_eq_left hv]
  dsimp only
  rw [passCeilLoop_fixed hv.1 bandHalf]
  have hpos := gridCeil_pos hv
  by_cases hc : 0 < gridCeil num den ∧ gridCeil num den < bandHalf
  · rw [ite_eq_left hc]
    constructor
    · intro heq
      injection heq with hval
      exact ⟨hval.symm, by omega⟩
    · intro h
      have hn : n = gridCeil num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hc
      constructor
      · exact hpos
      · have := h.1
        omega

/-- 合法输入下 `quantizePassCeil` 返回 `None` 当且仅当向上量化值不小于 `2048`。 -/
theorem quantizePassCeil_eq_none_iff {num den : Nat} (hv : validBand num den) :
    quantizePassCeil num den = none ↔ ¬ (gridCeil num den < bandHalf) := by
  unfold quantizePassCeil
  rw [ite_eq_left hv]
  dsimp only
  rw [passCeilLoop_fixed hv.1 bandHalf]
  have hpos := gridCeil_pos hv
  by_cases hc : gridCeil num den < bandHalf
  · have hc' : 0 < gridCeil num den ∧ gridCeil num den < bandHalf := ⟨hpos, hc⟩
    rw [ite_eq_left hc']
    constructor
    · intro h; cases h
    · intro h; exfalso; exact h hc
  · have hc' : ¬ (0 < gridCeil num den ∧ gridCeil num den < bandHalf) := by
      intro h; exact hc h.2
    rw [ite_eq_right hc']
    constructor
    · intro _; exact hc
    · intro _; rfl

/-- 合法输入下 `quantizePassCeil` 的输出是向上量化：`num/den ≤ n/4096`。 -/
theorem quantizePassCeil_covers {num den n : Nat} (hv : validBand num den)
    (h : quantizePassCeil num den = some n) : num * bandScale ≤ n * den := by
  have hn := (quantizePassCeil_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridCeil_mul_ge num den hv.1

/-- 合法输入下 `quantizeStopFloor` 返回 `some n` 当且仅当 `n` 是 `[1, 2047]` 内的向下量化值。 -/
theorem quantizeStopFloor_eq_some_iff {num den n : Nat} (hv : validBand num den) :
    quantizeStopFloor num den = some n ↔
      n = gridFloor num den ∧ 1 ≤ n ∧ n < bandHalf := by
  unfold quantizeStopFloor
  rw [ite_eq_left hv]
  dsimp only
  rw [stopFloorLoop_fixed]
  by_cases hcond : 0 < gridFloor num den ∧ gridFloor num den < bandHalf
  · rw [ite_eq_left hcond]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_⟩
      constructor <;> omega
    · intro h
      have hn : n = gridFloor num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hcond]
    constructor
    · intro h; cases h
    · intro h
      exfalso
      apply hcond
      have hg := h.1
      constructor <;> omega

/-- 合法输入下 `quantizeStopFloor` 返回 `None` 当且仅当向下量化值不在 `[1, 2047]`。 -/
theorem quantizeStopFloor_eq_none_iff {num den : Nat} (hv : validBand num den) :
    quantizeStopFloor num den = none ↔
      ¬ (1 ≤ gridFloor num den ∧ gridFloor num den < bandHalf) := by
  unfold quantizeStopFloor
  rw [ite_eq_left hv]
  dsimp only
  rw [stopFloorLoop_fixed]
  by_cases hcond : 0 < gridFloor num den ∧ gridFloor num den < bandHalf
  · rw [ite_eq_left hcond]
    constructor
    · intro h; cases h
    · intro h; exfalso; apply h; constructor <;> omega
  · rw [ite_eq_right hcond]
    constructor
    · intro _ h
      exact hcond ⟨by omega, h.2⟩
    · intro _; rfl

/-- 合法输入下 `quantizeStopFloor` 的输出是向下量化：`n/4096 ≤ num/den`。 -/
theorem quantizeStopFloor_sound {num den n : Nat} (hv : validBand num den)
    (h : quantizeStopFloor num den = some n) : n * den ≤ num * bandScale := by
  have hn := (quantizeStopFloor_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridFloor_mul_le num den

/-- 合法输入下 `quantizeStop` 返回 `some n` 当且仅当 `n` 是 `[1, 2047]` 内的向上量化值。 -/
theorem quantizeStop_eq_some_iff {num den n : Nat} (hv : validBand num den) :
    quantizeStop num den = some n ↔
      n = gridCeil num den ∧ n < bandHalf := by
  unfold quantizeStop
  rw [ite_eq_left hv]
  dsimp only
  have hle : gridCeil num den ≤ bandHalf :=
    gridCeil_le_half num den hv.1 hv.2.2
  have hpos := gridCeil_pos hv
  by_cases hlt : gridCeil num den < bandHalf
  · have hmin : Nat.min (gridCeil num den) bandHalf = gridCeil num den :=
      Nat.min_eq_left (Nat.le_of_lt hlt)
    rw [hmin]
    have hcond : 0 < gridCeil num den ∧ gridCeil num den < bandHalf := ⟨hpos, hlt⟩
    rw [ite_eq_left hcond]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_⟩
      omega
    · intro h
      have hn : n = gridCeil num den := h.1
      subst hn
      rfl
  · have heqhalf : gridCeil num den = bandHalf := by omega
    have hmin : Nat.min (gridCeil num den) bandHalf = bandHalf := by
      rw [heqhalf]
      exact Nat.min_self bandHalf
    rw [hmin]
    have hcond : ¬ (0 < bandHalf ∧ bandHalf < bandHalf) := by omega
    rw [ite_eq_right hcond]
    constructor
    · intro h; cases h
    · intro h
      exfalso
      have hn : n = gridCeil num den := h.1
      have hlt' : n < bandHalf := h.2
      omega

/-- 合法输入下 `quantizeStop` 返回 `None` 当且仅当向上量化值不小于 `2048`。 -/
theorem quantizeStop_eq_none_iff {num den : Nat} (hv : validBand num den) :
    quantizeStop num den = none ↔ ¬ (gridCeil num den < bandHalf) := by
  unfold quantizeStop
  rw [ite_eq_left hv]
  dsimp only
  have hle : gridCeil num den ≤ bandHalf :=
    gridCeil_le_half num den hv.1 hv.2.2
  have hpos := gridCeil_pos hv
  by_cases hlt : gridCeil num den < bandHalf
  · have hmin : Nat.min (gridCeil num den) bandHalf = gridCeil num den :=
      Nat.min_eq_left (Nat.le_of_lt hlt)
    rw [hmin]
    have hcond : 0 < gridCeil num den ∧ gridCeil num den < bandHalf := ⟨hpos, hlt⟩
    rw [ite_eq_left hcond]
    constructor
    · intro h; cases h
    · intro h; exfalso; exact h hlt
  · have heqhalf : gridCeil num den = bandHalf := by omega
    have hmin : Nat.min (gridCeil num den) bandHalf = bandHalf := by
      rw [heqhalf]
      exact Nat.min_self bandHalf
    rw [hmin]
    have hcond : ¬ (0 < bandHalf ∧ bandHalf < bandHalf) := by omega
    rw [ite_eq_right hcond]
    constructor
    · intro _; exact hlt
    · intro _; rfl

/-- 合法输入下 `quantizeStop` 的输出是向上量化：`num/den ≤ n/4096`。 -/
theorem quantizeStop_covers {num den n : Nat} (hv : validBand num den)
    (h : quantizeStop num den = some n) : num * bandScale ≤ n * den := by
  have hn := (quantizeStop_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridCeil_mul_ge num den hv.1

/-- 具体值：`18/100` 向下量化得到 `737/4096`。 -/
theorem quantizePass_example_18_100 : quantizePass 18 100 = some 737 := by
  have hv : validBand 18 100 := by unfold validBand; omega
  rw [quantizePass_eq_some_iff hv]
  constructor
  · decide
  · constructor <;> decide

/-- 具体值：`18/100` 向上量化得到 `738/4096`。 -/
theorem quantizePassCeil_example_18_100 : quantizePassCeil 18 100 = some 738 := by
  have hv : validBand 18 100 := by unfold validBand; omega
  rw [quantizePassCeil_eq_some_iff hv]
  constructor
  · decide
  · decide

/-- 具体值：`35/100` 向下量化得到 `1433/4096`。 -/
theorem quantizeStopFloor_example_35_100 : quantizeStopFloor 35 100 = some 1433 := by
  have hv : validBand 35 100 := by unfold validBand; omega
  rw [quantizeStopFloor_eq_some_iff hv]
  constructor
  · decide
  · constructor <;> decide

/-- 具体值：`35/100` 向上量化得到 `1434/4096`。 -/
theorem quantizeStop_example_35_100 : quantizeStop 35 100 = some 1434 := by
  have hv : validBand 35 100 := by unfold validBand; omega
  rw [quantizeStop_eq_some_iff hv]
  constructor
  · decide
  · decide

/-- 半采样率端点 `1/2` 量化为 `2048`，被 `< 2048` 检查全部拒绝。 -/
theorem quantize_half_boundary :
    quantizePass 1 2 = none ∧ quantizePassCeil 1 2 = none ∧
      quantizeStopFloor 1 2 = none ∧ quantizeStop 1 2 = none := by
  have hv : validBand 1 2 := by unfold validBand; omega
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [quantizePass_eq_none_iff hv]
    decide
  · rw [quantizePassCeil_eq_none_iff hv]
    decide
  · rw [quantizeStopFloor_eq_none_iff hv]
    decide
  · rw [quantizeStop_eq_none_iff hv]
    decide

end CertQuantize

end Yue
