import Yue.Adpcm

/-!
IMA ADPCM 状态数值模型：把 Rust 的 89 项步长表、步长索引表和预测器更新
映射到整数模型，证明每次编码/解码后预测器仍在 `i16` 范围内、步长索引仍在
`[0, 88]`，并且更新前的中间值落在 `i32` 范围内（不会触发 Rust 溢出 panic）。
不建模量化误差界、真实码流或 `YLA1` 容器。
-/

namespace Yue

section AdpcmState

/-- Rust `STEP_TABLE` 的 89 项精确取值。 -/
def imaStepTable : List Nat :=
  [7, 8, 9, 10, 11, 12, 13, 14, 16, 17, 19, 21, 23, 25, 28, 31, 34, 37, 41, 45, 50, 55, 60, 66,
   73, 80, 88, 97, 107, 118, 130, 143, 157, 173, 190, 209, 230, 253, 279, 307, 337, 371, 408, 449,
   494, 544, 598, 658, 724, 796, 876, 963, 1060, 1166, 1282, 1411, 1552, 1707, 1878, 2066, 2272,
   2499, 2749, 3024, 3327, 3660, 4026, 4428, 4871, 5358, 5894, 6484, 7132, 7845, 8630, 9493,
   10442, 11487, 12635, 13899, 15289, 16818, 18500, 20350, 22385, 24623, 27086, 29794, 32767]

/-- 越界回退 0（与 Rust 只在索引合法时访问不同，用于让模型全定义）。 -/
def imaStepAt (idx : Nat) : Nat := imaStepTable.getD idx 7

theorem imaStepTable_length : imaStepTable.length = 89 := by decide

theorem imaStepTable_all_le :
    imaStepTable.all (fun x => decide (x ≤ 32767)) = true := by decide

theorem imaStepTable_all_pos :
    imaStepTable.all (fun x => decide (7 ≤ x)) = true := by decide

/-- 合法索引对应的步长不超过 `i16::MAX`。 -/
theorem imaStepAt_le_max (idx : Nat) : imaStepAt idx ≤ 32767 := by
  unfold imaStepAt
  rw [List.getD_eq_getElem?_getD]
  cases h : imaStepTable[idx]? with
  | none => simp
  | some x =>
      have hx : x ∈ imaStepTable := List.mem_of_getElem? h
      have hall := List.all_eq_true.mp imaStepTable_all_le x hx
      exact of_decide_eq_true hall

/-- 表内步长恒为正且至少为 7。 -/
theorem imaStepAt_pos (idx : Nat) : 7 ≤ imaStepAt idx := by
  unfold imaStepAt
  rw [List.getD_eq_getElem?_getD]
  cases h : imaStepTable[idx]? with
  | none => simp
  | some x =>
      have hx : x ∈ imaStepTable := List.mem_of_getElem? h
      have hall := List.all_eq_true.mp imaStepTable_all_pos x hx
      exact of_decide_eq_true hall

theorem imaStepAt_zero : imaStepAt 0 = 7 := by decide

theorem imaStepAt_max : imaStepAt 88 = 32767 := by decide

/-- IMA 4-bit nibble 对应的增量：`step/8` 加上低三位的 4/2/1 权重项。 -/
def imaDelta (step nibble : Nat) : Nat :=
  step / 8 +
    (if 4 ≤ nibble % 8 then step else 0) +
    (if 2 ≤ nibble % 4 then step / 2 else 0) +
    (if nibble % 2 = 1 then step / 4 else 0)

/-- 单步增量上界：最多 `4 * step`（宽松但足以保证 `i32` 中间不溢出）。 -/
theorem imaDelta_le (step nibble : Nat) : imaDelta step nibble ≤ 4 * step := by
  unfold imaDelta
  have h8 : step / 8 ≤ step := Nat.div_le_self step 8
  have h2 : step / 2 ≤ step := Nat.div_le_self step 2
  have h4 : step / 4 ≤ step := Nat.div_le_self step 4
  split <;> split <;> split <;> omega

/-- `i16` 饱和钳位。 -/
def clampI16 (x : Int) : Int :=
  if x < -32768 then -32768 else if x > 32767 then 32767 else x

theorem clampI16_bounds (x : Int) : -32768 ≤ clampI16 x ∧ clampI16 x ≤ 32767 := by
  unfold clampI16
  split
  · omega
  · split <;> omega

theorem clampI16_eq_of_bounds {x : Int} (hlo : -32768 ≤ x) (hhi : x ≤ 32767) :
    clampI16 x = x := by
  unfold clampI16
  have h1 : ¬ x < -32768 := by omega
  have h2 : ¬ x > 32767 := by omega
  simp [h1, h2]

/-- 预测器原始更新（未钳位）：符号位为 1 时减，否则加。 -/
def rawPredictor (pred : Int) (step nibble : Nat) : Int :=
  if 8 ≤ nibble then pred - (imaDelta step nibble : Int)
  else pred + (imaDelta step nibble : Int)

/-- 预测器更新一步（饱和到 `i16`）。 -/
def updatePredictor (pred : Int) (step nibble : Nat) : Int :=
  clampI16 (rawPredictor pred step nibble)

/-- 合法预测器与合法步长下，原始更新值严格落在 `i32` 范围内。 -/
theorem rawPredictor_fits_i32 {pred : Int} {step : Nat} {nibble : Nat}
    (hpred : -32768 ≤ pred ∧ pred ≤ 32767) (hstep : step ≤ 32767) :
    -2147483648 ≤ rawPredictor pred step nibble ∧
      rawPredictor pred step nibble ≤ 2147483647 := by
  have hd : imaDelta step nibble ≤ 131068 := by
    have h1 := imaDelta_le step nibble
    have h2 : 4 * step ≤ 4 * 32767 := Nat.mul_le_mul_left 4 hstep
    omega
  have hdInt : (imaDelta step nibble : Int) ≤ 131068 := by omega
  have hdNonneg : (0 : Int) ≤ (imaDelta step nibble : Int) := Int.natCast_nonneg _
  unfold rawPredictor
  split <;> omega

theorem updatePredictor_bounds (pred : Int) (step nibble : Nat) :
    -32768 ≤ updatePredictor pred step nibble ∧
      updatePredictor pred step nibble ≤ 32767 :=
  clampI16_bounds _

/-- 编码器按阈值生成的 3 位幅度码（0..7）。 -/
def encodeCode (step diff : Nat) : Nat :=
  let d1 := if step ≤ diff then 4 else 0
  let r1 := if step ≤ diff then diff - step else diff
  let d2 := if step / 2 ≤ r1 then 2 else 0
  let r2 := if step / 2 ≤ r1 then r1 - step / 2 else r1
  let d3 := if step / 4 ≤ r2 then 1 else 0
  d1 + d2 + d3

theorem encodeCode_le7 (step diff : Nat) : encodeCode step diff ≤ 7 := by
  unfold encodeCode
  dsimp only
  split <;> split <;> split <;> omega

/-- 编码器产生的完整 4-bit nibble（符号位 + 幅度码，恒在 0..15）。 -/
theorem encodeNibble_le15 (step diff : Nat) (neg : Bool) :
    (if neg then 8 else 0) + encodeCode step diff ≤ 15 := by
  have h := encodeCode_le7 step diff
  cases neg <;> simp <;> omega

/-- 编码一步：与 Rust `encode_sample` 的更新使用同一 `updatePredictor` 与 `nextStepIndex`。 -/
def encodeStepModel (pred : Int) (idx nibble : Nat) : Int × Nat :=
  (updatePredictor pred (imaStepAt idx) nibble, nextStepIndex idx nibble)

/-- 解码一步。 -/
def decodeStepModel (pred : Int) (idx nibble : Nat) : Int × Nat :=
  (updatePredictor pred (imaStepAt idx) nibble, nextStepIndex idx nibble)

/-- IMA 状态合法不变量：预测器在 `i16` 范围，步长索引在 `0..=88`。 -/
def ImaValid (pred : Int) (idx : Nat) : Prop :=
  -32768 ≤ pred ∧ pred ≤ 32767 ∧ idx ≤ 88

theorem imaValid_zero : ImaValid 0 0 := by
  unfold ImaValid
  omega

/-- 任意 nibble 下，一步状态更新保持 IMA 合法不变量。 -/
theorem decodeStep_preserves {pred : Int} {idx nibble : Nat}
    (h : ImaValid pred idx) :
    ImaValid (decodeStepModel pred idx nibble).1 (decodeStepModel pred idx nibble).2 := by
  unfold ImaValid at h ⊢
  unfold decodeStepModel updatePredictor
  have hb := clampI16_bounds (rawPredictor pred (imaStepAt idx) nibble)
  have hi := nextStepIndex_le_max idx nibble h.2.2
  exact ⟨hb.1, hb.2, hi⟩

/-- 编码一步同样保持 IMA 合法不变量（编码 nibble 恒在 0..15）。 -/
theorem encodeStep_preserves {pred : Int} {idx nibble : Nat}
    (h : ImaValid pred idx) :
    ImaValid (encodeStepModel pred idx nibble).1 (encodeStepModel pred idx nibble).2 := by
  unfold ImaValid at h ⊢
  unfold encodeStepModel updatePredictor
  have hb := clampI16_bounds (rawPredictor pred (imaStepAt idx) nibble)
  have hi := nextStepIndex_le_max idx nibble h.2.2
  exact ⟨hb.1, hb.2, hi⟩

/-- 编码一序列 nibble 后状态仍合法。 -/
def runEncode (pred : Int) (idx : Nat) : List Nat → Int × Nat
  | [] => (pred, idx)
  | n :: ns =>
    let st := encodeStepModel pred idx n
    runEncode st.1 st.2 ns

theorem runEncode_preserves (pred : Int) (idx : Nat) (ns : List Nat)
    (h : ImaValid pred idx) :
    ImaValid (runEncode pred idx ns).1 (runEncode pred idx ns).2 := by
  induction ns generalizing pred idx with
  | nil => exact h
  | cons n ns ih =>
    exact ih _ _ (encodeStep_preserves h)

/-- 解码一序列 nibble 后状态仍合法。 -/
def runDecode (pred : Int) (idx : Nat) : List Nat → Int × Nat
  | [] => (pred, idx)
  | n :: ns =>
    let st := decodeStepModel pred idx n
    runDecode st.1 st.2 ns

theorem runDecode_preserves (pred : Int) (idx : Nat) (ns : List Nat)
    (h : ImaValid pred idx) :
    ImaValid (runDecode pred idx ns).1 (runDecode pred idx ns).2 := by
  induction ns generalizing pred idx with
  | nil => exact h
  | cons n ns ih =>
    exact ih _ _ (decodeStep_preserves h)

/-- 初始状态经任意 nibble 流解码后仍合法，且每个中间状态都合法。 -/
theorem runDecode_from_zero_valid (ns : List Nat) :
    ImaValid (runDecode 0 0 ns).1 (runDecode 0 0 ns).2 :=
  runDecode_preserves 0 0 ns imaValid_zero

/-- 编码后的状态也始终合法。 -/
theorem runEncode_from_zero_valid (ns : List Nat) :
    ImaValid (runEncode 0 0 ns).1 (runEncode 0 0 ns).2 :=
  runEncode_preserves 0 0 ns imaValid_zero

end AdpcmState

end Yue
