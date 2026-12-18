import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Biquad` 节点的整数流式模型。

`biquadPush` 对应 Rust `biquad_step`：转置直接 II 型双二阶，
`y = sat((b0*x + s1*ONE) >> 30)`，
`s1' = sat((b1*x - a1*y + s2*ONE) >> 30)`，
`s2' = sat((b2*x - a2*y) >> 30)`；
`biquadRun` 线程化 `(s1, s2)` 状态并收集输出（对应跨块连续调用 `process_block`）。

覆盖：
1. 数值安全：系数在 `[-2·ONE, 2·ONE]`、状态与样本在 `[-ONE, ONE]` 时，三处 Q60
   累加器绝对值分别不超过 `3/5/4 * ONE^2`，加四舍五入偏移后仍在 `i64` 与 `i128`
   范围内；输出恒在 `[-ONE, ONE]` 与 `i32` 范围（每步先削波再转 `i32`）。
2. 有界性：无论系数与初态如何，每一步之后的输出与下一状态都因削波留在
   `[-ONE, ONE]`；处理任意输入流后的输出全部有界，合法初态下最终状态有界。
3. 语义：单位系数 `(ONE,0,0,0,0)` 从零状态是恒等直通；仅 `b0` 的非零系数从零
   状态首样本等价于 Q1.30 增益；全零输入与零状态保持静音；输出个数等于输入个数；
   逐块处理可拼接（`biquadRun_append`）。
-/

namespace Yue

section GraphBiquad

/-- 双二阶系数绝对值的允许上界：`2 * ONE = 2^31`（Q1.30 的 ±2.0）。 -/
def biquadCoefMax : Int := 2 * ONE

/-- 把 Q60 累加器四舍五入右移 30 并削波到 `[-ONE, ONE]`；对应 Rust `sat_shift_q30`。 -/
def biquadShiftClip (acc : Int) : Int := clip ((acc + HALF) / ONE)

theorem biquadShiftClip_bounds (acc : Int) : absLe (biquadShiftClip acc) ONE :=
  clip_bounds _

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem biquadShiftClip_fits_i32 (acc : Int) :
    -(2 ^ 31 : Int) ≤ biquadShiftClip acc ∧
      biquadShiftClip acc ≤ (2 ^ 31 : Int) - 1 := by
  have h := biquadShiftClip_bounds acc
  unfold absLe at h
  unfold ONE at h
  omega

/-- 零累加器经四舍五入右移与削波后仍是 0。 -/
theorem biquadShiftClip_zero : biquadShiftClip 0 = 0 := by
  unfold biquadShiftClip HALF ONE clip
  decide

theorem absLe_refl_one : absLe ONE ONE := by
  unfold absLe
  decide

/-- 系数在 `±2·ONE`、样本在 `±ONE` 时，乘积绝对值不超过 `2·ONE^2`。 -/
theorem absLe_mul_biquad_coef {a b : Int}
    (ha : absLe a biquadCoefMax) (hb : absLe b ONE) :
    absLe (a * b) (2 * ONE * ONE) := by
  have hM : (0 : Int) ≤ biquadCoefMax := by
    unfold biquadCoefMax ONE
    decide
  have h := absLe_mul hM ha hb
  simpa [biquadCoefMax] using h

/-- 状态项 `s * ONE` 在 `|s| ≤ ONE` 时绝对值不超过 `ONE^2`。 -/
theorem absLe_state_mul_one {s : Int} (hs : absLe s ONE) :
    absLe (s * ONE) (ONE * ONE) :=
  absLe_mul (by unfold ONE; decide) hs absLe_refl_one

/-- 输出累加器 `b0*x + s1*ONE` 的绝对值不超过 `3·ONE^2`。 -/
theorem biquadYAcc_absLe {b0 s1 x : Int}
    (hb0 : absLe b0 biquadCoefMax) (hs1 : absLe s1 ONE) (hx : absLe x ONE) :
    absLe (b0 * x + s1 * ONE) (3 * ONE * ONE) := by
  have hp : absLe (b0 * x) (2 * ONE * ONE) := absLe_mul_biquad_coef hb0 hx
  have hs : absLe (s1 * ONE) (ONE * ONE) := absLe_state_mul_one hs1
  have hsum := absLe_add hp hs
  exact absLe_mono hsum (by unfold ONE; decide)

/-- 状态 `s1'` 累加器 `b1*x - a1*y + s2*ONE` 的绝对值不超过 `5·ONE^2`。 -/
theorem biquadS1Acc_absLe {b1 a1 s2 x y : Int}
    (hb1 : absLe b1 biquadCoefMax) (ha1 : absLe a1 biquadCoefMax)
    (hs2 : absLe s2 ONE) (hx : absLe x ONE) (hy : absLe y ONE) :
    absLe (b1 * x - a1 * y + s2 * ONE) (5 * ONE * ONE) := by
  have hp : absLe (b1 * x) (2 * ONE * ONE) := absLe_mul_biquad_coef hb1 hx
  have hq : absLe (a1 * y) (2 * ONE * ONE) := absLe_mul_biquad_coef ha1 hy
  have hsub : absLe (b1 * x - a1 * y) (2 * ONE * ONE + 2 * ONE * ONE) := by
    unfold absLe at hp hq ⊢
    constructor <;> omega
  have hs : absLe (s2 * ONE) (ONE * ONE) := absLe_state_mul_one hs2
  have hsum := absLe_add hsub hs
  exact absLe_mono hsum (by unfold ONE; decide)

/-- 状态 `s2'` 累加器 `b2*x - a2*y` 的绝对值不超过 `4·ONE^2`。 -/
theorem biquadS2Acc_absLe {b2 a2 x y : Int}
    (hb2 : absLe b2 biquadCoefMax) (ha2 : absLe a2 biquadCoefMax)
    (hx : absLe x ONE) (hy : absLe y ONE) :
    absLe (b2 * x - a2 * y) (4 * ONE * ONE) := by
  have hp : absLe (b2 * x) (2 * ONE * ONE) := absLe_mul_biquad_coef hb2 hx
  have hq : absLe (a2 * y) (2 * ONE * ONE) := absLe_mul_biquad_coef ha2 hy
  have hsub : absLe (b2 * x - a2 * y) (2 * ONE * ONE + 2 * ONE * ONE) := by
    unfold absLe at hp hq ⊢
    constructor <;> omega
  exact absLe_mono hsub (by unfold ONE; decide)

/-- 任意 `|acc| ≤ 5·ONE^2` 的累加器加上四舍五入偏移后仍落在 `i64` 范围内
（`5·2^60 + 2^29 < 2^63`）。 -/
theorem biquadAcc_add_half_fits_i64 (acc : Int)
    (h : absLe acc (5 * ONE * ONE)) :
    -(2 ^ 63 : Int) ≤ acc + HALF ∧ acc + HALF ≤ (2 ^ 63 : Int) - 1 := by
  unfold absLe at h
  have hmax : (5 * ONE * ONE : Int) + HALF ≤ 2 ^ 63 - 1 := by
    unfold ONE HALF
    decide
  have hhalf : (0 : Int) ≤ HALF := by
    unfold HALF
    decide
  omega

/-- 单个输出样本：Q60 累加、四舍五入右移 30 并削波。 -/
def biquadY (b0 s1 x : Int) : Int :=
  biquadShiftClip (b0 * x + s1 * ONE)

/-- 下一拍的 `s1` 状态。 -/
def biquadS1 (b1 a1 s2 x y : Int) : Int :=
  biquadShiftClip (b1 * x - a1 * y + s2 * ONE)

/-- 下一拍的 `s2` 状态。 -/
def biquadS2 (b2 a2 x y : Int) : Int :=
  biquadShiftClip (b2 * x - a2 * y)

theorem biquadY_bounds (b0 s1 x : Int) : absLe (biquadY b0 s1 x) ONE :=
  biquadShiftClip_bounds _

theorem biquadS1_bounds (b1 a1 s2 x y : Int) : absLe (biquadS1 b1 a1 s2 x y) ONE :=
  biquadShiftClip_bounds _

theorem biquadS2_bounds (b2 a2 x y : Int) : absLe (biquadS2 b2 a2 x y) ONE :=
  biquadShiftClip_bounds _

/-- Rust `biquad_step` 的纯函数模型：输入系数、状态 `(s1, s2)` 与样本 `x`，
返回 `(输出, 新状态)`。 -/
def biquadPush (b0 b1 b2 a1 a2 : Int) (s : Int × Int) (x : Int) : Int × (Int × Int) :=
  let y := biquadY b0 s.1 x
  (y, (biquadS1 b1 a1 s.2 x y, biquadS2 b2 a2 x y))

/-- 每一步的输出都因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem biquadPush_out_absLe (b0 b1 b2 a1 a2 : Int) (s : Int × Int) (x : Int) :
    absLe (biquadPush b0 b1 b2 a1 a2 s x).1 ONE := by
  unfold biquadPush
  exact biquadY_bounds b0 s.1 x

/-- 每一步之后的两个状态都因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem biquadPush_state_absLe (b0 b1 b2 a1 a2 : Int) (s : Int × Int) (x : Int) :
    absLe (biquadPush b0 b1 b2 a1 a2 s x).2.1 ONE ∧
      absLe (biquadPush b0 b1 b2 a1 a2 s x).2.2 ONE := by
  unfold biquadPush
  constructor
  · exact biquadS1_bounds b1 a1 s.2 x (biquadY b0 s.1 x)
  · exact biquadS2_bounds b2 a2 x (biquadY b0 s.1 x)

/-- 单位系数 `(ONE,0,0,0,0)` 在值域内保持样本：`(ONE*x + HALF)/ONE = x` 后不触发削波。 -/
theorem biquad_shift_self {x : Int} (hx : absLe x ONE) :
    biquadShiftClip (ONE * x) = x := by
  unfold biquadShiftClip
  have hdiv : (ONE * x + HALF) / ONE = x := by
    rw [Int.mul_comm ONE x]
    unfold HALF ONE
    rw [Int.add_comm]
    rw [Int.add_mul_ediv_right 536870912 x (by decide : (1073741824 : Int) ≠ 0)]
    rw [show (536870912 : Int) / 1073741824 = 0 by decide]
    rw [Int.zero_add]
  rw [hdiv]
  exact clip_eq_self_of_absLe hx

/-- 系数 `(ONE,0,0,0,0)`、零状态是恒等直通，且状态保持为零。 -/
theorem biquadPush_identity (x : Int) (hx : absLe x ONE) :
    biquadPush ONE 0 0 0 0 (0, 0) x = (x, (0, 0)) := by
  have hy : biquadY ONE 0 x = x := by
    unfold biquadY
    simpa using biquad_shift_self hx
  unfold biquadPush
  rw [hy]
  simp [biquadS1, biquadS2, biquadShiftClip_zero]

/-- 仅 `b0` 非零时，从零状态出发的首样本就是 Q1.30 增益（四舍五入右移加削波），
状态仍回到零。 -/
theorem biquadPush_gain (g x : Int) :
    biquadPush g 0 0 0 0 (0, 0) x = (biquadShiftClip (g * x), (0, 0)) := by
  unfold biquadPush biquadY
  simp [biquadS1, biquadS2, biquadShiftClip_zero]

/-- 全零输入与零状态保持静音（对任意系数成立）。 -/
theorem biquadPush_silence (b0 b1 b2 a1 a2 : Int) :
    biquadPush b0 b1 b2 a1 a2 (0, 0) 0 = (0, (0, 0)) := by
  unfold biquadPush biquadY biquadS1 biquadS2
  simp [biquadShiftClip_zero]

/-- 按顺序处理整个输入流，线程化 `(s1, s2)` 状态；对应跨块连续调用 `process_block`。 -/
def biquadRun (b0 b1 b2 a1 a2 : Int) (xs : List Int) (s : Int × Int) :
    List Int × (Int × Int) :=
  match xs with
  | [] => ([], s)
  | x :: rest =>
    let step := biquadPush b0 b1 b2 a1 a2 s x
    let tail := biquadRun b0 b1 b2 a1 a2 rest step.2
    (step.1 :: tail.1, tail.2)

/-- 空输入不产生输出，也不改变状态。 -/
theorem biquadRun_nil (b0 b1 b2 a1 a2 : Int) (s : Int × Int) :
    biquadRun b0 b1 b2 a1 a2 [] s = ([], s) := rfl

/-- 单步展开 `biquadRun`。 -/
theorem biquadRun_cons (b0 b1 b2 a1 a2 : Int) (x : Int) (rest : List Int)
    (s : Int × Int) :
    biquadRun b0 b1 b2 a1 a2 (x :: rest) s =
      let step := biquadPush b0 b1 b2 a1 a2 s x
      let tail := biquadRun b0 b1 b2 a1 a2 rest step.2
      (step.1 :: tail.1, tail.2) := rfl

/-- 处理 `xs` 后的输出个数恰好等于输入个数（含空输入）。 -/
theorem biquadRun_outputs_length (b0 b1 b2 a1 a2 : Int) (xs : List Int) :
    ∀ s : Int × Int,
      (biquadRun b0 b1 b2 a1 a2 xs s).1.length = xs.length := by
  induction xs with
  | nil =>
    intro s
    rfl
  | cons x rest ih =>
    intro s
    unfold biquadRun
    simp only [List.length_cons]
    rw [ih (biquadPush b0 b1 b2 a1 a2 s x).2]

/-- 处理任意输入流后的所有输出样本都在 `[-ONE, ONE]`。 -/
theorem biquadRun_outputs_bounded (b0 b1 b2 a1 a2 : Int) (xs : List Int)
    (s : Int × Int) :
    ∀ y ∈ (biquadRun b0 b1 b2 a1 a2 xs s).1, absLe y ONE := by
  induction xs generalizing s with
  | nil =>
    intro y hy
    rw [biquadRun_nil] at hy
    simp at hy
  | cons x rest ih =>
    intro y hy
    unfold biquadRun at hy
    simp only [List.mem_cons] at hy
    cases hy with
    | inl h =>
      rw [h]
      exact biquadPush_out_absLe b0 b1 b2 a1 a2 s x
    | inr h =>
      exact ih (biquadPush b0 b1 b2 a1 a2 s x).2 y h

/-- 初态两个分量都在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]`。 -/
theorem biquadRun_state_absLe (b0 b1 b2 a1 a2 : Int) (xs : List Int) :
    ∀ s : Int × Int, absLe s.1 ONE → absLe s.2 ONE →
      absLe (biquadRun b0 b1 b2 a1 a2 xs s).2.1 ONE ∧
        absLe (biquadRun b0 b1 b2 a1 a2 xs s).2.2 ONE := by
  induction xs with
  | nil =>
    intro s h1 h2
    exact ⟨h1, h2⟩
  | cons x rest ih =>
    intro s h1 h2
    unfold biquadRun
    dsimp only
    exact ih (biquadPush b0 b1 b2 a1 a2 s x).2
      (biquadPush_state_absLe b0 b1 b2 a1 a2 s x).1
      (biquadPush_state_absLe b0 b1 b2 a1 a2 s x).2

/-- 分块处理可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys`。 -/
theorem biquadRun_append (b0 b1 b2 a1 a2 : Int) (xs ys : List Int)
    (s : Int × Int) :
    biquadRun b0 b1 b2 a1 a2 (xs ++ ys) s =
      let first := biquadRun b0 b1 b2 a1 a2 xs s
      let second := biquadRun b0 b1 b2 a1 a2 ys first.2
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing s with
  | nil =>
    simp only [List.nil_append, biquadRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, biquadRun_cons]
    rw [biquadRun_cons]
    have hrec := ih (biquadPush b0 b1 b2 a1 a2 s x).2
    simp only
    rw [hrec]
    rw [List.cons_append]

/-- 输入都在 `[-ONE, ONE]` 时，单位系数从零状态流式处理是恒等直通且状态保持为零。 -/
theorem biquadRun_identity (xs : List Int) (hxs : ∀ x ∈ xs, absLe x ONE) :
    biquadRun ONE 0 0 0 0 xs (0, 0) = (xs, (0, 0)) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ y ∈ rest, absLe y ONE := fun y hy => hxs y (by simp [hy])
    rw [biquadRun_cons, biquadPush_identity x hx]
    simp only [ih hrest]

/-- 任意系数下，长为 `n` 的零输入流从零状态得到的仍是全零输出与零状态。 -/
theorem biquadRun_silence (b0 b1 b2 a1 a2 : Int) (n : Nat) :
    biquadRun b0 b1 b2 a1 a2 (List.replicate n 0) (0, 0) =
      (List.replicate n 0, (0, 0)) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, biquadRun_cons, biquadPush_silence]
    simp only [ih]

end GraphBiquad

end Yue