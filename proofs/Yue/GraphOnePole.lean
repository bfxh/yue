import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::OnePole` 节点的整数流式模型。

`onePolePush` 对应 Rust `onepole_step`：一阶低通/指数平滑
`y[n] = sat((k*x[n] + (ONE - k)*y[n-1] + HALF) >> 30)`，`k ∈ [0, ONE]`；
`onePoleRun` 线程化状态并收集输出（对应跨块连续调用 `process_block`）。

覆盖：
1. 数值安全：`k ∈ [0, ONE]`、样本与状态在 `[-ONE, ONE]` 时，累加器
   `k*x + (ONE - k)*y` 的绝对值不超过 `ONE^2`，加四舍五入偏移后仍在 `i64` 范围内；
   输出恒在 `[-ONE, ONE]` 与 `i32` 范围（削波后转 `i32`）。
2. 有界性：每一步的输出与下一状态都因削波落在 `[-ONE, ONE]`；任意输入流的全部输出有界，
   合法初态下最终状态有界；输出个数等于输入个数。
3. 语义：`k = ONE` 在值域内是恒等直通；`k = 0` 保持上一输出（零初态保持静音）；
   `x = y` 是不动点；全零输入与零状态保持静音；逐块处理可拼接（`onePoleRun_append`）。
-/

namespace Yue

section GraphOnePole

/-- 单步输出：`clip ((k*x + (ONE - k)*y + HALF) / ONE)`，对应 Rust `onepole_step`。 -/
def onePoleStep (k x y : Int) : Int :=
  clip ((k * x + (ONE - k) * y + HALF) / ONE)

theorem onePoleStep_bounds (k x y : Int) : absLe (onePoleStep k x y) ONE :=
  clip_bounds _

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem onePoleStep_fits_i32 (k x y : Int) :
    -(2 ^ 31 : Int) ≤ onePoleStep k x y ∧
      onePoleStep k x y ≤ (2 ^ 31 : Int) - 1 := by
  have h := onePoleStep_bounds k x y
  unfold absLe at h
  unfold ONE at h
  omega

/-- `0 ≤ k ≤ ONE`、`x` 与 `y` 在 `[-ONE, ONE]` 时，凸组合累加器
`k*x + (ONE - k)*y` 的绝对值不超过 `ONE^2`。 -/
theorem onePoleAcc_absLe {k x y : Int}
    (hk0 : 0 ≤ k) (hk1 : k ≤ ONE) (hx : absLe x ONE) (hy : absLe y ONE) :
    absLe (k * x + (ONE - k) * y) (ONE * ONE) := by
  have hk0' : 0 ≤ ONE - k := by omega
  have hpos : (0 : Int) ≤ ONE := by unfold ONE; decide
  have hsum : k + (ONE - k) = ONE := by omega
  unfold absLe at hx hy ⊢
  constructor
  · have h1 : k * (-ONE) ≤ k * x := Int.mul_le_mul_of_nonneg_left hx.1 hk0
    have h2 : (ONE - k) * (-ONE) ≤ (ONE - k) * y :=
      Int.mul_le_mul_of_nonneg_left hy.1 hk0'
    have h3 : k * (-ONE) + (ONE - k) * (-ONE) = -(ONE * ONE) := by
      rw [← Int.add_mul, hsum, Int.mul_neg]
    omega
  · have h1 : k * x ≤ k * ONE := Int.mul_le_mul_of_nonneg_left hx.2 hk0
    have h2 : (ONE - k) * y ≤ (ONE - k) * ONE :=
      Int.mul_le_mul_of_nonneg_left hy.2 hk0'
    have h3 : k * ONE + (ONE - k) * ONE = ONE * ONE := by
      rw [← Int.add_mul, hsum]
    omega

/-- 任意满足 `|acc| ≤ ONE^2` 的累加器加上四舍五入偏移后仍落在 `i64` 范围内
（`2^60 + 2^29 < 2^63`）。 -/
theorem onePoleAcc_add_half_fits_i64 (acc : Int)
    (h : absLe acc (ONE * ONE)) :
    -(2 ^ 63 : Int) ≤ acc + HALF ∧ acc + HALF ≤ (2 ^ 63 : Int) - 1 := by
  unfold absLe at h
  have hmax : (ONE * ONE : Int) + HALF ≤ 2 ^ 63 - 1 := by
    unfold ONE HALF
    decide
  have hhalf : (0 : Int) ≤ HALF := by
    unfold HALF
    decide
  omega

/-- Rust `onepole_step` 的纯函数模型：给定系数 `k`、旧状态 `y` 与输入 `x`，
返回 `(输出, 新状态)`；状态直接取新的输出。 -/
def onePolePush (k : Int) (y : Int) (x : Int) : Int × Int :=
  let y' := onePoleStep k x y
  (y', y')

/-- 每一步的输出都因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem onePolePush_out_absLe (k y x : Int) :
    absLe (onePolePush k y x).1 ONE := by
  unfold onePolePush
  exact onePoleStep_bounds k x y

/-- 每一步之后的状态都因削波落在 `[-ONE, ONE]`（无需系数或初态假设）。 -/
theorem onePolePush_state_absLe (k y x : Int) :
    absLe (onePolePush k y x).2 ONE := by
  unfold onePolePush
  exact onePoleStep_bounds k x y

/-- `(ONE * a + HALF) / ONE = a`（`Int` 整除向下取整）。 -/
theorem one_mul_add_half_div (a : Int) : (ONE * a + HALF) / ONE = a := by
  rw [Int.mul_comm ONE a]
  unfold HALF ONE
  rw [Int.add_comm]
  rw [Int.add_mul_ediv_right 536870912 a (by decide : (1073741824 : Int) ≠ 0)]
  rw [show (536870912 : Int) / 1073741824 = 0 by decide]
  rw [Int.zero_add]

/-- `k = ONE` 时在值域内是恒等：`y = x`（与旧状态无关）。 -/
theorem onePoleStep_one {x : Int} (hx : absLe x ONE) (y : Int) :
    onePoleStep ONE x y = x := by
  unfold onePoleStep
  have hz : (ONE - ONE) * y = 0 := by
    rw [Int.sub_self, Int.zero_mul]
  rw [hz, Int.add_zero]
  rw [one_mul_add_half_div]
  exact clip_eq_self_of_absLe hx

/-- `k = 0` 时在值域内保持上一输出：`y' = y`（与输入无关）。 -/
theorem onePoleStep_zero {y : Int} (hy : absLe y ONE) (x : Int) :
    onePoleStep 0 x y = y := by
  unfold onePoleStep
  have hz : 0 * x = 0 := Int.zero_mul x
  have hsub : ONE - 0 = ONE := by rw [Int.sub_zero]
  rw [hz, hsub, Int.zero_add]
  rw [one_mul_add_half_div]
  exact clip_eq_self_of_absLe hy

/-- `k = ONE`：值域内输入从任意旧状态出发都得到 `(x, x)`。 -/
theorem onePolePush_identity (y x : Int) (hx : absLe x ONE) :
    onePolePush ONE y x = (x, x) := by
  unfold onePolePush
  rw [onePoleStep_one hx y]

/-- `k = 0`：值域内旧状态从任意输入出发都保持 `(y, y)`。 -/
theorem onePolePush_zero (y x : Int) (hy : absLe y ONE) :
    onePolePush 0 y x = (y, y) := by
  unfold onePolePush
  rw [onePoleStep_zero hy x]

/-- 全零输入与零状态保持静音（对任意系数成立）。 -/
theorem onePolePush_silence (k : Int) :
    onePolePush k 0 0 = (0, 0) := by
  unfold onePolePush onePoleStep
  have hz : k * 0 + (ONE - k) * 0 = 0 := by
    rw [Int.mul_zero, Int.mul_zero, Int.add_zero]
  rw [hz, Int.zero_add]
  have hdiv : HALF / ONE = 0 := by unfold HALF ONE; decide
  rw [hdiv]
  decide

/-- `x = y`（在值域内）是不动点：`y' = y`（对任意系数 `k` 成立，权重和为 `ONE`）。 -/
theorem onePoleStep_fixed (k c : Int) (hc : absLe c ONE) :
    onePoleStep k c c = c := by
  unfold onePoleStep
  have hsum : k + (ONE - k) = ONE := by omega
  have hacc : k * c + (ONE - k) * c = ONE * c := by
    rw [← Int.add_mul, hsum]
  rw [hacc, one_mul_add_half_div]
  exact clip_eq_self_of_absLe hc

/-- `x = y`（在值域内）是不动点：单步输出与状态都不变。 -/
theorem onePolePush_fixed (k c : Int) (hc : absLe c ONE) :
    onePolePush k c c = (c, c) := by
  unfold onePolePush
  rw [onePoleStep_fixed k c hc]

/-- 按顺序处理整个输入流，线程化状态；对应跨块连续调用 `process_block`。 -/
def onePoleRun (k : Int) (xs : List Int) (y : Int) : List Int × Int :=
  match xs with
  | [] => ([], y)
  | x :: rest =>
    let step := onePolePush k y x
    let tail := onePoleRun k rest step.2
    (step.1 :: tail.1, tail.2)

/-- 空输入不产生输出，也不改变状态。 -/
theorem onePoleRun_nil (k y : Int) :
    onePoleRun k [] y = ([], y) := rfl

/-- 单步展开 `onePoleRun`。 -/
theorem onePoleRun_cons (k x : Int) (rest : List Int) (y : Int) :
    onePoleRun k (x :: rest) y =
      let step := onePolePush k y x
      let tail := onePoleRun k rest step.2
      (step.1 :: tail.1, tail.2) := rfl

/-- 处理 `xs` 后的输出个数恰好等于输入个数（含空输入）。 -/
theorem onePoleRun_outputs_length (k : Int) (xs : List Int) :
    ∀ y : Int, (onePoleRun k xs y).1.length = xs.length := by
  induction xs with
  | nil =>
    intro y
    rfl
  | cons x rest ih =>
    intro y
    unfold onePoleRun
    simp only [List.length_cons]
    rw [ih (onePolePush k y x).2]

/-- 处理任意输入流后的所有输出样本都在 `[-ONE, ONE]`。 -/
theorem onePoleRun_outputs_bounded (k : Int) (xs : List Int) :
    ∀ y : Int, ∀ out ∈ (onePoleRun k xs y).1, absLe out ONE := by
  induction xs with
  | nil =>
    intro y out hout
    rw [onePoleRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro y out hout
    unfold onePoleRun at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact onePolePush_out_absLe k y x
    | inr h =>
      exact ih (onePolePush k y x).2 out h

/-- 初态在 `[-ONE, ONE]` 时，处理任意输入流后的最终状态仍在 `[-ONE, ONE]`。 -/
theorem onePoleRun_state_bounded (k : Int) (xs : List Int) :
    ∀ y : Int, absLe y ONE → absLe (onePoleRun k xs y).2 ONE := by
  induction xs with
  | nil =>
    intro y hy
    exact hy
  | cons x rest ih =>
    intro y hy
    unfold onePoleRun
    dsimp only
    exact ih (onePolePush k y x).2
      (onePolePush_state_absLe k y x)

/-- 分块处理可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终状态再处理 `ys`。 -/
theorem onePoleRun_append (k : Int) (xs ys : List Int) (y : Int) :
    onePoleRun k (xs ++ ys) y =
      let first := onePoleRun k xs y
      let second := onePoleRun k ys first.2
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing y with
  | nil =>
    simp only [List.nil_append, onePoleRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, onePoleRun_cons]
    rw [onePoleRun_cons]
    have hrec := ih (onePolePush k y x).2
    simp only
    rw [hrec]
    rw [List.cons_append]

/-- 输入都在 `[-ONE, ONE]` 时，`k = ONE` 流式处理输出恒等于输入。 -/
theorem onePoleRun_identity (xs : List Int) :
    ∀ (y : Int), (∀ x ∈ xs, absLe x ONE) → (onePoleRun ONE xs y).1 = xs := by
  induction xs with
  | nil => intro y _; rfl
  | cons x rest ih =>
    intro y hxs
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [onePoleRun_cons, onePolePush_identity y x hx]
    dsimp only
    rw [ih x hrest]

/-- 旧状态在 `[-ONE, ONE]` 时，`k = 0` 对任意输入流保持该状态并输出常值。 -/
theorem onePoleRun_zero (xs : List Int) (y : Int) (hy : absLe y ONE) :
    onePoleRun 0 xs y = (List.replicate xs.length y, y) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [onePoleRun_cons, onePolePush_zero y x hy]
    dsimp only
    rw [ih]
    simp only [List.length_cons, List.replicate_succ]

/-- 任意系数下，长为 `n` 的零输入流从零状态得到的仍是全零输出与零状态。 -/
theorem onePoleRun_silence (k : Int) (n : Nat) :
    onePoleRun k (List.replicate n 0) 0 = (List.replicate n 0, 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, onePoleRun_cons, onePolePush_silence]
    simp only [ih]

/-- 常值 `c` 从状态 `c` 出发是不动点：任意长为 `n` 的常值流输出不变。 -/
theorem onePoleRun_const (k c : Int) (hc : absLe c ONE) (n : Nat) :
    onePoleRun k (List.replicate n c) c = (List.replicate n c, c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, onePoleRun_cons, onePolePush_fixed k c hc]
    simp only [ih]

end GraphOnePole

end Yue