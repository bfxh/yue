import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Mul` 节点的整数流式模型。

`mulStep` 对应 Rust `mul_step`：双输入 Q31 乘法（VCA / 环形调制）
`y[n] = sat((a[n] * b[n] + HALF) >> 30)`；`mulRun` 逐样本配对两路输入流
（对应同一节点上按目的块逐样本消费的两条输入边）。

覆盖：
1. 数值安全：`a`/`b` 在 `[-ONE, ONE]` 时乘积绝对值不超过 `ONE^2`，加四舍五入偏移后
   仍在 `i64` 范围内；输出恒在 `[-ONE, ONE]` 与 `i32` 范围（削波后转 `i32`）。
2. 语义：交换律；乘 `ONE` 在值域内恒等、乘 `0` 归零；两边同时取负不变；
   四个边界值（`±ONE` 与 `HALF`）的精确结果；逐样本配对输出有界、等长输入输出个数
   保持、逐块拼接（`mulRun_append`）。
-/

namespace Yue

section GraphMul

/-- 双输入 Q31 乘法单步输出：`clip ((a * b + HALF) / ONE)`，对应 Rust `mul_step`。 -/
def mulStep (a b : Int) : Int :=
  clip ((a * b + HALF) / ONE)

/-- 输出恒在 `[-ONE, ONE]`（对任意输入，无需值域假设）。 -/
theorem mulStep_bounds (a b : Int) : absLe (mulStep a b) ONE :=
  clip_bounds _

/-- 削波后的结果一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem mulStep_fits_i32 (a b : Int) :
    -(2 ^ 31 : Int) ≤ mulStep a b ∧ mulStep a b ≤ (2 ^ 31 : Int) - 1 := by
  have h := mulStep_bounds a b
  unfold absLe at h
  unfold ONE at h
  omega

/-- `a`/`b` 在 `[-ONE, ONE]` 时乘积不超过 `ONE^2`（`mulAcc_absLe` 的上界部分，符号分类）。 -/
theorem mulAcc_le_sq {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    a * b ≤ ONE * ONE := by
  have h0 : (0 : Int) ≤ ONE := by unfold ONE; decide
  have hsq0 : (0 : Int) ≤ ONE * ONE := Int.mul_nonneg h0 h0
  unfold absLe at ha hb
  by_cases hsa : 0 ≤ a
  · by_cases hsb : 0 ≤ b
    · exact Int.mul_le_mul ha.2 hb.2 hsb h0
    · have h1 : a * b ≤ a * 0 := Int.mul_le_mul_of_nonneg_left (by omega) hsa
      rw [Int.mul_zero] at h1
      omega
  · have hsa' : a ≤ 0 := by omega
    by_cases hsb : 0 ≤ b
    · have h1 : b * a ≤ b * 0 := Int.mul_le_mul_of_nonneg_left hsa' hsb
      rw [Int.mul_zero] at h1
      rw [Int.mul_comm a b]
      omega
    · have han : 0 ≤ -a := by omega
      have hbn : 0 ≤ -b := by omega
      have han1 : -a ≤ ONE := by omega
      have hbn1 : -b ≤ ONE := by omega
      have h2 : (-a) * (-b) ≤ ONE * ONE := Int.mul_le_mul han1 hbn1 hbn h0
      rw [Int.neg_mul_neg] at h2
      exact h2

/-- `a`/`b` 在 `[-ONE, ONE]` 时乘积的绝对值不超过 `ONE^2`（下界由 `-a` 的上界得到）。 -/
theorem mulAcc_absLe {a b : Int} (ha : absLe a ONE) (hb : absLe b ONE) :
    absLe (a * b) (ONE * ONE) := by
  constructor
  · have hneg : absLe (-a) ONE := by
      unfold absLe at ha ⊢
      omega
    have h := mulAcc_le_sq (a := -a) (b := b) hneg hb
    rw [Int.neg_mul] at h
    omega
  · exact mulAcc_le_sq ha hb

/-- 任意满足 `|acc| ≤ ONE^2` 的累加器加上四舍五入偏移后仍落在 `i64` 范围内
（`2^60 + 2^29 < 2^63`）。 -/
theorem mulAcc_add_half_fits_i64 (acc : Int)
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

/-- `(a * ONE + HALF) / ONE = a`（`Int` 整除向下取整）。 -/
theorem mul_one_add_half_div (a : Int) : (a * ONE + HALF) / ONE = a := by
  unfold HALF ONE
  rw [Int.add_comm]
  rw [Int.add_mul_ediv_right 536870912 a (by decide : (1073741824 : Int) ≠ 0)]
  rw [show (536870912 : Int) / 1073741824 = 0 by decide]
  rw [Int.zero_add]

/-- 乘法交换律：`mulStep a b = mulStep b a`。 -/
theorem mulStep_comm (a b : Int) : mulStep a b = mulStep b a := by
  unfold mulStep
  rw [Int.mul_comm a b]

/-- 左侧乘 `ONE`（`a = ONE`）在值域内是恒等：`mulStep ONE b = b`。 -/
theorem mulStep_one_left {b : Int} (hb : absLe b ONE) : mulStep ONE b = b := by
  unfold mulStep
  rw [Int.mul_comm ONE b, mul_one_add_half_div]
  exact clip_eq_self_of_absLe hb

/-- 右侧乘 `ONE`（`b = ONE`）在值域内是恒等：`mulStep a ONE = a`。 -/
theorem mulStep_one_right {a : Int} (ha : absLe a ONE) : mulStep a ONE = a := by
  unfold mulStep
  rw [mul_one_add_half_div]
  exact clip_eq_self_of_absLe ha

/-- 左侧乘 `0`（`a = 0`）得到静音。 -/
theorem mulStep_zero_left (b : Int) : mulStep 0 b = 0 := by
  unfold mulStep
  have hz : 0 * b = 0 := Int.zero_mul b
  rw [hz, Int.zero_add]
  have hdiv : HALF / ONE = 0 := by unfold HALF ONE; decide
  rw [hdiv]
  decide

/-- 右侧乘 `0`（`b = 0`）得到静音。 -/
theorem mulStep_zero_right (a : Int) : mulStep a 0 = 0 := by
  unfold mulStep
  rw [Int.mul_zero, Int.zero_add]
  have hdiv : HALF / ONE = 0 := by unfold HALF ONE; decide
  rw [hdiv]
  decide

/-- 两边同时取负结果不变：`mulStep (-a) (-b) = mulStep a b`。 -/
theorem mulStep_neg_both (a b : Int) : mulStep (-a) (-b) = mulStep a b := by
  unfold mulStep
  rw [Int.neg_mul_neg]

/-- 满幅乘满幅：`ONE * ONE = ONE`。 -/
theorem mulStep_max_max : mulStep ONE ONE = ONE := by
  unfold mulStep
  decide

/-- 满幅乘负满幅：`ONE * (-ONE) = -ONE`。 -/
theorem mulStep_max_min : mulStep ONE (-ONE) = -ONE := by
  unfold mulStep
  decide

/-- 负满幅乘负满幅：`(-ONE) * (-ONE) = ONE`。 -/
theorem mulStep_min_min : mulStep (-ONE) (-ONE) = ONE := by
  unfold mulStep
  decide

/-- `HALF * HALF = ONE / 4`（`2^29 * 2^29 / 2^30 = 2^28`，四舍五入偏移不改变商）。 -/
theorem mulStep_half_half : mulStep HALF HALF = ONE / 4 := by
  unfold mulStep ONE HALF
  decide

/-- 按样本配对两路输入流：对应 `Op::Mul` 节点在目的块内逐样本消费两条输入边。 -/
def mulRun : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | a :: as, b :: bs => mulStep a b :: mulRun as bs

/-- 左输入为空时不产生输出。 -/
theorem mulRun_nil_left (bs : List Int) : mulRun [] bs = [] := rfl

/-- 右输入为空时不产生输出。 -/
theorem mulRun_nil_right (as : List Int) : mulRun as [] = [] := by
  cases as <;> rfl

/-- 双输入非空时展开一步。 -/
theorem mulRun_cons (a : Int) (as : List Int) (b : Int) (bs : List Int) :
    mulRun (a :: as) (b :: bs) = mulStep a b :: mulRun as bs := rfl

/-- 两路输入等长时，输出个数等于输入个数。 -/
theorem mulRun_length_of_length_eq (as bs : List Int) (h : as.length = bs.length) :
    (mulRun as bs).length = as.length := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at h
  | cons a as ih =>
    cases bs with
    | nil => simp at h
    | cons b bs =>
      simp only [List.length_cons] at h ⊢
      rw [mulRun_cons, List.length_cons, ih bs (by omega)]

/-- 任意两路输入流经乘法配对后的所有输出样本都在 `[-ONE, ONE]`（无需输入值域假设）。 -/
theorem mulRun_outputs_bounded (as bs : List Int) :
    ∀ out ∈ mulRun as bs, absLe out ONE := by
  induction as generalizing bs with
  | nil =>
    intro out h
    rw [mulRun_nil_left] at h
    simp at h
  | cons a as ih =>
    intro out h
    cases bs with
    | nil =>
      rw [mulRun_nil_right] at h
      simp at h
    | cons b bs =>
      rw [mulRun_cons] at h
      simp only [List.mem_cons] at h
      cases h with
      | inl h =>
        rw [h]
        exact mulStep_bounds a b
      | inr h =>
        exact ih bs out h

/-- 首块等长（`as.length = bs.length`）时配对结果可拼接：
`mulRun (as ++ as') (bs ++ bs') = mulRun as bs ++ mulRun as' bs'`。 -/
theorem mulRun_append (as as' bs bs' : List Int)
    (hlen : as.length = bs.length) :
    mulRun (as ++ as') (bs ++ bs') = mulRun as bs ++ mulRun as' bs' := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => simp at hlen
  | cons a as ih =>
    cases bs with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons] at hlen
      have hlt : as.length = bs.length := by omega
      simp only [List.cons_append, mulRun_cons]
      rw [ih bs hlt]

/-- 交换两路输入流不改变输出：`mulRun as bs = mulRun bs as`。 -/
theorem mulRun_comm (as bs : List Int) : mulRun as bs = mulRun bs as := by
  induction as generalizing bs with
  | nil =>
    cases bs with
    | nil => rfl
    | cons b bs => rfl
  | cons a as ih =>
    cases bs with
    | nil => rfl
    | cons b bs =>
      simp only [mulRun_cons]
      rw [mulStep_comm a b, ih bs]

/-- 右路为等长全 `ONE` 且左路样本在 `[-ONE, ONE]` 时，输出等于左路输入。 -/
theorem mulRun_one_right (as : List Int) :
    (∀ a ∈ as, absLe a ONE) → mulRun as (List.replicate as.length ONE) = as := by
  induction as with
  | nil => intro _; rfl
  | cons a as ih =>
    intro h
    have ha : absLe a ONE := h a (by simp)
    have hrest : ∀ z ∈ as, absLe z ONE := fun z hz => h z (by simp [hz])
    simp only [List.length_cons, List.replicate_succ, mulRun_cons, mulStep_one_right ha]
    rw [ih hrest]

/-- 右路为等长全 `0` 时，输出为等长全零（与左路无关）。 -/
theorem mulRun_zero_right (as : List Int) :
    mulRun as (List.replicate as.length 0) = List.replicate as.length 0 := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [List.length_cons, List.replicate_succ, mulRun_cons, mulStep_zero_right]
    rw [ih]

end GraphMul

end Yue