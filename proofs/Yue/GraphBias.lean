import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Bias` 节点的整数模型。

`biasAdd b x` 对应 Rust `bias_step`：单输入直流偏置（bias / DC offset）
`y = sat(x + b)`（`b ∈ [-ONE, ONE]`，饱和加法）；`biasRun` 对输入流逐样本应用并
收集输出（对应跨块连续调用 `process_block`，节点无状态）。

覆盖：
1. 数值安全与有界：对任意 `b`/`x` 输出恒在 `[-ONE, ONE]` 与 `i32` 范围。
2. 语义：`b = 0` 在值域内恒等；零输入输出 `b`；和不越界时等于 `x + b`；
   `x + b ≥ ONE` 饱和到 `ONE`、`x + b ≤ -ONE` 饱和到 `-ONE`；`b = ONE` 对非负
   输入饱和到 `ONE`、`b = -ONE` 对非正输入饱和到 `-ONE`；两个满幅端点精确结果；
   偏置与样本可交换 `biasAdd b x = biasAdd x b`；对样本与偏置分别单调不降。
3. 流式：输出个数等于输入个数、任意输出有界、逐块可拼接（`biasRun_append`）、
   `b = 0` 值域内恒等、零输入流输出全 `b`、常值流输出常值 `biasAdd b c`。
-/

namespace Yue

section GraphBias

/-- 直流偏置：`satAdd x b = clip (x + b)`；对应 Rust `bias_step`。 -/
def biasAdd (b x : Int) : Int :=
  satAdd x b

/-- 对任意偏置与输入，输出恒在 `[-ONE, ONE]`。 -/
theorem biasAdd_bounds (b x : Int) : absLe (biasAdd b x) ONE :=
  satAdd_bounds x b

/-- 输出一定落在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem biasAdd_fits_i32 (b x : Int) :
    -(2 ^ 31 : Int) ≤ biasAdd b x ∧
      biasAdd b x ≤ (2 ^ 31 : Int) - 1 := by
  have h := biasAdd_bounds b x
  unfold absLe at h
  unfold ONE at h
  omega

/-- `b = 0` 时值域内直通：`biasAdd 0 x = x`。 -/
theorem biasAdd_zero_bias {x : Int} (hx : absLe x ONE) : biasAdd 0 x = x := by
  unfold biasAdd
  exact satAdd_zero_of_absLe hx

/-- 零输入输出偏置本身：`biasAdd b 0 = b`（`|b| ≤ ONE`）。 -/
theorem biasAdd_zero_input {b : Int} (hb : absLe b ONE) : biasAdd b 0 = b := by
  unfold biasAdd
  rw [satAdd_comm 0 b]
  exact satAdd_zero_of_absLe hb

/-- 和不越出值域时 `biasAdd` 等于普通加法。 -/
theorem biasAdd_eq_sum_of_absLe {b x : Int} (h : absLe (x + b) ONE) :
    biasAdd b x = x + b := by
  unfold biasAdd satAdd
  exact clip_eq_self_of_absLe h

/-- 和达到上满幅时饱和到 `ONE`。 -/
theorem biasAdd_eq_one_of_ge {b x : Int} (h : ONE ≤ x + b) :
    biasAdd b x = ONE := by
  unfold biasAdd
  exact satAdd_eq_one_of_ge h

/-- 和达到下满幅时饱和到 `-ONE`。 -/
theorem biasAdd_eq_neg_one_of_le {b x : Int} (h : x + b ≤ -ONE) :
    biasAdd b x = -ONE := by
  unfold biasAdd
  exact satAdd_eq_neg_one_of_le h

/-- 两个正满幅相加仍为正满幅。 -/
theorem biasAdd_one_one : biasAdd ONE ONE = ONE :=
  satAdd_max_max

/-- 两个负满幅相加仍为负满幅。 -/
theorem biasAdd_neg_one_neg_one : biasAdd (-ONE) (-ONE) = -ONE :=
  satAdd_min_min

/-- 偏置 `ONE` 把输入 `-ONE` 推到 0：`biasAdd ONE (-ONE) = 0`。 -/
theorem biasAdd_one_neg_one : biasAdd ONE (-ONE) = 0 :=
  satAdd_min_max

/-- 偏置 `-ONE` 把输入 `ONE` 推到 0：`biasAdd (-ONE) ONE = 0`。 -/
theorem biasAdd_neg_one_one : biasAdd (-ONE) ONE = 0 := by
  unfold biasAdd
  rw [satAdd_comm ONE (-ONE)]
  exact satAdd_min_max

/-- 偏置与样本可交换：`biasAdd b x = biasAdd x b`。 -/
theorem biasAdd_comm_offset (b x : Int) : biasAdd b x = biasAdd x b := by
  unfold biasAdd
  exact satAdd_comm x b

/-- 硬削波单调不降。 -/
theorem clip_monotone {x y : Int} (h : x ≤ y) : clip x ≤ clip y := by
  unfold clip
  have hpos : (0 : Int) < ONE := one_pos
  by_cases hx1 : x < -ONE
  · rw [ite_eq_left hx1]
    by_cases hy1 : y < -ONE
    · rw [ite_eq_left hy1]
      decide
    · have hy_ge : -ONE ≤ y := (by omega)
      rw [ite_eq_right hy1]
      by_cases hy2 : y > ONE
      · rw [ite_eq_left hy2]
        omega
      · rw [ite_eq_right hy2]
        exact hy_ge
  · have hx_ge : -ONE ≤ x := (by omega)
    rw [ite_eq_right hx1]
    by_cases hx2 : x > ONE
    · rw [ite_eq_left hx2]
      have hy1 : ¬ y < -ONE := by omega
      have hy2 : y > ONE := by omega
      rw [ite_eq_right hy1, ite_eq_left hy2]
      decide
    · have hx_le : x ≤ ONE := (by omega)
      rw [ite_eq_right hx2]
      by_cases hy1 : y < -ONE
      · have hy_lt : y < -ONE := hy1
        omega
      · have hy_ge : -ONE ≤ y := (by omega)
        rw [ite_eq_right hy1]
        by_cases hy2 : y > ONE
        · rw [ite_eq_left hy2]
          omega
        · rw [ite_eq_right hy2]
          exact h

/-- 对样本单调不降：`x ≤ y → biasAdd b x ≤ biasAdd b y`。 -/
theorem biasAdd_mono_x {b x y : Int} (h : x ≤ y) :
    biasAdd b x ≤ biasAdd b y := by
  unfold biasAdd satAdd
  apply clip_monotone
  omega

/-- 对偏置单调不降：`b1 ≤ b2 → biasAdd b1 x ≤ biasAdd b2 x`。 -/
theorem biasAdd_mono_b {b1 b2 x : Int} (h : b1 ≤ b2) :
    biasAdd b1 x ≤ biasAdd b2 x := by
  unfold biasAdd satAdd
  apply clip_monotone
  omega

/-- 偏置 `ONE` 把任意非负输入推到正满幅。 -/
theorem biasAdd_one_saturates_nonneg {x : Int} (hx : 0 ≤ x) :
    biasAdd ONE x = ONE := by
  unfold biasAdd
  exact satAdd_eq_one_of_ge (by omega)

/-- 偏置 `-ONE` 把任意非正输入推到负满幅。 -/
theorem biasAdd_neg_one_saturates_nonpos {x : Int} (hx : x ≤ 0) :
    biasAdd (-ONE) x = -ONE := by
  unfold biasAdd
  exact satAdd_eq_neg_one_of_le (by omega)

/-- 逐样本应用 `biasAdd` 得到输出流。 -/
def biasRun (b : Int) (xs : List Int) : List Int :=
  match xs with
  | [] => []
  | x :: rest => biasAdd b x :: biasRun b rest

/-- 空输入不产生输出。 -/
theorem biasRun_nil (b : Int) : biasRun b [] = [] := rfl

/-- 单步展开 `biasRun`。 -/
theorem biasRun_cons (b x : Int) (rest : List Int) :
    biasRun b (x :: rest) = biasAdd b x :: biasRun b rest := rfl

/-- 输出个数恰好等于输入个数。 -/
theorem biasRun_outputs_length (b : Int) (xs : List Int) :
    (biasRun b xs).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    rw [biasRun_cons]
    simp only [List.length_cons, ih]

/-- 任意偏置与输入流的所有输出都在 `[-ONE, ONE]`。 -/
theorem biasRun_outputs_bounded (b : Int) (xs : List Int) :
    ∀ out ∈ biasRun b xs, absLe out ONE := by
  induction xs with
  | nil =>
    intro out hout
    rw [biasRun_nil] at hout
    simp at hout
  | cons x rest ih =>
    intro out hout
    rw [biasRun_cons] at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h =>
      rw [h]
      exact biasAdd_bounds b x
    | inr h =>
      exact ih out h

/-- 逐块可拼接：`biasRun b (xs ++ ys) = biasRun b xs ++ biasRun b ys`。 -/
theorem biasRun_append (b : Int) (xs ys : List Int) :
    biasRun b (xs ++ ys) = biasRun b xs ++ biasRun b ys := by
  induction xs with
  | nil =>
    simp only [List.nil_append, biasRun_nil, List.nil_append]
  | cons x rest ih =>
    rw [List.cons_append, biasRun_cons, biasRun_cons, ih, List.cons_append]

/-- `b = 0`：值域内输入流的输出恒等于输入。 -/
theorem biasRun_zero_bias (xs : List Int)
    (hxs : ∀ x ∈ xs, absLe x ONE) : biasRun 0 xs = xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    have hx : absLe x ONE := hxs x (by simp)
    have hrest : ∀ z ∈ rest, absLe z ONE := fun z hz => hxs z (by simp [hz])
    rw [biasRun_cons, biasAdd_zero_bias hx, ih hrest]

/-- 零输入流输出长度相同的全 `b` 流（`|b| ≤ ONE`）。 -/
theorem biasRun_zero_input {b : Int} (hb : absLe b ONE) (n : Nat) :
    biasRun b (List.replicate n 0) = List.replicate n b := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, biasRun_cons, biasAdd_zero_input hb, ih, List.replicate_succ]

/-- 常值输入流输出常值 `biasAdd b c`。 -/
theorem biasRun_const (b : Int) (n : Nat) (c : Int) :
    biasRun b (List.replicate n c) = List.replicate n (biasAdd b c) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, biasRun_cons, ih, List.replicate_succ]

end GraphBias

end Yue
