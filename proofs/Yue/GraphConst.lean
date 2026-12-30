import Yue.Fixed
import Yue.Acc

/-!
图执行器 `Op::Const` 节点的整数模型。

`constRun c n` 是零输入内部常量源节点连续输出 `n` 个样本的流（每样本恒为
`c`，`c ∈ [-ONE, ONE]`）；对应 Rust `Executor::process_block` 中 `Op::Const`
分支跨块连续输出同一常量（节点无状态）。

覆盖：
1. 长度与结构：输出个数等于请求样本数；空流为空、非空流为 `c :: constRun c (n-1)`；
   输出流等于 `n` 个 `c` 的重复；非零长度时非空。
2. 数值安全与有界：输出恒为 `c`；`|c| ≤ ONE` 时所有输出在 `[-ONE, ONE]` 与
   `i32` 范围。
3. 流式/代数：逐块可拼接（`constRun_append`）、映射 `f` 得到 `f c` 的常值流；
   `c = 0`/`ONE`/`-ONE` 的特例。
-/

namespace Yue

section GraphConst

/-- 常量源输出流：长度为 `n`、个样本都是 `c`。 -/
def constRun (c : Int) : Nat → List Int
  | 0 => []
  | n + 1 => c :: constRun c n

/-- 零长度常值流为空。 -/
theorem constRun_zero (c : Int) : constRun c 0 = [] := rfl

/-- 单步展开常值流。 -/
theorem constRun_succ (c : Int) (n : Nat) :
    constRun c (n + 1) = c :: constRun c n := rfl

/-- 输出个数恰好等于请求长度。 -/
theorem constRun_length (c : Int) (n : Nat) :
    (constRun c n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [constRun_succ]
    simp only [List.length_cons, ih]

/-- 输出流中的所有样本都等于常量 `c`。 -/
theorem constRun_all_eq (c : Int) (n : Nat) :
    ∀ out ∈ constRun c n, out = c := by
  induction n with
  | zero =>
    intro out hout
    rw [constRun_zero] at hout
    simp at hout
  | succ n ih =>
    intro out hout
    rw [constRun_succ] at hout
    simp only [List.mem_cons] at hout
    cases hout with
    | inl h => exact h
    | inr h => exact ih out h

/-- 常值流等于 `n` 个 `c` 的重复列表。 -/
theorem constRun_eq_replicate (c : Int) (n : Nat) :
    constRun c n = List.replicate n c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [constRun_succ, ih, List.replicate_succ]

/-- `|c| ≤ ONE` 时常值流的所有输出都在 `[-ONE, ONE]`。 -/
theorem constRun_bounds {c : Int} (hc : absLe c ONE) (n : Nat) :
    ∀ out ∈ constRun c n, absLe out ONE := by
  intro out hout
  rw [constRun_all_eq c n out hout]
  exact hc

/-- `|c| ≤ ONE` 时常值流的所有输出都在 `i32` 范围内。 -/
theorem constRun_fits_i32 {c : Int} (hc : absLe c ONE) (n : Nat) :
    ∀ out ∈ constRun c n,
      -(2 ^ 31 : Int) ≤ out ∧ out ≤ (2 ^ 31 : Int) - 1 := by
  intro out hout
  have h := constRun_bounds hc n out hout
  unfold absLe at h
  unfold ONE at h
  omega

/-- 逐块可拼接：`constRun c (m + n) = constRun c m ++ constRun c n`。 -/
theorem constRun_append (c : Int) (m n : Nat) :
    constRun c (m + n) = constRun c m ++ constRun c n := by
  induction m with
  | zero => simp only [Nat.zero_add, constRun_zero, List.nil_append]
  | succ m ih =>
    rw [Nat.succ_add, constRun_succ, constRun_succ, ih, List.cons_append]

/-- `c = 0` 时是长度为 `n` 的全零流。 -/
theorem constRun_zero_value (n : Nat) :
    constRun 0 n = List.replicate n 0 :=
  constRun_eq_replicate 0 n

/-- `c = ONE` 时是长度为 `n` 的正满幅流。 -/
theorem constRun_one (n : Nat) :
    constRun ONE n = List.replicate n ONE :=
  constRun_eq_replicate ONE n

/-- `c = -ONE` 时是长度为 `n` 的负满幅流。 -/
theorem constRun_neg_one (n : Nat) :
    constRun (-ONE) n = List.replicate n (-ONE) :=
  constRun_eq_replicate (-ONE) n

/-- 常值流逐样本映射 `f` 得到 `n` 个 `f c` 的常值流。 -/
theorem constRun_map (c : Int) (n : Nat) (f : Int → Int) :
    (constRun c n).map f = constRun (f c) n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [constRun_succ, List.map_cons, constRun_succ, ih]

/-- 长度为 1 的常值流是单元素列表 `[c]`。 -/
theorem constRun_one_sample (c : Int) : constRun c 1 = [c] := rfl

/-- 请求长度为正时常值流非空。 -/
theorem constRun_nonempty {c : Int} {n : Nat} (h : 0 < n) :
    constRun c n ≠ [] := by
  intro heq
  have hlen := constRun_length c n
  rw [heq] at hlen
  simp at hlen
  omega

end GraphConst

end Yue
