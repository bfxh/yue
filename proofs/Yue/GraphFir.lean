import Yue.ResampleFir

/-!
图执行器 `Op::Fir` 节点的整数流式滤波模型。

`graphFirPush taps hist x` 对应 Rust `fir_step`：把当前样本 `x` 放在最前，
与 Q31 抽头 `taps` 做点积，经 `firOut` 四舍五入右移与削波；历史更新为
`(x :: hist).take hist.length`（Rust 用环形缓冲区实现同一逻辑顺序）。

覆盖：
1. 数值安全：合法抽头/历史/样本下，点积与加四舍五入偏移不溢出 `i128`，
   输出落在 `[-ONE, ONE]` 与 `i32` 范围；
2. 状态机：输出个数等于输入个数，历史长度保持不变，逐块处理可拼接
   （`graphFirRun_append`），空输入不改变历史，单抽头与直流不动点。
-/

namespace Yue

section GraphFir

/-- 把一次有界性证明从界 `B` 放宽到界 `C`。 -/
theorem allBounded_mono (xs : List Int) {B C : Nat} (hBC : B ≤ C)
    (h : AllBounded B xs) : AllBounded C xs := by
  induction xs with
  | nil => trivial
  | cons x rest ih =>
    exact ⟨Nat.le_trans h.1 hBC, ih h.2⟩

/-- Rust `fir_step` 的纯函数模型：返回 `(输出, 新历史)`，历史按“最新在前”排列。 -/
def graphFirPush (taps hist : List Int) (x : Int) : Int × List Int :=
  let samples := x :: hist
  (firOut (dot samples taps), samples.take hist.length)

/-- 按顺序处理整个输入流，线程化历史状态；对应跨块连续调用 `process_block`。 -/
def graphFirRun (taps : List Int) (hist : List Int) (xs : List Int) :
    List Int × List Int :=
  match xs with
  | [] => ([], hist)
  | x :: rest =>
    let step := graphFirPush taps hist x
    let tail := graphFirRun taps step.2 rest
    (step.1 :: tail.1, tail.2)

/-- 单步展开 `graphFirRun`（用于避免 `unfold` 卡在 `match` 上）。 -/
theorem graphFirRun_cons (taps hist : List Int) (x : Int) (rest : List Int) :
    graphFirRun taps hist (x :: rest) =
      let step := graphFirPush taps hist x
      let tail := graphFirRun taps step.2 rest
      (step.1 :: tail.1, tail.2) := rfl

/-- 空输入不产生输出，也不改变历史。 -/
theorem graphFirRun_nil (taps hist : List Int) :
    graphFirRun taps hist [] = ([], hist) := rfl

/-- 每次推入后历史长度保持不变（无论抽头向量是否合法）。 -/
theorem graphFirPush_state_length (taps hist : List Int) (x : Int) :
    (graphFirPush taps hist x).2.length = hist.length := by
  unfold graphFirPush
  simp only
  have hle : hist.length ≤ (x :: hist).length := Nat.le_succ _
  rw [List.length_take, Nat.min_eq_left hle]

/-- 合法 257 抽头 Q31 输入下，单次点积的绝对值不超过 `firMaxAbs`。 -/
theorem graphFirPush_dot_natAbs_le (taps hist : List Int) (x : Int)
    (hlen : hist.length + 1 = taps.length)
    (hlen_le : taps.length ≤ 257)
    (hx : x.natAbs ≤ ONE.natAbs)
    (hhist : AllBounded ONE.natAbs hist)
    (htaps : AllBounded ONE.natAbs taps) :
    (dot (x :: hist) taps).natAbs ≤ firMaxAbs := by
  have hxs : AllBounded ONE.natAbs (x :: hist) := ⟨hx, hhist⟩
  have htap : AllBounded i32AbsBound taps :=
    allBounded_mono taps (by unfold ONE i32AbsBound; decide) htaps
  exact firAcc_bounded (x :: hist) taps (by simpa using hlen) hlen_le hxs htap

/-- 点积一定落在 Rust `i128` 范围内。 -/
theorem graphFirPush_dot_fits_i128 (taps hist : List Int) (x : Int)
    (hlen : hist.length + 1 = taps.length)
    (hlen_le : taps.length ≤ 257)
    (hx : x.natAbs ≤ ONE.natAbs)
    (hhist : AllBounded ONE.natAbs hist)
    (htaps : AllBounded ONE.natAbs taps) :
    -(2 ^ 127 : Int) ≤ dot (x :: hist) taps ∧
      dot (x :: hist) taps ≤ (2 ^ 127 : Int) - 1 :=
  firAcc_fits_i128 _ (graphFirPush_dot_natAbs_le taps hist x hlen hlen_le hx hhist htaps)

/-- 加四舍五入偏移 `HALF` 后仍不溢出 `i128`。 -/
theorem graphFirPush_sum_fits_i128 (taps hist : List Int) (x : Int)
    (hlen : hist.length + 1 = taps.length)
    (hlen_le : taps.length ≤ 257)
    (hx : x.natAbs ≤ ONE.natAbs)
    (hhist : AllBounded ONE.natAbs hist)
    (htaps : AllBounded ONE.natAbs taps) :
    -(2 ^ 127 : Int) ≤ dot (x :: hist) taps + HALF ∧
      dot (x :: hist) taps + HALF ≤ (2 ^ 127 : Int) - 1 :=
  firAcc_add_half_fits_i128 _
    (graphFirPush_dot_natAbs_le taps hist x hlen hlen_le hx hhist htaps)

/-- 任意输入（即使不满足抽头界）经过输出削波后都在 `[-ONE, ONE]`。 -/
theorem graphFirPush_out_absLe (taps hist : List Int) (x : Int) :
    absLe (graphFirPush taps hist x).1 ONE := by
  unfold graphFirPush
  exact firOut_bounds _

/-- 输出一定落在 `i32` 范围内。 -/
theorem graphFirPush_out_fits_i32 (taps hist : List Int) (x : Int) :
    -(2 ^ 31 : Int) ≤ (graphFirPush taps hist x).1 ∧
      (graphFirPush taps hist x).1 ≤ (2 ^ 31 : Int) - 1 := by
  unfold graphFirPush
  exact firOut_fits_i32 _

/-- 单抽头 `[ONE]` 是恒等滤波且历史恒为空。 -/
theorem graphFirPush_one_tap (x : Int) (hx : absLe x ONE) :
    graphFirPush [ONE] [] x = (x, []) := by
  unfold graphFirPush
  have hdot : dot [x] [ONE] = dot (List.replicate 1 x) [ONE] := rfl
  have hout : firOut (dot [x] [ONE]) = x := by
    rw [hdot]
    exact firOut_dc_gain x hx [ONE] (by simp [sumList])
  dsimp only [graphFirPush]
  rw [hout]
  rfl

/-- `List.take n (x :: replicate n x) = replicate n x`。 -/
theorem take_cons_replicate (x : Int) : ∀ n : Nat,
    List.take n (x :: List.replicate n x) = List.replicate n x
  | 0 => rfl
  | n + 1 => by
    simp only [List.replicate_succ, List.take_succ_cons]
    rw [take_cons_replicate x n]

/-- 直流不动点：历史全为 `x`、抽头和为 `ONE` 时，推入 `x` 输出仍为 `x` 且历史不变。 -/
theorem graphFirPush_dc_fixed (taps hist : List Int) (x : Int)
    (hx : absLe x ONE) (hlen : hist.length + 1 = taps.length)
    (hhist : hist = List.replicate hist.length x)
    (hsum : sumList taps = ONE) :
    graphFirPush taps hist x = (x, hist) := by
  unfold graphFirPush
  dsimp only [graphFirPush]
  have hxs : x :: hist = List.replicate taps.length x := by
    calc
      x :: hist = x :: List.replicate hist.length x :=
        congrArg (fun l => x :: l) hhist
      _ = List.replicate (hist.length + 1) x := by rw [List.replicate_succ]
      _ = List.replicate taps.length x := by rw [hlen]
  have hout : firOut (dot (x :: hist) taps) = x := by
    rw [hxs]
    exact firOut_dc_gain x hx taps hsum
  have htake : List.take hist.length (x :: hist) = hist := by
    calc
      List.take hist.length (x :: hist)
          = List.take hist.length (x :: List.replicate hist.length x) :=
            congrArg (fun l => List.take hist.length (x :: l)) hhist
      _ = List.replicate hist.length x := take_cons_replicate x hist.length
      _ = hist := hhist.symm
  rw [hout, htake]

/-- 处理 `xs` 后的输出个数恰好等于输入个数（含空输入）。 -/
theorem graphFirRun_outputs_length (taps : List Int) (xs : List Int) :
    ∀ hist : List Int, (graphFirRun taps hist xs).1.length = xs.length := by
  induction xs with
  | nil =>
    intro hist
    rfl
  | cons x rest ih =>
    intro hist
    unfold graphFirRun
    simp only [List.length_cons]
    rw [ih (graphFirPush taps hist x).2]

/-- 处理任意输入流后历史长度保持不变。 -/
theorem graphFirRun_state_length (taps : List Int) (xs : List Int) :
    ∀ hist : List Int, (graphFirRun taps hist xs).2.length = hist.length := by
  induction xs with
  | nil =>
    intro hist
    rfl
  | cons x rest ih =>
    intro hist
    unfold graphFirRun
    rw [ih (graphFirPush taps hist x).2, graphFirPush_state_length]

/-- 所有输出样本都在 `[-ONE, ONE]`。 -/
theorem graphFirRun_outputs_bounded (taps hist xs : List Int) :
    ∀ y ∈ (graphFirRun taps hist xs).1, absLe y ONE := by
  induction xs generalizing hist with
  | nil =>
    intro y hy
    rw [graphFirRun_nil] at hy
    simp at hy
  | cons x rest ih =>
    intro y hy
    unfold graphFirRun at hy
    simp only [List.mem_cons] at hy
    cases hy with
    | inl h =>
      rw [h]
      exact graphFirPush_out_absLe taps hist x
    | inr h =>
      exact ih (graphFirPush taps hist x).2 y h

/-- 分块处理可拼接：`xs ++ ys` 等价于先处理 `xs`、携带最终历史再处理 `ys`。 -/
theorem graphFirRun_append (taps hist xs ys : List Int) :
    graphFirRun taps hist (xs ++ ys) =
      let first := graphFirRun taps hist xs
      let second := graphFirRun taps first.2 ys
      (first.1 ++ second.1, second.2) := by
  induction xs generalizing hist with
  | nil =>
    simp only [List.nil_append, graphFirRun_nil]
  | cons x rest ih =>
    rw [List.cons_append, graphFirRun_cons]
    rw [graphFirRun_cons]
    have hrec := ih (graphFirPush taps hist x).2
    simp only
    rw [hrec]
    rw [List.cons_append]

end GraphFir

end Yue