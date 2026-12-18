import Yue.Fixed
import Yue.Resample

/-!
多相 FIR 重采样的数值界与流式调度模型。

覆盖 Rust `yue-resample` 的两类关键性质：
1. 数值安全：抽头数不超过 257、样本在 `[-ONE, ONE]`、Q31 系数在 `i32` 范围内，
   逐抽头乘加不会超出 `i128`；右移、四舍五入与削波后的输出落在 `i32` 范围内，
   且满幅常数信号经过归一化相位后输出不变。
2. 调度：`ready_after` 与 `next_center` 的可输出判据等价，`readyCount` 单调，
   flush 后总输出数等于 `outCount`，分块处理时每块输出数只由累计输入决定。
-/

namespace Yue

section ResampleFir

/-- `i32` 数值的绝对值上界 `2^31`（`i32::MIN` 的绝对值）。 -/
def i32AbsBound : Nat := 2147483648

/-- 单个抽头乘积的绝对值上界：`|sample| ≤ ONE`、`|coeff| ≤ 2^31`。 -/
def firTermBound : Nat := ONE.natAbs * i32AbsBound

/-- 257 个抽头的累加绝对值上界。 -/
def firMaxAbs : Nat := 257 * firTermBound

theorem firMaxAbs_lt_i128 : firMaxAbs < 2 ^ 127 := by decide

theorem firMaxAbs_add_half_le :
    (firMaxAbs : Int) + HALF ≤ (2 ^ 127 : Int) - 1 := by decide

theorem int_natAbs_le_of_absLe {x B : Int} (hB : 0 ≤ B) (h : absLe x B) :
    x.natAbs ≤ B.natAbs := by
  unfold absLe at h
  have hBeq : (B.natAbs : Int) = B := Int.natAbs_of_nonneg hB
  have h1 : -(B.natAbs : Int) ≤ x := by rw [hBeq]; exact h.1
  have h2 : x ≤ (B.natAbs : Int) := by rw [hBeq]; exact h.2
  cases Int.natAbs_eq x with
  | inl hx =>
    rw [hx] at h2
    exact Int.ofNat_le.mp h2
  | inr hx =>
    rw [hx] at h1
    omega

theorem absLe_of_int_natAbs_le {x B : Int} (hB : 0 ≤ B)
    (h : x.natAbs ≤ B.natAbs) : absLe x B := by
  unfold absLe
  have hBeq : (B.natAbs : Int) = B := Int.natAbs_of_nonneg hB
  have hle : (x.natAbs : Int) ≤ (B.natAbs : Int) := by exact_mod_cast h
  cases Int.natAbs_eq x with
  | inl hx => rw [hx]; omega
  | inr hx => rw [hx]; omega

/-- 列表逐项绝对值有界。 -/
def AllBounded (B : Nat) : List Int → Prop
  | [] => True
  | x :: xs => x.natAbs ≤ B ∧ AllBounded B xs

/-- 两个等长整数列表的点积（Rust 中一个输出抽头的乘加模型）。 -/
def dot : List Int → List Int → Int
  | x :: xs, y :: ys => x * y + dot xs ys
  | _, _ => 0

/-- 点积的绝对值不超过 `长度 * S * C`。 -/
theorem dot_natAbs_le (xs ys : List Int) (S C : Nat)
    (hlen : xs.length = ys.length)
    (hxs : AllBounded S xs) (hys : AllBounded C ys) :
    (dot xs ys).natAbs ≤ xs.length * (S * C) := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => simp [dot]
    | cons _ _ => simp at hlen
  | cons x xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons y ys =>
      have hlen' : xs.length = ys.length := by simpa using hlen
      have hx : x.natAbs ≤ S := hxs.1
      have hxs' : AllBounded S xs := hxs.2
      have hy : y.natAbs ≤ C := hys.1
      have hys' : AllBounded C ys := hys.2
      have hmul : (x * y).natAbs ≤ S * C := by
        rw [Int.natAbs_mul]
        exact Nat.mul_le_mul hx hy
      have hrec := ih ys hlen' hxs' hys'
      calc
        (dot (x :: xs) (y :: ys)).natAbs
            = (x * y + dot xs ys).natAbs := rfl
        _ ≤ (x * y).natAbs + (dot xs ys).natAbs :=
            Int.natAbs_add_le (x * y) (dot xs ys)
        _ ≤ S * C + xs.length * (S * C) := Nat.add_le_add hmul hrec
        _ = (xs.length + 1) * (S * C) := by
            rw [Nat.succ_mul, Nat.add_comm]
        _ = (x :: xs).length * (S * C) := rfl

/-- 任意合法抽头向量的累加绝对值不超过 `firMaxAbs`。 -/
theorem firAcc_bounded (xs cs : List Int) (hlen : xs.length = cs.length)
    (hlen_le : cs.length ≤ 257)
    (hxs : AllBounded ONE.natAbs xs)
    (hcs : AllBounded i32AbsBound cs) :
    (dot xs cs).natAbs ≤ firMaxAbs := by
  have h := dot_natAbs_le xs cs ONE.natAbs i32AbsBound hlen hxs hcs
  unfold firMaxAbs firTermBound
  rw [hlen] at h
  exact Nat.le_trans h (Nat.mul_le_mul_right (ONE.natAbs * i32AbsBound) hlen_le)

/-- 累加值一定落在 Rust `i128` 可表示范围内。 -/
theorem firAcc_fits_i128 (acc : Int) (h : acc.natAbs ≤ firMaxAbs) :
    -(2 ^ 127 : Int) ≤ acc ∧ acc ≤ (2 ^ 127 : Int) - 1 := by
  have hbound : absLe acc (firMaxAbs : Int) :=
    absLe_of_int_natAbs_le (by decide) h
  unfold absLe at hbound
  have hfar : (firMaxAbs : Int) < 2 ^ 127 := by
    exact_mod_cast firMaxAbs_lt_i128
  have hpos : (0 : Int) < 2 ^ 127 := by decide
  omega

/-- 加上四舍五入偏移后仍落在 `i128` 范围内。 -/
theorem firAcc_add_half_fits_i128 (acc : Int) (h : acc.natAbs ≤ firMaxAbs) :
    -(2 ^ 127 : Int) ≤ acc + HALF ∧ acc + HALF ≤ (2 ^ 127 : Int) - 1 := by
  have hbound : absLe acc (firMaxAbs : Int) :=
    absLe_of_int_natAbs_le (by decide) h
  unfold absLe at hbound
  have hfar : (firMaxAbs : Int) < 2 ^ 127 := by
    exact_mod_cast firMaxAbs_lt_i128
  have hpos : (0 : Int) < 2 ^ 127 := by decide
  have hhalf : (0 : Int) < HALF := by decide
  have hsumle := firMaxAbs_add_half_le
  omega

/-- 算术右移 30 位并四舍五入（Rust `(acc + 2^29) >> 30` 的整数模型）。 -/
def firShift (acc : Int) : Int := (acc + HALF) / ONE

/-- 最终削波输出，对应 Rust 中切到 `[-ONE, ONE]`。 -/
def firOut (acc : Int) : Int := clip (firShift acc)

theorem firOut_bounds (acc : Int) : absLe (firOut acc) ONE :=
  clip_bounds _

/-- 削波后的输出一定在 `i32` 范围内（`[-2^31, 2^31-1]`）。 -/
theorem firOut_fits_i32 (acc : Int) :
    -(2 ^ 31 : Int) ≤ firOut acc ∧ firOut acc ≤ (2 ^ 31 : Int) - 1 := by
  have h := firOut_bounds acc
  unfold absLe at h
  unfold ONE at h
  omega

/-- 列表求和。 -/
def sumList : List Int → Int
  | [] => 0
  | x :: xs => x + sumList xs

theorem dot_replicate (x : Int) (cs : List Int) :
    dot (List.replicate cs.length x) cs = x * sumList cs := by
  induction cs with
  | nil => simp [dot, sumList]
  | cons c cs ih =>
    rw [List.length_cons, List.replicate_succ, dot, ih, sumList, Int.mul_add]

theorem mul_one_add_half_div (x : Int) :
    (x * ONE + HALF) / ONE = x := by
  unfold HALF ONE
  rw [Int.add_comm]
  rw [Int.add_mul_ediv_right 536870912 x (by decide : (1073741824 : Int) ≠ 0)]
  rw [show (536870912 : Int) / 1073741824 = 0 by decide]
  rw [Int.zero_add]

/-- 系数和恰为 `ONE` 的相位对常值输入 `x` 的输出仍为 `x`（DC 增益 1）。 -/
theorem firOut_dc_gain (x : Int) (hx : absLe x ONE) (cs : List Int)
    (hsum : sumList cs = ONE) :
    firOut (dot (List.replicate cs.length x) cs) = x := by
  unfold firOut firShift
  rw [dot_replicate, hsum, mul_one_add_half_div, clip_eq_self_of_absLe hx]

/-- 已送入 `len` 个输入（含 flush 零填充）时可输出的样本数；对应
    Rust `ready_after`：`ceil((len - half) * up / down)`，下溢时为 0。 -/
def readyCount (up down half len : Nat) : Nat :=
  outCount up down (len - half)

theorem add_lt_iff_lt_sub (a k n : Nat) : a + k < n ↔ a < n - k := by
  omega

theorem lt_ceilDivR_iff (n a d : Nat) (hd : 0 < d) :
    n < ceilDivR a d ↔ n * d < a := by
  unfold ceilDivR
  rw [Nat.lt_div_iff_mul_lt hd]
  have hsub : a + d - 1 - (d - 1) = a := by omega
  rw [hsub]

/-- Rust `next_center` 的可输出判据等价于 `next_out < readyCount`。 -/
theorem centerAvailable_iff_lt_readyCount (up down half len n : Nat)
    (hup : 0 < up) (hdown : 0 < down) :
    ((n * down) / up + half < len) ↔ n < readyCount up down half len := by
  unfold readyCount outCount
  rw [add_lt_iff_lt_sub]
  rw [Nat.div_lt_iff_lt_mul hup]
  rw [lt_ceilDivR_iff n ((len - half) * up) down hdown]

theorem readyCount_mono (up down half len1 len2 : Nat) (hdown : 0 < down)
    (h : len1 ≤ len2) :
    readyCount up down half len1 ≤ readyCount up down half len2 := by
  unfold readyCount
  apply outCount_mono up down (len1 - half) (len2 - half) hdown
  omega

/-- flush 补 `half` 个零后，总输出数恰好等于 `outCount L`。 -/
theorem readyCount_after_flush (up down half len : Nat) :
    readyCount up down half (len + half) = outCount up down len := by
  unfold readyCount
  rw [Nat.add_sub_cancel]

/-- 处理一个长度为 `chunk` 的输入块新增的输出数。 -/
def chunkOutput (up down half inCount chunk : Nat) : Nat :=
  readyCount up down half (inCount + chunk) -
    readyCount up down half inCount

/-- 分块处理的输出数可加：先处理 `a` 再处理 `b` 等价于一次处理 `a+b`。 -/
theorem chunkOutput_add (up down half inCount a b : Nat) (hdown : 0 < down) :
    chunkOutput up down half inCount a +
        chunkOutput up down half (inCount + a) b =
      chunkOutput up down half inCount (a + b) := by
  unfold chunkOutput
  have h1 : readyCount up down half inCount ≤
      readyCount up down half (inCount + a) :=
    readyCount_mono up down half inCount (inCount + a) hdown (Nat.le_add_right _ _)
  have h2 : readyCount up down half (inCount + a) ≤
      readyCount up down half (inCount + a + b) :=
    readyCount_mono up down half (inCount + a) (inCount + a + b) hdown
      (Nat.le_add_right _ _)
  have h3 : readyCount up down half inCount ≤
      readyCount up down half (inCount + a + b) := Nat.le_trans h1 h2
  have hassoc : inCount + (a + b) = inCount + a + b := by omega
  rw [hassoc]
  omega

/-- 处理块后的状态不变量：已输出数等于当前输入下的 `readyCount`。 -/
def StateOk (up down half inCount nextOut : Nat) : Prop :=
  nextOut = readyCount up down half inCount

theorem process_chunk_preserves_state (up down half inCount nextOut chunk : Nat)
    (hdown : 0 < down) (h : StateOk up down half inCount nextOut) :
    StateOk up down half (inCount + chunk)
      (nextOut + chunkOutput up down half inCount chunk) := by
  unfold StateOk chunkOutput at *
  have hmono : readyCount up down half inCount ≤
      readyCount up down half (inCount + chunk) :=
    readyCount_mono up down half inCount (inCount + chunk) hdown (Nat.le_add_right _ _)
  omega

/-- 从状态不变量出发，flush 后的累计输出数等于 `outCount L`。 -/
theorem flush_reaches_outCount (up down half inCount nextOut : Nat)
    (hdown : 0 < down) (h : StateOk up down half inCount nextOut) :
    nextOut + chunkOutput up down half inCount half = outCount up down inCount := by
  unfold StateOk chunkOutput at *
  rw [h, readyCount_after_flush]
  have hmono : readyCount up down half inCount ≤ outCount up down inCount := by
    have h0 := readyCount_mono up down half inCount (inCount + half) hdown
      (Nat.le_add_right _ _)
    rwa [readyCount_after_flush] at h0
  omega

end ResampleFir

end Yue
