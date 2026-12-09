import Yue.Basic

namespace Yue

/-- 一个字节里塞 5 个三进制位（3^5 = 243 ≤ 256）。 -/
theorem five_trits_fit_one_byte : (3 : Nat) ^ 5 ≤ 256 := by decide

/-- 第 `k` 位三进制数字。 -/
def digit (n k : Nat) : Nat := (n / 3 ^ k) % 3

/-- 5 位三进制展开式的值。 -/
def unpack5 (n : Nat) : Nat :=
  digit n 0 + 3 * digit n 1 + 9 * digit n 2 + 27 * digit n 3 + 81 * digit n 4

/-- 任意小于 243 的字节都能无损展开成 5 个三进制位。 -/
theorem unpack5_exact (n : Nat) (h : n < 243) : unpack5 n = n := by
  unfold unpack5 digit
  omega

/-- 5 个三进制位的取值范围恰好覆盖 0..242。 -/
theorem unpack5_range (n : Nat) (h : n < 243) : unpack5 n < 243 := by
  rw [unpack5_exact n h]
  exact h

end Yue
