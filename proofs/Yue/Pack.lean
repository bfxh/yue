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

/-- 混合进制参数帧：12 * 8 * 32 * 5。 -/
def packParam (p o v a : Nat) : Nat :=
  p + 12 * (o + 8 * (v + 32 * a))

/-- 从码位取出音级。 -/
def unpackPitch (n : Nat) : Nat := n % 12

/-- 从码位取出八度。 -/
def unpackOctave (n : Nat) : Nat := (n / 12) % 8

/-- 从码位取出力度。 -/
def unpackVelocity (n : Nat) : Nat := (n / 96) % 32

/-- 从码位取出奏法。 -/
def unpackArticulation (n : Nat) : Nat := n / 3072

/-- 参数帧的合法码位数 15360 不超过 14 bit 的 16384。 -/
theorem param_states_fit_14_bits : 12 * 8 * 32 * 5 ≤ 2 ^ 14 := by decide

/-- 合法字段编码后仍落在 14 bit 合法区内。 -/
theorem packParam_range (p o v a : Nat) (hp : p < 12) (ho : o < 8)
    (hv : v < 32) (ha : a < 5) : packParam p o v a < 15360 := by
  unfold packParam
  omega

/-- 混合进制参数帧的编码/解码往返。 -/
theorem unpackParam_packParam (p o v a : Nat) (hp : p < 12) (ho : o < 8)
    (hv : v < 32) :
    unpackPitch (packParam p o v a) = p ∧
    unpackOctave (packParam p o v a) = o ∧
    unpackVelocity (packParam p o v a) = v ∧
    unpackArticulation (packParam p o v a) = a := by
  unfold unpackPitch unpackOctave unpackVelocity unpackArticulation packParam
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- 任意合法码位解出的四个字段都在各自值域内。 -/
theorem unpackParam_bounds (n : Nat) (h : n < 15360) :
    unpackPitch n < 12 ∧ unpackOctave n < 8 ∧
    unpackVelocity n < 32 ∧ unpackArticulation n < 5 := by
  unfold unpackPitch unpackOctave unpackVelocity unpackArticulation
  refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

end Yue
