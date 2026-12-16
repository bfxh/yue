import Yue.Basic

/-!
`YLA1` 头部字节层的最小算术模型：小端字节序列与自然数之间的往返，
以及头部前缀/总长度（22/26）的常量核对。只覆盖整数离散部分，不涉及
浮点、声学或感知。
-/

namespace Yue

/-- 取 `n` 个小端字节：低位在前的自然数（每字节按 256 取模）。 -/
def leBytesAux : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => (x % 256) :: leBytesAux n (x / 256)

/-- 把低位在前的字节表还原为自然数。 -/
def fromLE : List Nat → Nat
  | [] => 0
  | b :: rest => (b % 256) + 256 * fromLE rest

/-- 任何不足 `256 ^ n` 的自然数，经 `n` 个小端字节编码后再解码保持不变。 -/
theorem fromLE_leBytesAux_lt : ∀ (n x : Nat), x < 256 ^ n → fromLE (leBytesAux n x) = x := by
  intro n
  induction n with
  | zero =>
      intro x hx
      have hx1 : x < 1 := by simpa using hx
      have hx0 : x = 0 := by omega
      subst hx0
      simp [leBytesAux, fromLE]
  | succ n ih =>
      intro x hx
      have hpow : x < 256 * 256 ^ n := by
        have h1 : x < 256 ^ n * 256 := by simpa [Nat.pow_succ] using hx
        simpa [Nat.mul_comm] using h1
      have hdiv : x / 256 < 256 ^ n := Nat.div_lt_of_lt_mul hpow
      have hmod : x % 256 < 256 := Nat.mod_lt x (by decide)
      simp only [leBytesAux, fromLE]
      rw [Nat.mod_eq_of_lt hmod, ih (x / 256) hdiv]
      have h := Nat.div_add_mod x 256
      omega

/-- 16 位无符号值（`< 2^16`）的小端 2 字节往返。 -/
theorem fromLE_leBytesAux_two (x : Nat) (h : x < 65536) :
    fromLE (leBytesAux 2 x) = x := by
  apply fromLE_leBytesAux_lt
  have hpow : 256 ^ 2 = 65536 := by decide
  rw [hpow]
  exact h

/-- 32 位无符号值（`< 2^32`）的小端 4 字节往返。 -/
theorem fromLE_leBytesAux_four (x : Nat) (h : x < 4294967296) :
    fromLE (leBytesAux 4 x) = x := by
  apply fromLE_leBytesAux_lt
  have hpow : 256 ^ 4 = 4294967296 := by decide
  rw [hpow]
  exact h

/-- `YLA1` 前缀字段宽度之和：magic(4)+version(1)+format(1)+channels(1)+
reserved(1)+sample_rate(4)+samples(2)+frame_index(4)+payload_len(4)。 -/
def yla1PrefixBytes : Nat := 4 + 1 + 1 + 1 + 1 + 4 + 2 + 4 + 4

/-- `YLA1` 固定头部总长度：前缀加 CRC32(4)。 -/
def yla1HeaderBytes : Nat := yla1PrefixBytes + 4

/-- 前缀宽度和等于 22。 -/
theorem yla1_prefix_bytes_eq : yla1PrefixBytes = 22 := by decide

/-- 固定头部总长度等于 26。 -/
theorem yla1_header_bytes_eq : yla1HeaderBytes = 26 := by decide

end Yue