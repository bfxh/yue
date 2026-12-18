import Yue.Basic

/-!
IEEE 802.3 CRC32 的显式位递推模型。

与 Rust `yue_codec::frame::crc32_parts` 对应：初值 `0xFFFFFFFF`，每字节先异或
字节值，再逐位右移 8 次（最低位为 1 时异或反射多项式 `0xEDB88320`），最后异或
`0xFFFFFFFF`。该模块显式建模位递推，并证明空串、标准测例 `"123456789"` 及单比特
翻转检出性质（利用 CRC 的异或线性与状态非零保持）。
-/

namespace Yue

set_option maxRecDepth 4096

section Crc32

/-- IEEE 802.3 CRC32 的反射多项式（低位对齐）。 -/
def crc32Poly : Nat := 0xEDB88320

/-- CRC32 的初值/最终异或掩码。 -/
def crc32Init : Nat := 0xFFFFFFFF

/-- 单比特位递推：状态最低位为 1 时右移后异或多项式。 -/
def crcBit (c : Nat) : Nat :=
  if c % 2 = 1 then (c / 2) ^^^ crc32Poly else c / 2

/-- 连续处理 `n` 个零输入位。 -/
def crcBits : Nat → Nat → Nat
  | 0, c => c
  | n + 1, c => crcBit (crcBits n c)

/-- 处理一个字节：先异或字节值，再走 8 个比特。 -/
def crcByte (c b : Nat) : Nat :=
  crcBits 8 (c ^^^ b)

/-- 原始 CRC 状态更新（不含初值与最终异或）。 -/
def crcState (c : Nat) (bytes : List Nat) : Nat :=
  match bytes with
  | [] => c
  | b :: bs => crcState (crcByte c b) bs

/-- 分两段输入的 CRC32；对应 Rust `crc32_parts(head, payload)`。 -/
def crc32Parts (head payload : List Nat) : Nat :=
  crcState crc32Init (head ++ payload) ^^^ crc32Init

/-- 单段输入的 CRC32。 -/
def crc32 (bytes : List Nat) : Nat := crc32Parts [] bytes

/-- 空串的 CRC32 为 0。 -/
theorem crc32_empty : crc32 [] = 0 := by
  unfold crc32 crc32Parts crcState crc32Init
  decide

/-- 标准测例 `"123456789"` 的 CRC32 为 `0xCBF43926`。 -/
theorem crc32_123456789 :
    crc32 [0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39] = 0xCBF43926 := by
  decide

/-- 分两段更新可合并为一次追加更新。 -/
theorem crcState_append (c : Nat) (xs ys : List Nat) :
    crcState c (xs ++ ys) = crcState (crcState c xs) ys := by
  induction xs generalizing c with
  | nil => simp [crcState]
  | cons b bs ih =>
      simp only [List.cons_append, crcState]
      exact ih (crcByte c b)

/-- `crc32Parts` 等于先更新前缀再更新载荷。 -/
theorem crc32Parts_eq_update (head payload : List Nat) :
    crc32Parts head payload =
      crcState (crcState crc32Init head) payload ^^^ crc32Init := by
  unfold crc32Parts
  rw [crcState_append]


/-- 异或为零当且仅当两数相等。 -/
theorem xor_eq_zero_iff (a b : Nat) : (a ^^^ b = 0) ↔ a = b := by
  constructor
  · intro h
    apply Nat.eq_of_testBit_eq
    intro i
    have hi := congrArg (fun n : Nat => n.testBit i) h
    simp [Nat.testBit_xor] at hi
    cases ha : a.testBit i <;> cases hb : b.testBit i <;> simp [ha, hb] at hi ⊢
  · intro h
    subst h
    exact Nat.xor_self a

/-- XOR 右消去律。 -/
theorem xor_right_cancel {a b c : Nat} (h : a ^^^ b = a ^^^ c) : b = c := by
  apply Nat.eq_of_testBit_eq
  intro i
  have hi := congrArg (fun n : Nat => n.testBit i) h
  simp [Nat.testBit_xor] at hi
  cases ha : a.testBit i <;> cases hb : b.testBit i <;> cases hc : c.testBit i <;>
    simp [hb, hc] at hi ⊢

/-- 32 位 CRC 状态经单比特递推后仍在 32 位内。 -/
theorem crcBit_lt (c : Nat) (hc : c < 2 ^ 32) : crcBit c < 2 ^ 32 := by
  unfold crcBit
  have hpoly : crc32Poly < 2 ^ 32 := by decide
  by_cases h : c % 2 = 1
  · simp only [h, ↓reduceIte]
    exact Nat.xor_lt_two_pow (by omega) hpoly
  · simp only [h, ite_false]
    omega

/-- 在 32 位状态空间内，位递推把非零状态映到非零状态。 -/
theorem crcBit_eq_zero_iff (c : Nat) (hc : c < 2 ^ 32) :
    crcBit c = 0 ↔ c = 0 := by
  unfold crcBit
  have hdiv := Nat.div_add_mod c 2
  have hmod := Nat.mod_two_eq_zero_or_one c
  by_cases hodd : c % 2 = 1
  · simp only [hodd, ↓reduceIte]
    constructor
    · intro hz
      have heq : c / 2 = 0xEDB88320 := by
        have h := (xor_eq_zero_iff (c / 2) crc32Poly).mp hz
        simpa [crc32Poly] using h
      omega
    · intro hc0
      subst hc0
      omega
  · simp only [hodd, ite_false]
    constructor
    · intro hz
      omega
    · intro hc0
      subst hc0
      simp

/-- 连续 `n` 位递推保持 32 位范围。 -/
theorem crcBits_lt (n c : Nat) (hc : c < 2 ^ 32) : crcBits n c < 2 ^ 32 := by
  induction n generalizing c with
  | zero => simpa [crcBits] using hc
  | succ n ih =>
      simp only [crcBits]
      exact crcBit_lt (crcBits n c) (ih c hc)

/-- 连续 `n` 位递推把非零状态映到非零状态。 -/
theorem crcBits_eq_zero_iff (n c : Nat) (hc : c < 2 ^ 32) :
    crcBits n c = 0 ↔ c = 0 := by
  induction n generalizing c with
  | zero => simp [crcBits]
  | succ n ih =>
      simp only [crcBits]
      rw [crcBit_eq_zero_iff (crcBits n c) (crcBits_lt n c hc)]
      exact ih c hc

/-- 任意 `n` 个零输入位把零状态保持为零。 -/
theorem crcBits_zero (n : Nat) : crcBits n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [crcBits, crcBit, ih]

/-- 处理单字节后状态仍在 32 位范围内。 -/
theorem crcByte_lt (c b : Nat) (hc : c < 2 ^ 32) (hb : b < 256) :
    crcByte c b < 2 ^ 32 := by
  unfold crcByte
  apply crcBits_lt
  exact Nat.xor_lt_two_pow hc (by omega)

/-- 完整状态更新保持 32 位范围。 -/
theorem crcState_lt (c : Nat) (bytes : List Nat) (hc : c < 2 ^ 32)
    (hb : ∀ b ∈ bytes, b < 256) : crcState c bytes < 2 ^ 32 := by
  induction bytes generalizing c with
  | nil => simpa [crcState] using hc
  | cons b bs ih =>
      simp only [crcState]
      apply ih
      · exact crcByte_lt c b hc (hb b (by simp))
      · intro x hx
        exact hb x (by simp [hx])

/-- 从零状态开始处理全零字节序列仍为零。 -/
theorem crcState_zero_zeros (k : Nat) :
    crcState 0 (List.replicate k 0) = 0 := by
  induction k with
  | zero => simp [crcState]
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [crcState, crcByte, Nat.xor_self, crcBits_zero]
      exact ih

/-- 从零状态处理一个非零字节，结果非零。 -/
theorem crcByte_zero_byte_ne (b : Nat) (hb0 : b ≠ 0) (hb : b < 256) :
    crcByte 0 b ≠ 0 := by
  unfold crcByte
  rw [Nat.zero_xor]
  intro hz
  exact hb0 ((crcBits_eq_zero_iff 8 b (by omega)).mp hz)

/-- 32 位非零状态经过全零字节序列仍非零。 -/
theorem crcState_zeros_preserves_nonzero (c : Nat) (k : Nat)
    (hc0 : c ≠ 0) (hc : c < 2 ^ 32) :
    crcState c (List.replicate k 0) ≠ 0 := by
  induction k generalizing c with
  | zero => simpa [crcState] using hc0
  | succ k ih =>
      rw [List.replicate_succ]
      simp only [crcState]
      have hb : crcByte c 0 = crcBits 8 c := by
        simp [crcByte, Nat.xor_zero]
      have hnz : crcByte c 0 ≠ 0 := by
        rw [hb]
        intro hz
        exact hc0 ((crcBits_eq_zero_iff 8 c hc).mp hz)
      have hlt : crcByte c 0 < 2 ^ 32 := crcByte_lt c 0 hc (by omega)
      exact ih (crcByte c 0) hnz hlt


/-- `crcBit` 的逐位展开式：第 `i` 位是原状态第 `i+1` 位与（最低位为 1 时的）多项式第 `i` 位异或。 -/
theorem crcBit_testBit (c i : Nat) (_hc : c < 2 ^ 32) :
    (crcBit c).testBit i =
      (c.testBit (i + 1) ^^ (c.testBit 0 && crc32Poly.testBit i)) := by
  unfold crcBit
  have hshift : c / 2 = c >>> 1 := by
    simpa using (Nat.shiftRight_eq_div_pow c 1).symm
  by_cases hodd : c % 2 = 1
  · have hb0 : c.testBit 0 = true := by
      rw [Nat.testBit_zero]
      simp [hodd]
    simp only [hodd, ↓reduceIte]
    rw [hshift, Nat.testBit_xor, Nat.testBit_shiftRight]
    rw [Nat.add_comm 1 i]
    simp [hb0]
  · have hb0 : c.testBit 0 = false := by
      rw [Nat.testBit_zero]
      simp [hodd]
    simp only [hodd, ite_false]
    rw [hshift, Nat.testBit_shiftRight]
    rw [Nat.add_comm 1 i]
    simp [hb0]

/-- 布尔异或对公共与因子分配。 -/
theorem bool_and_xor_distrib (a b p : Bool) :
    ((a ^^ b) && p) = ((a && p) ^^ (b && p)) := by
  cases a <;> cases b <;> cases p <;> rfl

/-- 单比特递推对状态异或线性。 -/
theorem crcBit_xor (a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    crcBit (a ^^^ b) = crcBit a ^^^ crcBit b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [crcBit_testBit (a ^^^ b) i (Nat.xor_lt_two_pow ha hb)]
  rw [Nat.testBit_xor (crcBit a) (crcBit b) i]
  rw [crcBit_testBit a i ha, crcBit_testBit b i hb]
  rw [Nat.testBit_xor a b (i + 1), Nat.testBit_xor a b 0]
  rw [bool_and_xor_distrib]
  cases a.testBit (i + 1) <;> cases b.testBit (i + 1) <;>
    cases a.testBit 0 <;> cases b.testBit 0 <;> cases crc32Poly.testBit i <;> rfl

/-- 连续 `n` 位递推对状态异或线性。 -/
theorem crcBits_xor (n a b : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) :
    crcBits n (a ^^^ b) = crcBits n a ^^^ crcBits n b := by
  induction n generalizing a b with
  | zero => simp [crcBits]
  | succ n ih =>
      simp only [crcBits]
      rw [ih a b ha hb]
      exact crcBit_xor _ _ (crcBits_lt n a ha) (crcBits_lt n b hb)

/-- 按字节异或两个等长序列；长度不足时截断为空。 -/
def xorBytes : List Nat → List Nat → List Nat
  | x :: xs, y :: ys => (x ^^^ y) :: xorBytes xs ys
  | _, _ => []

/-- 异或字节序列对 CRC 原始状态线性。 -/
theorem crcState_xor (a b : Nat) (xs ys : List Nat)
    (ha : a < 2 ^ 32) (hb : b < 2 ^ 32)
    (hx : ∀ x ∈ xs, x < 256) (hy : ∀ y ∈ ys, y < 256)
    (hlen : xs.length = ys.length) :
    crcState (a ^^^ b) (xorBytes xs ys) = crcState a xs ^^^ crcState b ys := by
  induction xs generalizing a b ys with
  | nil =>
      cases ys with
      | nil => simp [xorBytes, crcState]
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hx' : x < 256 := hx x (by simp)
          have hy' : y < 256 := hy y (by simp)
          have hxrest : ∀ z ∈ xs, z < 256 := by
            intro z hz; exact hx z (by simp [hz])
          have hyrest : ∀ z ∈ ys, z < 256 := by
            intro z hz; exact hy z (by simp [hz])
          have hxor4 : (a ^^^ b) ^^^ (x ^^^ y) = (a ^^^ x) ^^^ (b ^^^ y) := by
            apply Nat.eq_of_testBit_eq
            intro i
            simp only [Nat.testBit_xor]
            cases a.testBit i <;> cases b.testBit i <;> cases x.testBit i <;>
              cases y.testBit i <;> rfl
          have hax : a ^^^ x < 2 ^ 32 := Nat.xor_lt_two_pow ha (by omega)
          have hby : b ^^^ y < 2 ^ 32 := Nat.xor_lt_two_pow hb (by omega)
          have hbyte : crcByte (a ^^^ b) (x ^^^ y) = crcByte a x ^^^ crcByte b y := by
            unfold crcByte
            rw [hxor4]
            rw [crcBits_xor 8 (a ^^^ x) (b ^^^ y) hax hby]
          simp only [xorBytes, crcState]
          rw [hbyte]
          exact ih (crcByte a x) (crcByte b y) ys
            (crcByte_lt a x ha hx') (crcByte_lt b y hb hy')
            hxrest hyrest hlen'

/-- 与全零序列异或保持原序列。 -/
theorem xorBytes_zeros (xs : List Nat) : xorBytes xs (List.replicate xs.length 0) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp [xorBytes, List.replicate_succ, ih, Nat.xor_zero]

/-- 在指定字节翻转单个 bit。 -/
def flipByteAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | b :: bs, 0, bit => (b ^^^ (2 ^ bit)) :: bs
  | b :: bs, idx + 1, bit => b :: flipByteAt bs idx bit

/-- 翻转单字节的 `bit` 位等价于与一个单比特错误序列异或。 -/
theorem flipByteAt_eq_xorBytes (bytes : List Nat) (idx bit : Nat)
    (hidx : idx < bytes.length) :
    flipByteAt bytes idx bit =
      xorBytes bytes
        (List.replicate idx 0 ++ [2 ^ bit] ++
          List.replicate (bytes.length - idx - 1) 0) := by
  induction bytes generalizing idx with
  | nil => simp at hidx
  | cons b bs ih =>
      cases idx with
      | zero =>
          have hlen : (b :: bs).length - 0 - 1 = bs.length := by simp
          rw [hlen]
          simp only [flipByteAt, List.replicate_zero, List.nil_append, List.cons_append,
            xorBytes]
          rw [xorBytes_zeros]
      | succ idx =>
          have hidx' : idx < bs.length := by simp at hidx; omega
          have hlen : (b :: bs).length - (idx + 1) - 1 = bs.length - idx - 1 := by
            simp
          have hlist : List.replicate (idx + 1) 0 ++ [2 ^ bit] ++
              List.replicate ((b :: bs).length - (idx + 1) - 1) 0 =
              0 :: (List.replicate idx 0 ++ [2 ^ bit] ++
                List.replicate (bs.length - idx - 1) 0) := by
            rw [hlen]
            rw [List.replicate_succ]
            simp only [List.cons_append, List.append_assoc]
          rw [hlist]
          simp only [flipByteAt, xorBytes, Nat.xor_zero]
          rw [ih idx hidx']

/-- 从零状态开始，遇到单比特错误字节再经过任意零字节后状态仍非零。 -/
theorem crcState_single_bit_error_ne_zero (idx bit len : Nat)
    (hbit : bit < 8) (_hidx : idx < len) :
    crcState 0 (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (len - idx - 1) 0) ≠ 0 := by
  have hsplit : List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (len - idx - 1) 0 =
      List.replicate idx 0 ++ ((2 ^ bit) :: List.replicate (len - idx - 1) 0) := by
    rw [List.append_assoc]
    rfl
  rw [hsplit, crcState_append, crcState_zero_zeros]
  simp only [crcState]
  apply crcState_zeros_preserves_nonzero
  · apply crcByte_zero_byte_ne
    · exact Nat.ne_of_gt (Nat.two_pow_pos bit)
    · have hpow : 2 ^ bit < 2 ^ 8 := Nat.pow_lt_pow_right (by decide : 1 < 2) hbit
      simpa using hpow
  · exact crcByte_lt 0 (2 ^ bit) (by decide)
      (by
        have hpow : 2 ^ bit < 2 ^ 8 := Nat.pow_lt_pow_right (by decide : 1 < 2) hbit
        omega)

/-- 任意长度的零字节序列中每个字节都是 0。 -/
theorem eq_zero_of_mem_replicate_zero {n b : Nat}
    (hb : b ∈ List.replicate n 0) : b = 0 := by
  induction n with
  | zero => simp at hb
  | succ n ih =>
      simp only [List.replicate_succ, List.mem_cons] at hb
      rcases hb with rfl | hb
      · rfl
      · exact ih hb

/-- CRC32 对异或错误序列的线性响应：`crc32(x ⊕ e) = crc32(x) ⊕ crcState(0, e)`。 -/
theorem crc32_xorBytes (bytes err : List Nat)
    (hbytes : ∀ b ∈ bytes, b < 256) (herr : ∀ b ∈ err, b < 256)
    (hlen : bytes.length = err.length) :
    crc32 (xorBytes bytes err) = crc32 bytes ^^^ crcState 0 err := by
  unfold crc32 crc32Parts
  simp only [List.nil_append]
  have hstop := crcState_xor crc32Init 0 bytes err
    (by decide : crc32Init < 2 ^ 32) (by decide : (0 : Nat) < 2 ^ 32)
    hbytes herr hlen
  rw [Nat.xor_zero] at hstop
  rw [hstop]
  apply Nat.eq_of_testBit_eq
  intro i
  simp only [Nat.testBit_xor]
  cases (crcState crc32Init bytes).testBit i <;> cases (crcState 0 err).testBit i <;>
    cases crc32Init.testBit i <;> rfl

/-- 单比特错误序列（指定字节位置与 bit）不会与原文 CRC32 相同。 -/
theorem crc32_single_bit_error_list_ne (bytes : List Nat) (idx bit : Nat)
    (hbytes : ∀ b ∈ bytes, b < 256) (hidx : idx < bytes.length) (hbit : bit < 8) :
    crc32 (xorBytes bytes (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (bytes.length - idx - 1) 0)) ≠ crc32 bytes := by
  have herr_bounds : ∀ b ∈ (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (bytes.length - idx - 1) 0), b < 256 := by
    intro b hb
    simp only [List.mem_append, List.mem_singleton] at hb
    rcases hb with (hb | rfl) | hb
    · have hzero := eq_zero_of_mem_replicate_zero hb
      omega
    · have hpow : 2 ^ bit < 2 ^ 8 := Nat.pow_lt_pow_right (by decide : 1 < 2) hbit
      omega
    · have hzero := eq_zero_of_mem_replicate_zero hb
      omega
  have herr_len : (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (bytes.length - idx - 1) 0).length = bytes.length := by
    simp
    omega
  have hcrc := crc32_xorBytes bytes (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (bytes.length - idx - 1) 0) hbytes herr_bounds herr_len.symm
  have hnon := crcState_single_bit_error_ne_zero idx bit bytes.length hbit hidx
  intro heq
  rw [hcrc] at heq
  have hzero : crcState 0 (List.replicate idx 0 ++ [2 ^ bit] ++
      List.replicate (bytes.length - idx - 1) 0) = 0 :=
    xor_right_cancel (a := crc32 bytes)
      (b := crcState 0 (List.replicate idx 0 ++ [2 ^ bit] ++
        List.replicate (bytes.length - idx - 1) 0)) (c := 0) (by
        rw [Nat.xor_zero]
        exact heq)
  exact hnon hzero

/-- CRC32 检出任意非空字节序列中任意位置的单比特翻转。 -/
theorem crc32_detects_single_bit_flip (bytes : List Nat) (idx bit : Nat)
    (hbytes : ∀ b ∈ bytes, b < 256) (hidx : idx < bytes.length) (hbit : bit < 8) :
    crc32 (flipByteAt bytes idx bit) ≠ crc32 bytes := by
  rw [flipByteAt_eq_xorBytes bytes idx bit hidx]
  exact crc32_single_bit_error_list_ne bytes idx bit hbytes hidx hbit

end Crc32


/-- 帧容器抽象 `crc head payload` 与显式 `crc32 (head ++ payload)` 等价，
说明 `Yue.Wire`/`Yue.FrameWire`/`Yue.LossyDecode` 中的 `crc` 可直接实例化为 `crc32Parts`。 -/
theorem crc32Parts_eq_crc32_append (head payload : List Nat) :
    crc32Parts head payload = crc32 (head ++ payload) := by
  unfold crc32Parts crc32
  rfl

end Yue
