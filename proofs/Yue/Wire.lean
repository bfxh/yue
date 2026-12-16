import Yue.Basic

/-!
`YLA1` 头部字节层的算术模型：小端/大端字节序列与自然数之间的往返、
多字节字段的串联编解码精化，以及头部前缀/总长度（22/26）的常量核对。
只覆盖整数离散部分，不涉及浮点、声学或感知。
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

/-- 取 `n` 个大端字节：先按小端取出再反转，高位在前。 -/
def beBytesAux (n x : Nat) : List Nat := (leBytesAux n x).reverse

/-- 把高位在前的字节表还原为自然数。 -/
def fromBE : List Nat → Nat
  | [] => 0
  | b :: rest => (b % 256) * 256 ^ rest.length + fromBE rest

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

/-- 小端字节表长度恰好等于请求字节数。 -/
theorem leBytesAux_length : ∀ (n x : Nat), (leBytesAux n x).length = n := by
  intro n
  induction n with
  | zero => intro x; rfl
  | succ n ih =>
      intro x
      simp [leBytesAux, ih]

/-- 大端字节表长度恰好等于请求字节数。 -/
theorem beBytesAux_length (n x : Nat) : (beBytesAux n x).length = n := by
  simp [beBytesAux, List.length_reverse, leBytesAux_length]

/-- 小端字节表拼接：`fromLE (xs ++ ys) = fromLE xs + 256 ^ |xs| * fromLE ys`。 -/
theorem fromLE_append : ∀ (xs ys : List Nat),
    fromLE (xs ++ ys) = fromLE xs + 256 ^ xs.length * fromLE ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys
      simp [fromLE]
  | cons b xs ih =>
      intro ys
      simp only [List.cons_append, fromLE, List.length_cons]
      rw [ih ys, Nat.pow_succ, Nat.mul_add]
      rw [Nat.add_assoc]
      rw [← Nat.mul_assoc 256 (256 ^ xs.length) (fromLE ys)]
      rw [Nat.mul_comm 256 (256 ^ xs.length)]

/-- 大端字节表拼接：`fromBE (xs ++ ys) = fromBE xs * 256 ^ |ys| + fromBE ys`。 -/
theorem fromBE_append : ∀ (xs ys : List Nat),
    fromBE (xs ++ ys) = fromBE xs * 256 ^ ys.length + fromBE ys := by
  intro xs
  induction xs with
  | nil =>
      intro ys
      simp [fromBE]
  | cons b xs ih =>
      intro ys
      simp only [List.cons_append, fromBE]
      rw [ih ys, List.length_append, Nat.pow_add]
      rw [Nat.add_mul]
      rw [Nat.add_assoc]
      rw [Nat.mul_assoc (b % 256) (256 ^ xs.length) (256 ^ ys.length)]

/-- 大端字节表反转后与小端还原一致：`fromBE xs.reverse = fromLE xs`。 -/
theorem fromBE_reverse : ∀ (xs : List Nat), fromBE xs.reverse = fromLE xs := by
  intro xs
  induction xs with
  | nil => simp [fromBE, fromLE]
  | cons b xs ih =>
      rw [List.reverse_cons, fromBE_append, ih]
      simp [fromBE, fromLE, Nat.mul_comm, Nat.add_comm]

/-- 任何不足 `256 ^ n` 的自然数，经 `n` 个大端字节编码后再解码保持不变。 -/
theorem fromBE_beBytesAux_lt : ∀ (n x : Nat), x < 256 ^ n → fromBE (beBytesAux n x) = x := by
  intro n x h
  unfold beBytesAux
  rw [fromBE_reverse, fromLE_leBytesAux_lt n x h]

/-- 从字节表头部取 `n` 个字节。 -/
def takeN : Nat → List Nat → List Nat
  | 0, _ => []
  | _ + 1, [] => []
  | n + 1, x :: xs => x :: takeN n xs

/-- 丢弃字节表头部的 `n` 个字节。 -/
def dropN : Nat → List Nat → List Nat
  | 0, xs => xs
  | _ + 1, [] => []
  | n + 1, _ :: xs => dropN n xs

/-- `takeN` 取完长度恰好为 `xs.length` 的前缀后正好得到 `xs`。 -/
theorem takeN_append_length : ∀ (xs rest : List Nat),
    takeN xs.length (xs ++ rest) = xs := by
  intro xs
  induction xs with
  | nil => intro rest; rfl
  | cons x xs ih =>
      intro rest
      simp [takeN, ih]

/-- `dropN` 丢掉长度恰好为 `xs.length` 的前缀后正好得到 `rest`。 -/
theorem dropN_append_length : ∀ (xs rest : List Nat),
    dropN xs.length (xs ++ rest) = rest := by
  intro xs
  induction xs with
  | nil => intro rest; rfl
  | cons _ xs ih =>
      intro rest
      simp [dropN, ih]

/-- 按小端从字节表头切出一个 `w` 字节字段。 -/
def takeFieldLE (w : Nat) (bytes : List Nat) : Option (Nat × List Nat) :=
  if bytes.length < w then none
  else some (fromLE (takeN w bytes), dropN w bytes)

/-- 按大端从字节表头切出一个 `w` 字节字段。 -/
def takeFieldBE (w : Nat) (bytes : List Nat) : Option (Nat × List Nat) :=
  if bytes.length < w then none
  else some (fromBE (takeN w bytes), dropN w bytes)

/-- 小端编码字段与后续字节拼接后，恰好能切回原字段值和剩余字节。 -/
theorem takeFieldLE_leBytes_concat (w v : Nat) (rest : List Nat)
    (h : v < 256 ^ w) :
    takeFieldLE w (leBytesAux w v ++ rest) = some (v, rest) := by
  unfold takeFieldLE
  have hlen : (leBytesAux w v ++ rest).length = w + rest.length := by
    rw [List.length_append, leBytesAux_length]
  have hnot : ¬ (leBytesAux w v ++ rest).length < w := by omega
  simp only [hnot, ↓reduceIte]
  have htake : takeN w (leBytesAux w v ++ rest) = leBytesAux w v := by
    have h1 := takeN_append_length (leBytesAux w v) rest
    rw [leBytesAux_length] at h1
    exact h1
  have hdrop : dropN w (leBytesAux w v ++ rest) = rest := by
    have h1 := dropN_append_length (leBytesAux w v) rest
    rw [leBytesAux_length] at h1
    exact h1
  rw [htake, hdrop, fromLE_leBytesAux_lt w v h]

/-- 大端编码字段与后续字节拼接后，恰好能切回原字段值和剩余字节。 -/
theorem takeFieldBE_beBytes_concat (w v : Nat) (rest : List Nat)
    (h : v < 256 ^ w) :
    takeFieldBE w (beBytesAux w v ++ rest) = some (v, rest) := by
  unfold takeFieldBE
  have hlen : (beBytesAux w v ++ rest).length = w + rest.length := by
    rw [List.length_append, beBytesAux_length]
  have hnot : ¬ (beBytesAux w v ++ rest).length < w := by omega
  simp only [hnot, ↓reduceIte]
  have htake : takeN w (beBytesAux w v ++ rest) = beBytesAux w v := by
    have h1 := takeN_append_length (beBytesAux w v) rest
    rw [beBytesAux_length] at h1
    exact h1
  have hdrop : dropN w (beBytesAux w v ++ rest) = rest := by
    have h1 := dropN_append_length (beBytesAux w v) rest
    rw [beBytesAux_length] at h1
    exact h1
  rw [htake, hdrop, fromBE_beBytesAux_lt w v h]

/-- 把 `(宽度, 值)` 字段列表按小端依次串接成字节表。 -/
def encodeFieldsLE : List (Nat × Nat) → List Nat
  | [] => []
  | p :: fs => leBytesAux p.1 p.2 ++ encodeFieldsLE fs

/-- 按宽度列表从字节表依次切出小端字段值。 -/
def decodeFieldsLE : List Nat → List Nat → Option (List Nat)
  | [], bytes => if bytes.isEmpty then some [] else none
  | w :: ws, bytes =>
      match takeFieldLE w bytes with
      | none => none
      | some (v, rest) =>
          match decodeFieldsLE ws rest with
          | none => none
          | some vs => some (v :: vs)

/-- 把 `(宽度, 值)` 字段列表按大端依次串接成字节表。 -/
def encodeFieldsBE : List (Nat × Nat) → List Nat
  | [] => []
  | p :: fs => beBytesAux p.1 p.2 ++ encodeFieldsBE fs

/-- 按宽度列表从字节表依次切出大端字段值。 -/
def decodeFieldsBE : List Nat → List Nat → Option (List Nat)
  | [], bytes => if bytes.isEmpty then some [] else none
  | w :: ws, bytes =>
      match takeFieldBE w bytes with
      | none => none
      | some (v, rest) =>
          match decodeFieldsBE ws rest with
          | none => none
          | some vs => some (v :: vs)

/-- 小端字段串编解码精化：所有值都小于 `256 ^ 宽度` 时，解码结果逐字段还原。 -/
theorem decodeFieldsLE_encode : ∀ (fs : List (Nat × Nat)),
    (∀ p ∈ fs, p.2 < 256 ^ p.1) →
    decodeFieldsLE (fs.map Prod.fst) (encodeFieldsLE fs) = some (fs.map Prod.snd) := by
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons p fs ih =>
      intro h
      cases p with
      | mk w v =>
          have hp : v < 256 ^ w := h (w, v) (by simp)
          have hrest : ∀ q ∈ fs, q.2 < 256 ^ q.1 := by
            intro q hq
            exact h q (by simp [hq])
          simp [encodeFieldsLE, decodeFieldsLE,
            takeFieldLE_leBytes_concat w v (encodeFieldsLE fs) hp, ih hrest]

/-- 大端字段串编解码精化：所有值都小于 `256 ^ 宽度` 时，解码结果逐字段还原。 -/
theorem decodeFieldsBE_encode : ∀ (fs : List (Nat × Nat)),
    (∀ p ∈ fs, p.2 < 256 ^ p.1) →
    decodeFieldsBE (fs.map Prod.fst) (encodeFieldsBE fs) = some (fs.map Prod.snd) := by
  intro fs
  induction fs with
  | nil => intro _; rfl
  | cons p fs ih =>
      intro h
      cases p with
      | mk w v =>
          have hp : v < 256 ^ w := h (w, v) (by simp)
          have hrest : ∀ q ∈ fs, q.2 < 256 ^ q.1 := by
            intro q hq
            exact h q (by simp [hq])
          simp [encodeFieldsBE, decodeFieldsBE,
            takeFieldBE_beBytes_concat w v (encodeFieldsBE fs) hp, ih hrest]

/-- `YLA1` 前缀字段宽度列表（magic 4、version/format/channels/reserved 各 1、
sample_rate 4、samples 2、frame_index 4、payload_len 4）。 -/
def yla1PrefixWidths : List Nat := [4, 1, 1, 1, 1, 4, 2, 4, 4]

/-- `YLA1` 前缀字段宽度之和。 -/
def yla1PrefixBytes : Nat := 4 + 1 + 1 + 1 + 1 + 4 + 2 + 4 + 4

/-- `YLA1` 固定头部总长度：前缀加 CRC32(4)。 -/
def yla1HeaderBytes : Nat := yla1PrefixBytes + 4

/-- 前缀宽度列表求和等于 22。 -/
theorem yla1_prefix_widths_sum : yla1PrefixWidths.sum = 22 := by decide

/-- 前缀宽度和等于 22。 -/
theorem yla1_prefix_bytes_eq : yla1PrefixBytes = 22 := by decide

/-- 固定头部总长度等于 26。 -/
theorem yla1_header_bytes_eq : yla1HeaderBytes = 26 := by decide

/-- 串接字段的字节表长度等于各字段宽度之和。 -/
theorem encodeFieldsLE_length : ∀ (fs : List (Nat × Nat)),
    (encodeFieldsLE fs).length = (fs.map Prod.fst).sum := by
  intro fs
  induction fs with
  | nil => rfl
  | cons p fs ih =>
      cases p with
      | mk w v =>
          simp [encodeFieldsLE, leBytesAux_length, ih]

/-- 字段宽度列表的累计偏移：`[0, w0, w0+w1, …]`，最后一项等于总字节数。 -/
def fieldOffsets : List Nat → List Nat
  | [] => [0]
  | w :: ws => 0 :: (fieldOffsets ws).map (fun o => w + o)

/-- C1 结构体 `yue_phys_impulse_v1` 的字段宽度：
`abi_version 4`、`flags 4`、`frame 8`、`position 12`、`normal 12`、
`energy 4`、`material_id 4`、`reserved0 4`、`reserved1 12`。 -/
def abiV1Widths : List Nat := [4, 4, 8, 12, 12, 4, 4, 4, 12]

/-- C1 结构体的固定字节数。 -/
def abiV1Bytes : Nat := 4 + 4 + 8 + 12 + 12 + 4 + 4 + 4 + 12

/-- 字段宽度和等于 64。 -/
theorem abiV1_widths_sum : abiV1Widths.sum = 64 := by decide

/-- C1 固定字节数等于 64。 -/
theorem abiV1_bytes_eq : abiV1Bytes = 64 := by decide

/-- C1 字段累计偏移恰为 `[0, 4, 8, 16, 28, 40, 44, 48, 52, 64]`
（9 个字段的起点与总长，对应 `offsetof` 语义）。 -/
theorem abiV1_offsets_eq :
    fieldOffsets abiV1Widths = [0, 4, 8, 16, 28, 40, 44, 48, 52, 64] := by decide

/-- C1 字段级精化：9 个字段宽度依次为 `abiV1Widths`、每值小于 `256^宽度` 时，
小端串接后按宽度切分能逐字段还原。 -/
theorem abiV1_decode_encode (fs : List (Nat × Nat))
    (hwidth : fs.map Prod.fst = abiV1Widths)
    (hbound : ∀ p ∈ fs, p.2 < 256 ^ p.1) :
    decodeFieldsLE abiV1Widths (encodeFieldsLE fs) = some (fs.map Prod.snd) := by
  rw [← hwidth]
  exact decodeFieldsLE_encode fs hbound

/-- 合法 C1 字段串的小端编码长度恰为 64 字节。 -/
theorem abiV1_encode_length (fs : List (Nat × Nat)) (hwidth : fs.map Prod.fst = abiV1Widths) :
    (encodeFieldsLE fs).length = 64 := by
  rw [encodeFieldsLE_length, hwidth, abiV1_widths_sum]

/-- 零值的小端字节编码恰为全零字节表。 -/
theorem leBytesAux_zero : ∀ (n : Nat), leBytesAux n 0 = List.replicate n 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [leBytesAux, Nat.zero_mod, Nat.zero_div, ih, List.replicate_succ]

/-- 全零字节表的小端还原为零。 -/
theorem fromLE_replicate_zero : ∀ (n : Nat), fromLE (List.replicate n 0) = 0 := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [List.replicate_succ, fromLE]
      simp [ih]

/-- 每个字节都 `< 256` 时，小端还原为零当且仅当所有字节为零。 -/
theorem fromLE_eq_zero_iff : ∀ (xs : List Nat), (∀ b ∈ xs, b < 256) →
    (fromLE xs = 0 ↔ ∀ b ∈ xs, b = 0) := by
  intro xs
  induction xs with
  | nil =>
      intro _
      simp [fromLE]
  | cons b xs ih =>
      intro hb
      have hb0 : b < 256 := hb b (by simp)
      have hxs : ∀ x ∈ xs, x < 256 := by
        intro x hx
        exact hb x (by simp [hx])
      rw [fromLE, Nat.mod_eq_of_lt hb0]
      constructor
      · intro h
        have hb_eq : b = 0 := by omega
        have hle : fromLE xs = 0 := by omega
        have hrest := (ih hxs).mp hle
        intro x hx
        cases hx with
        | head => exact hb_eq
        | tail _ htail => exact hrest x htail
      · intro hall
        have hb_eq : b = 0 := hall b (by simp)
        have hrest : fromLE xs = 0 :=
          (ih hxs).mpr (by
            intro x hx
            exact hall x (by simp [hx]))
        simp [hb_eq, hrest]

/-- 字段值小于 `256^w` 时，其 `w` 字节小端编码全零当且仅当字段值为 0
（模型 `reserved0`/`reserved1` 的全零校验）。 -/
theorem leBytesAux_eq_zero_iff (w v : Nat) (hv : v < 256 ^ w) :
    leBytesAux w v = List.replicate w 0 ↔ v = 0 := by
  constructor
  · intro h
    have hfrom : fromLE (leBytesAux w v) = fromLE (List.replicate w 0) := by rw [h]
    rw [fromLE_leBytesAux_lt w v hv, fromLE_replicate_zero] at hfrom
    exact hfrom
  · intro h
    subst h
    exact leBytesAux_zero w

end Yue