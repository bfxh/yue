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

/-- 当 `n ≤ xs.length` 时，`takeN n xs` 的长度恰为 `n`。 -/
theorem takeN_length_of_le : ∀ (n : Nat) (xs : List Nat), n ≤ xs.length →
    (takeN n xs).length = n := by
  intro n
  induction n with
  | zero =>
      intro xs _
      rfl
  | succ n ih =>
      intro xs h
      cases xs with
      | nil => simp at h
      | cons _ rest =>
          have hrest : n ≤ rest.length := by simp at h; omega
          simp [takeN, ih rest hrest]

/-- `dropN n xs` 的长度恰为 `xs.length - n`。 -/
theorem dropN_length : ∀ (n : Nat) (xs : List Nat),
    (dropN n xs).length = xs.length - n := by
  intro n
  induction n with
  | zero =>
      intro xs
      simp [dropN]
  | succ n ih =>
      intro xs
      cases xs with
      | nil => simp [dropN]
      | cons _ rest =>
          simp only [dropN, List.length_cons, ih]
          omega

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

/-- 小端取字段失败当且仅当剩余字节不足 `w` 字节。 -/
theorem takeFieldLE_none_iff (w : Nat) (bytes : List Nat) :
    takeFieldLE w bytes = none ↔ bytes.length < w := by
  unfold takeFieldLE
  by_cases h : bytes.length < w <;> simp [h]

/-- 大端取字段失败当且仅当剩余字节不足 `w` 字节。 -/
theorem takeFieldBE_none_iff (w : Nat) (bytes : List Nat) :
    takeFieldBE w bytes = none ↔ bytes.length < w := by
  unfold takeFieldBE
  by_cases h : bytes.length < w <;> simp [h]

/-- 剩余字节足够时，小端取字段成功且剩余部分长度恰少 `w`。 -/
theorem takeFieldLE_some_of_le (w : Nat) (bytes : List Nat) (h : w ≤ bytes.length) :
    ∃ v rest, takeFieldLE w bytes = some (v, rest) ∧
      rest.length = bytes.length - w := by
  unfold takeFieldLE
  have hnot : ¬ bytes.length < w := by omega
  simp only [hnot, ↓reduceIte]
  exact ⟨fromLE (takeN w bytes), dropN w bytes, rfl, dropN_length w bytes⟩

/-- 剩余字节足够时，大端取字段成功且剩余部分长度恰少 `w`。 -/
theorem takeFieldBE_some_of_le (w : Nat) (bytes : List Nat) (h : w ≤ bytes.length) :
    ∃ v rest, takeFieldBE w bytes = some (v, rest) ∧
      rest.length = bytes.length - w := by
  unfold takeFieldBE
  have hnot : ¬ bytes.length < w := by omega
  simp only [hnot, ↓reduceIte]
  exact ⟨fromBE (takeN w bytes), dropN w bytes, rfl, dropN_length w bytes⟩

/-- 小端取字段成功时，剩余字节长度恰为原长度减字段宽度。 -/
theorem takeFieldLE_some_length (w : Nat) (bytes : List Nat) (v : Nat) (rest : List Nat)
    (h : takeFieldLE w bytes = some (v, rest)) :
    w ≤ bytes.length ∧ rest.length = bytes.length - w := by
  unfold takeFieldLE at h
  by_cases hlen : bytes.length < w
  · simp [hlen] at h
  · simp only [hlen, ↓reduceIte, Option.some.injEq] at h
    rw [Prod.mk.injEq] at h
    rcases h with ⟨_, hrest⟩
    refine ⟨by omega, ?_⟩
    rw [← hrest, dropN_length]

/-- 大端取字段成功时，剩余字节长度恰为原长度减字段宽度。 -/
theorem takeFieldBE_some_length (w : Nat) (bytes : List Nat) (v : Nat) (rest : List Nat)
    (h : takeFieldBE w bytes = some (v, rest)) :
    w ≤ bytes.length ∧ rest.length = bytes.length - w := by
  unfold takeFieldBE at h
  by_cases hlen : bytes.length < w
  · simp [hlen] at h
  · simp only [hlen, ↓reduceIte, Option.some.injEq] at h
    rw [Prod.mk.injEq] at h
    rcases h with ⟨_, hrest⟩
    refine ⟨by omega, ?_⟩
    rw [← hrest, dropN_length]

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

/-- 小端字段流解码成功当且仅当字节数恰好等于宽度之和（无截断、无尾随）。 -/
theorem decodeFieldsLE_isSome_iff : ∀ (ws bytes : List Nat),
    (decodeFieldsLE ws bytes).isSome = true ↔ bytes.length = ws.sum := by
  intro ws
  induction ws with
  | nil =>
      intro bytes
      cases bytes with
      | nil => simp [decodeFieldsLE]
      | cons _ rest => simp [decodeFieldsLE]
  | cons w ws ih =>
      intro bytes
      by_cases hlen : bytes.length < w
      · have hnone : takeFieldLE w bytes = none := (takeFieldLE_none_iff w bytes).mpr hlen
        have hne : bytes.length ≠ w + ws.sum := by omega
        simp [decodeFieldsLE, hnone, hne]
      · have hge : w ≤ bytes.length := by omega
        rcases takeFieldLE_some_of_le w bytes hge with ⟨v, rest, hsome, hrest⟩
        have hsplit : bytes.length = w + rest.length := by omega
        simp only [decodeFieldsLE, hsome]
        cases hd : decodeFieldsLE ws rest with
        | none =>
            have hne_rest : rest.length ≠ ws.sum := by
              intro heq
              have hs := (ih rest).mpr heq
              rw [hd] at hs
              simp at hs
            have hne : bytes.length ≠ w + ws.sum := by omega
            simpa [List.sum_cons] using hne
        | some vs =>
            have heq_rest : rest.length = ws.sum := (ih rest).mp (by simp [hd])
            have heq : bytes.length = w + ws.sum := by omega
            simpa [List.sum_cons] using heq

/-- 大端字段流解码成功当且仅当字节数恰好等于宽度之和（无截断、无尾随）。 -/
theorem decodeFieldsBE_isSome_iff : ∀ (ws bytes : List Nat),
    (decodeFieldsBE ws bytes).isSome = true ↔ bytes.length = ws.sum := by
  intro ws
  induction ws with
  | nil =>
      intro bytes
      cases bytes with
      | nil => simp [decodeFieldsBE]
      | cons _ rest => simp [decodeFieldsBE]
  | cons w ws ih =>
      intro bytes
      by_cases hlen : bytes.length < w
      · have hnone : takeFieldBE w bytes = none := (takeFieldBE_none_iff w bytes).mpr hlen
        have hne : bytes.length ≠ w + ws.sum := by omega
        simp [decodeFieldsBE, hnone, hne]
      · have hge : w ≤ bytes.length := by omega
        rcases takeFieldBE_some_of_le w bytes hge with ⟨v, rest, hsome, hrest⟩
        have hsplit : bytes.length = w + rest.length := by omega
        simp only [decodeFieldsBE, hsome]
        cases hd : decodeFieldsBE ws rest with
        | none =>
            have hne_rest : rest.length ≠ ws.sum := by
              intro heq
              have hs := (ih rest).mpr heq
              rw [hd] at hs
              simp at hs
            have hne : bytes.length ≠ w + ws.sum := by omega
            simpa [List.sum_cons] using hne
        | some vs =>
            have heq_rest : rest.length = ws.sum := (ih rest).mp (by simp [hd])
            have heq : bytes.length = w + ws.sum := by omega
            simpa [List.sum_cons] using heq

/-- 小端字段流字节数不等于宽度之和时，解码必为 `none`。 -/
theorem decodeFieldsLE_none_of_length_ne (ws bytes : List Nat)
    (h : bytes.length ≠ ws.sum) : decodeFieldsLE ws bytes = none := by
  cases hd : decodeFieldsLE ws bytes with
  | none => rfl
  | some _ =>
      have hs : (decodeFieldsLE ws bytes).isSome = true := by simp [hd]
      exact False.elim (h ((decodeFieldsLE_isSome_iff ws bytes).mp hs))

/-- 大端字段流字节数不等于宽度之和时，解码必为 `none`。 -/
theorem decodeFieldsBE_none_of_length_ne (ws bytes : List Nat)
    (h : bytes.length ≠ ws.sum) : decodeFieldsBE ws bytes = none := by
  cases hd : decodeFieldsBE ws bytes with
  | none => rfl
  | some _ =>
      have hs : (decodeFieldsBE ws bytes).isSome = true := by simp [hd]
      exact False.elim (h ((decodeFieldsBE_isSome_iff ws bytes).mp hs))

/-- 小端字段流偏短（截断）时解码必为 `none`。 -/
theorem decodeFieldsLE_none_of_short (ws bytes : List Nat)
    (h : bytes.length < ws.sum) : decodeFieldsLE ws bytes = none :=
  decodeFieldsLE_none_of_length_ne ws bytes (by omega)

/-- 小端字段流偏长（尾随字节）时解码必为 `none`。 -/
theorem decodeFieldsLE_none_of_long (ws bytes : List Nat)
    (h : ws.sum < bytes.length) : decodeFieldsLE ws bytes = none :=
  decodeFieldsLE_none_of_length_ne ws bytes (by omega)

/-- 大端字段流偏短（截断）时解码必为 `none`。 -/
theorem decodeFieldsBE_none_of_short (ws bytes : List Nat)
    (h : bytes.length < ws.sum) : decodeFieldsBE ws bytes = none :=
  decodeFieldsBE_none_of_length_ne ws bytes (by omega)

/-- 大端字段流偏长（尾随字节）时解码必为 `none`。 -/
theorem decodeFieldsBE_none_of_long (ws bytes : List Nat)
    (h : ws.sum < bytes.length) : decodeFieldsBE ws bytes = none :=
  decodeFieldsBE_none_of_length_ne ws bytes (by omega)

/-- 小端字段流解码成功时，输出值个数等于字段个数，且输入长度等于宽度之和。 -/
theorem decodeFieldsLE_some_spec : ∀ (ws bytes vs : List Nat),
    decodeFieldsLE ws bytes = some vs →
    vs.length = ws.length ∧ bytes.length = ws.sum := by
  intro ws
  induction ws with
  | nil =>
      intro bytes vs h
      cases bytes with
      | nil =>
          have hvs : vs = [] := by simpa [decodeFieldsLE] using h
          subst vs
          simp
      | cons _ _ => simp [decodeFieldsLE] at h
  | cons w ws ih =>
      intro bytes vs h
      unfold decodeFieldsLE at h
      cases htake : takeFieldLE w bytes with
      | none =>
          simp [htake] at h
      | some p =>
          cases p with
          | mk v rest =>
              cases hrest : decodeFieldsLE ws rest with
              | none =>
                  simp [htake, hrest] at h
              | some vs' =>
                  simp [htake, hrest] at h
                  subst vs
                  have hspec := takeFieldLE_some_length w bytes v rest htake
                  have hrec := ih rest vs' hrest
                  constructor
                  · simp [hrec.1]
                  · simp only [List.sum_cons]
                    omega

/-- 大端字段流解码成功时，输出值个数等于字段个数，且输入长度等于宽度之和。 -/
theorem decodeFieldsBE_some_spec : ∀ (ws bytes vs : List Nat),
    decodeFieldsBE ws bytes = some vs →
    vs.length = ws.length ∧ bytes.length = ws.sum := by
  intro ws
  induction ws with
  | nil =>
      intro bytes vs h
      cases bytes with
      | nil =>
          have hvs : vs = [] := by simpa [decodeFieldsBE] using h
          subst vs
          simp
      | cons _ _ => simp [decodeFieldsBE] at h
  | cons w ws ih =>
      intro bytes vs h
      unfold decodeFieldsBE at h
      cases htake : takeFieldBE w bytes with
      | none =>
          simp [htake] at h
      | some p =>
          cases p with
          | mk v rest =>
              cases hrest : decodeFieldsBE ws rest with
              | none =>
                  simp [htake, hrest] at h
              | some vs' =>
                  simp [htake, hrest] at h
                  subst vs
                  have hspec := takeFieldBE_some_length w bytes v rest htake
                  have hrec := ih rest vs' hrest
                  constructor
                  · simp [hrec.1]
                  · simp only [List.sum_cons]
                    omega

/-- `YLA1` 前缀字段宽度列表（magic 4、version/format/channels/reserved 各 1、
sample_rate 4、samples 2、frame_index 4、payload_len 4）。 -/
def yla1PrefixWidths : List Nat := [4, 1, 1, 1, 1, 4, 2, 4, 4]

/-- `YLA1` 前缀字段宽度之和。 -/
def yla1PrefixBytes : Nat := 4 + 1 + 1 + 1 + 1 + 4 + 2 + 4 + 4

/-- `YLA1` 固定头部总长度：前缀加 CRC32(4)。 -/
def yla1HeaderBytes : Nat := yla1PrefixBytes + 4

/-- `YLA1` 固定头部字段宽度列表：前缀 9 个字段加 CRC32(4)。 -/
def yla1HeaderWidths : List Nat := yla1PrefixWidths ++ [4]

/-- 前缀宽度列表求和等于 22。 -/
theorem yla1_prefix_widths_sum : yla1PrefixWidths.sum = 22 := by decide

/-- 前缀宽度和等于 22。 -/
theorem yla1_prefix_bytes_eq : yla1PrefixBytes = 22 := by decide

/-- 固定头部总长度等于 26。 -/
theorem yla1_header_bytes_eq : yla1HeaderBytes = 26 := by decide

/-- 头部字段宽度之和等于 26。 -/
theorem yla1_header_widths_sum : yla1HeaderWidths.sum = 26 := by decide

/-- 头部总字节数与字段宽度之和一致。 -/
theorem yla1_header_bytes_eq_widths_sum : yla1HeaderBytes = yla1HeaderWidths.sum := by
  decide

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

/-- 累计偏移列表的长度 = 字段数 + 1（含起点 0）。 -/
theorem fieldOffsets_length : ∀ (ws : List Nat), (fieldOffsets ws).length = ws.length + 1 := by
  intro ws
  induction ws with
  | nil => rfl
  | cons w ws ih =>
      simp [fieldOffsets, ih]

/-- `YLA1` 前缀各字段的累计偏移（EOF 为 22）。 -/
theorem yla1_prefix_offsets_eq :
    fieldOffsets yla1PrefixWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22] := by decide

/-- `YLA1` 固定头部（含 CRC32）的累计偏移（EOF 为 26）。 -/
theorem yla1_header_offsets_eq :
    fieldOffsets yla1HeaderWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22, 26] := by decide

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

/-- 从字节表头部解析 `YLA1` 固定头部字段：不足 26 字节拒绝，否则只切前 26 字节按字段宽度解码。 -/
def parseYla1Header (bytes : List Nat) : Option (List Nat) :=
  if bytes.length < yla1HeaderBytes then none
  else decodeFieldsLE yla1HeaderWidths (takeN yla1HeaderBytes bytes)

/-- 输入短于 26 字节时，头部解析必然拒绝。 -/
theorem parseYla1Header_none_of_short (bytes : List Nat)
    (h : bytes.length < yla1HeaderBytes) : parseYla1Header bytes = none := by
  unfold parseYla1Header
  simp [h]

/-- 头部解析成功当且仅当输入至少 26 字节（对应 `read_header` 的长度预检）。 -/
theorem parseYla1Header_isSome_iff (bytes : List Nat) :
    (parseYla1Header bytes).isSome = true ↔ yla1HeaderBytes ≤ bytes.length := by
  unfold parseYla1Header
  by_cases h : bytes.length < yla1HeaderBytes
  · have hnot : ¬ yla1HeaderBytes ≤ bytes.length := by omega
    simp [h, hnot]
  · have hge : yla1HeaderBytes ≤ bytes.length := by omega
    have htake : (takeN yla1HeaderBytes bytes).length = yla1HeaderBytes :=
      takeN_length_of_le yla1HeaderBytes bytes hge
    have hiff := decodeFieldsLE_isSome_iff yla1HeaderWidths (takeN yla1HeaderBytes bytes)
    simp only [h, ↓reduceIte]
    rw [hiff, htake]
    have hsum : yla1HeaderBytes = yla1HeaderWidths.sum := yla1_header_bytes_eq_widths_sum
    exact ⟨fun _ => hge, fun _ => hsum⟩

/-- 合法 10 字段（YLA1 前缀 + CRC32）的小端字节串后接任意负载时，头部解析能逐字段还原；
对应 `read_header` 只取前 26 字节并忽略后续字节。 -/
theorem parseYla1Header_encode (fs : List (Nat × Nat)) (rest : List Nat)
    (hwidth : fs.map Prod.fst = yla1HeaderWidths)
    (hbound : ∀ p ∈ fs, p.2 < 256 ^ p.1) :
    parseYla1Header (encodeFieldsLE fs ++ rest) = some (fs.map Prod.snd) := by
  unfold parseYla1Header
  have hlen : (encodeFieldsLE fs).length = yla1HeaderBytes := by
    rw [encodeFieldsLE_length, hwidth, yla1_header_widths_sum, yla1_header_bytes_eq]
  have hnot : ¬ (encodeFieldsLE fs ++ rest).length < yla1HeaderBytes := by
    rw [List.length_append, hlen]
    omega
  simp only [hnot, ↓reduceIte]
  have htake : takeN yla1HeaderBytes (encodeFieldsLE fs ++ rest) = encodeFieldsLE fs := by
    have h1 := takeN_append_length (encodeFieldsLE fs) rest
    rw [hlen] at h1
    exact h1
  rw [htake, ← hwidth]
  exact decodeFieldsLE_encode fs hbound

/-! ## `YLA1` 头部校验顺序与错误变体模型

对 `yue_codec::lossy_wire` / `LossyDecoder` 的错误路径给出整数模型：
`read_header` 的长度预检先于一切字段校验；字段校验按
magic → version → format → reserved → config 的顺序短路；随后是
`check_packet_len`（溢出/截断先于尾随）与 CRC 校验。该模型只描述顺序与变体，
不计算 CRC32 数值，也不建模 `FrameError::Backend`/`OutOfOrder`/`WrongFrameSize`。 -/

/-- `YLA1` 头部校验可能返回的错误变体（与 Rust `FrameError` 的相关变体对应）。 -/
inductive WireError where
  | truncated (expected got : Nat)
  | trailingBytes (expected got : Nat)
  | badMagic
  | badVersion (got : Nat)
  | badFormat (got : Nat)
  | badReserved (got : Nat)
  | configMismatch
  | badCrc (expected got : Nat)
  deriving DecidableEq, Repr

/-- 解析出的 `YLA1` 头部字段（整数模型）。 -/
structure WireHeader where
  magic : List Nat
  version : Nat
  format : Nat
  channels : Nat
  reserved : Nat
  sampleRate : Nat
  samplesPerChannel : Nat
  frameIndex : Nat
  payloadLen : Nat
  crc : Nat
  deriving DecidableEq, Repr

/-- 解码器配置中参与头部一致性校验的三个字段。 -/
structure WireConfig where
  channels : Nat
  sampleRate : Nat
  samplesPerChannel : Nat
  deriving DecidableEq, Repr

/-- `YLA1` 魔数 `"YLA1"` 的字节表。 -/
def yla1Magic : List Nat := [89, 76, 65, 49]

/-- 从偏移 `i` 读取一个字节（小端字段的特例）。 -/
def wireByteAt (bytes : List Nat) (i : Nat) : Nat :=
  fromLE (takeN 1 (dropN i bytes))

/-- 从偏移 `i` 读取 `w` 字节的小端整数字段。 -/
def wireWordAt (bytes : List Nat) (i w : Nat) : Nat :=
  fromLE (takeN w (dropN i bytes))

/-- 按文档固定偏移从原始字节表抽取 `YLA1` 头部 10 个字段。 -/
def wireHeaderOfBytes (bytes : List Nat) : WireHeader := {
  magic := takeN 4 bytes,
  version := wireByteAt bytes 4,
  format := wireByteAt bytes 5,
  channels := wireByteAt bytes 6,
  reserved := wireByteAt bytes 7,
  sampleRate := wireWordAt bytes 8 4,
  samplesPerChannel := wireWordAt bytes 12 2,
  frameIndex := wireWordAt bytes 14 4,
  payloadLen := wireWordAt bytes 18 4,
  crc := wireWordAt bytes 22 4
}

/-- `read_header` 的模型：先检查输入至少 26 字节，再按文档偏移取 10 个字段。 -/
def parseWireHeader (bytes : List Nat) : Except WireError WireHeader :=
  if bytes.length < yla1HeaderBytes then
    .error (.truncated yla1HeaderBytes bytes.length)
  else
    .ok (wireHeaderOfBytes bytes)

/-- 输入不足 26 字节时，`read_header` 模型返回精确的 `Truncated { expected := 26, got := len }`。 -/
theorem parseWireHeader_error_of_short (bytes : List Nat)
    (h : bytes.length < yla1HeaderBytes) :
    parseWireHeader bytes = .error (.truncated yla1HeaderBytes bytes.length) := by
  unfold parseWireHeader
  simp [h]

/-- 输入至少 26 字节时，`read_header` 模型必定成功解析出头部。 -/
theorem parseWireHeader_ok_of_ge (bytes : List Nat)
    (h : yla1HeaderBytes ≤ bytes.length) :
    ∃ hdr, parseWireHeader bytes = .ok hdr := by
  unfold parseWireHeader
  have hnot : ¬ bytes.length < yla1HeaderBytes := by omega
  simp [hnot]

/-- `read_header` 模型成功当且仅当输入长度至少 26 字节。 -/
theorem parseWireHeader_isOk_iff (bytes : List Nat) :
    (∃ hdr, parseWireHeader bytes = .ok hdr) ↔ yla1HeaderBytes ≤ bytes.length := by
  constructor
  · intro hok
    rcases hok with ⟨hdr, hhdr⟩
    unfold parseWireHeader at hhdr
    by_cases hshort : bytes.length < yla1HeaderBytes
    · simp [hshort] at hhdr
    · omega
  · intro hge
    exact parseWireHeader_ok_of_ge bytes hge

/-- 输入至少 26 字节时，`read_header` 等价于按固定偏移抽出的 `wireHeaderOfBytes`。 -/
theorem parseWireHeader_eq_ok_of_ge (bytes : List Nat)
    (h : yla1HeaderBytes ≤ bytes.length) :
    parseWireHeader bytes = .ok (wireHeaderOfBytes bytes) := by
  unfold parseWireHeader
  have hnot : ¬ bytes.length < yla1HeaderBytes := by omega
  simp [hnot]

/-- 字节偏移精化：`wireHeaderOfBytes` 的 10 个字段逐一等于按
`fieldOffsets yla1HeaderWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22, 26]`
的起点与 `yla1HeaderWidths = [4, 1, 1, 1, 1, 4, 2, 4, 4, 4]` 的宽度切出的
小端值（`magic` 保留原始 4 字节）。 -/
theorem wireHeaderOfBytes_fields_at_offsets (bytes : List Nat) :
    let h := wireHeaderOfBytes bytes
    h.magic = takeN 4 bytes ∧
    h.version = fromLE (takeN 1 (dropN 4 bytes)) ∧
    h.format = fromLE (takeN 1 (dropN 5 bytes)) ∧
    h.channels = fromLE (takeN 1 (dropN 6 bytes)) ∧
    h.reserved = fromLE (takeN 1 (dropN 7 bytes)) ∧
    h.sampleRate = fromLE (takeN 4 (dropN 8 bytes)) ∧
    h.samplesPerChannel = fromLE (takeN 2 (dropN 12 bytes)) ∧
    h.frameIndex = fromLE (takeN 4 (dropN 14 bytes)) ∧
    h.payloadLen = fromLE (takeN 4 (dropN 18 bytes)) ∧
    h.crc = fromLE (takeN 4 (dropN 22 bytes)) := by
  simp [wireHeaderOfBytes, wireByteAt, wireWordAt]

/-- `wireHeaderOfBytes` 的字段偏移与宽度表和 `fieldOffsets` 常量一致。 -/
theorem wireHeaderOfBytes_offsets_match_table :
    fieldOffsets yla1HeaderWidths = [0, 4, 5, 6, 7, 8, 12, 14, 18, 22, 26] ∧
      yla1HeaderWidths = [4, 1, 1, 1, 1, 4, 2, 4, 4, 4] := by
  constructor
  · exact yla1_header_offsets_eq
  · decide

/-- 魔数校验：合法返回 `none`，否则返回 `BadMagic`。 -/
def checkMagic (h : WireHeader) : Option WireError :=
  if h.magic = yla1Magic then none else some .badMagic

/-- 版本校验：只接受版本 1。 -/
def checkVersion (h : WireHeader) : Option WireError :=
  if h.version = 1 then none else some (.badVersion h.version)

/-- 格式号校验：与解码器期待的后端格式号一致才算通过。 -/
def checkFormat (expected : Nat) (h : WireHeader) : Option WireError :=
  if h.format = expected then none else some (.badFormat h.format)

/-- 保留字节校验：必须为 0。 -/
def checkReserved (h : WireHeader) : Option WireError :=
  if h.reserved = 0 then none else some (.badReserved h.reserved)

/-- 配置校验：声道数、采样率、每声道样本数三者同时一致。 -/
def checkConfig (cfg : WireConfig) (h : WireHeader) : Option WireError :=
  if h.channels = cfg.channels ∧ h.sampleRate = cfg.sampleRate ∧
      h.samplesPerChannel = cfg.samplesPerChannel then
    none
  else
    some .configMismatch

/-- 头部字段校验入口：magic → version → format → reserved → config 短路顺序。 -/
def validateHeader (cfg : WireConfig) (expectedFormat : Nat) (h : WireHeader) :
    Option WireError :=
  match checkMagic h with
  | some e => some e
  | none =>
      match checkVersion h with
      | some e => some e
      | none =>
          match checkFormat expectedFormat h with
          | some e => some e
          | none =>
              match checkReserved h with
              | some e => some e
              | none => checkConfig cfg h

/-- 魔数错误优先级最高：魔数不合法时，其余字段任意也返回 `BadMagic`。 -/
theorem validateHeader_bad_magic (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) (hm : h.magic ≠ yla1Magic) :
    validateHeader cfg expectedFormat h = some .badMagic := by
  simp [validateHeader, checkMagic, hm]

/-- 魔数合法但版本不合法时，返回带实际版本的 `BadVersion`。 -/
theorem validateHeader_bad_version (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) (hm : h.magic = yla1Magic) (hv : h.version ≠ 1) :
    validateHeader cfg expectedFormat h = some (.badVersion h.version) := by
  simp [validateHeader, checkMagic, checkVersion, hm, hv]

/-- 魔数与版本合法但格式号不匹配时，返回带实际格式号的 `BadFormat`。 -/
theorem validateHeader_bad_format (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format ≠ expectedFormat) :
    validateHeader cfg expectedFormat h = some (.badFormat h.format) := by
  simp [validateHeader, checkMagic, checkVersion, checkFormat, hm, hv, hf]

/-- 前三个字段合法但保留字节非零时，返回 `BadReserved`。 -/
theorem validateHeader_bad_reserved (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format = expectedFormat) (hr : h.reserved ≠ 0) :
    validateHeader cfg expectedFormat h = some (.badReserved h.reserved) := by
  simp [validateHeader, checkMagic, checkVersion, checkFormat, checkReserved, hm, hv, hf, hr]

/-- 前四个字段合法但配置不一致时，返回 `ConfigMismatch`。 -/
theorem validateHeader_bad_config (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format = expectedFormat) (hr : h.reserved = 0)
    (hc : ¬ (h.channels = cfg.channels ∧ h.sampleRate = cfg.sampleRate ∧
      h.samplesPerChannel = cfg.samplesPerChannel)) :
    validateHeader cfg expectedFormat h = some .configMismatch := by
  simp [validateHeader, checkMagic, checkVersion, checkFormat, checkReserved,
    checkConfig, hm, hv, hf, hr, hc]

/-- 头部校验通过当且仅当五个字段检查全部通过。 -/
theorem validateHeader_none_iff (cfg : WireConfig) (expectedFormat : Nat)
    (h : WireHeader) :
    validateHeader cfg expectedFormat h = none ↔
      h.magic = yla1Magic ∧ h.version = 1 ∧ h.format = expectedFormat ∧
        h.reserved = 0 ∧ h.channels = cfg.channels ∧
        h.sampleRate = cfg.sampleRate ∧
        h.samplesPerChannel = cfg.samplesPerChannel := by
  unfold validateHeader checkMagic checkVersion checkFormat checkReserved checkConfig
  by_cases hm : h.magic = yla1Magic
  · by_cases hv : h.version = 1
    · by_cases hf : h.format = expectedFormat
      · by_cases hr : h.reserved = 0
        · by_cases hc : h.channels = cfg.channels ∧ h.sampleRate = cfg.sampleRate ∧
              h.samplesPerChannel = cfg.samplesPerChannel
          · rcases hc with ⟨hc1, hc2, hc3⟩
            simp [hm, hv, hf, hr, hc1, hc2, hc3]
          · simp [hm, hv, hf, hr, hc]
        · simp [hm, hv, hf, hr]
      · simp [hm, hv, hf]
    · simp [hm, hv]
  · simp [hm]

/-- CRC 校验模型：相等返回 `none`，否则返回带期望值与实际值的 `BadCrc`。 -/
def checkCrc (expected actual : Nat) : Option WireError :=
  if expected = actual then none else some (.badCrc expected actual)

/-- CRC 校验通过当且仅当期望值等于实际值。 -/
theorem checkCrc_none_iff (expected actual : Nat) :
    checkCrc expected actual = none ↔ expected = actual := by
  unfold checkCrc
  by_cases h : expected = actual <;> simp [h]

/-- CRC 期望值不等于实际值时返回 `BadCrc expected actual`。 -/
theorem checkCrc_some_of_ne (expected actual : Nat) (h : expected ≠ actual) :
    checkCrc expected actual = some (.badCrc expected actual) := by
  unfold checkCrc
  simp [h]

/-- 数据包长度校验模型：`maxWord` 抽象平台 `usize` 上界。 -/
def checkPacketLen (maxWord packetLen payloadLen : Nat) : Except WireError Nat :=
  if maxWord < yla1HeaderBytes + payloadLen then
    .error (.truncated maxWord packetLen)
  else if packetLen < yla1HeaderBytes + payloadLen then
    .error (.truncated (yla1HeaderBytes + payloadLen) packetLen)
  else if yla1HeaderBytes + payloadLen < packetLen then
    .error (.trailingBytes (yla1HeaderBytes + payloadLen) packetLen)
  else
    .ok (yla1HeaderBytes + payloadLen)

/-- `26 + payload_len` 超过平台字长上限（加法溢出）时返回 `Truncated`。 -/
theorem checkPacketLen_overflow_truncated (maxWord packetLen payloadLen : Nat)
    (h : maxWord < yla1HeaderBytes + payloadLen) :
    checkPacketLen maxWord packetLen payloadLen =
      .error (.truncated maxWord packetLen) := by
  unfold checkPacketLen
  simp [h]

/-- 未溢出但包短于声明总长时返回精确的 `Truncated`。 -/
theorem checkPacketLen_short_truncated (maxWord packetLen payloadLen : Nat)
    (hmax : yla1HeaderBytes + payloadLen ≤ maxWord)
    (hshort : packetLen < yla1HeaderBytes + payloadLen) :
    checkPacketLen maxWord packetLen payloadLen =
      .error (.truncated (yla1HeaderBytes + payloadLen) packetLen) := by
  unfold checkPacketLen
  have hnot : ¬ maxWord < yla1HeaderBytes + payloadLen := by omega
  simp [hnot, hshort]

/-- 未溢出且包长于声明总长时返回精确的 `TrailingBytes`。 -/
theorem checkPacketLen_long_trailing (maxWord packetLen payloadLen : Nat)
    (hmax : yla1HeaderBytes + payloadLen ≤ maxWord)
    (hlong : yla1HeaderBytes + payloadLen < packetLen) :
    checkPacketLen maxWord packetLen payloadLen =
      .error (.trailingBytes (yla1HeaderBytes + payloadLen) packetLen) := by
  unfold checkPacketLen
  have hnot1 : ¬ maxWord < yla1HeaderBytes + payloadLen := by omega
  have hnot2 : ¬ packetLen < yla1HeaderBytes + payloadLen := by omega
  simp [hnot1, hnot2, hlong]

/-- 未溢出且包长恰好等于声明总长时返回总长。 -/
theorem checkPacketLen_ok (maxWord packetLen payloadLen : Nat)
    (hmax : yla1HeaderBytes + payloadLen ≤ maxWord)
    (heq : packetLen = yla1HeaderBytes + payloadLen) :
    checkPacketLen maxWord packetLen payloadLen =
      .ok (yla1HeaderBytes + payloadLen) := by
  unfold checkPacketLen
  have hnot1 : ¬ maxWord < yla1HeaderBytes + payloadLen := by omega
  have hnot2 : ¬ packetLen < yla1HeaderBytes + payloadLen := by omega
  have hnot3 : ¬ yla1HeaderBytes + payloadLen < packetLen := by omega
  simp [hnot1, hnot2, hnot3]

/-- 长度校验成功当且仅当无溢出、包长恰为 `26 + payload_len` 且返回该总长。 -/
theorem checkPacketLen_ok_iff (maxWord packetLen payloadLen total : Nat) :
    checkPacketLen maxWord packetLen payloadLen = .ok total ↔
      yla1HeaderBytes + payloadLen ≤ maxWord ∧
        packetLen = yla1HeaderBytes + payloadLen ∧
        total = yla1HeaderBytes + payloadLen := by
  constructor
  · intro h
    unfold checkPacketLen at h
    by_cases hmax : maxWord < yla1HeaderBytes + payloadLen
    · simp [hmax] at h
    · by_cases hshort : packetLen < yla1HeaderBytes + payloadLen
      · simp [hmax, hshort] at h
      · by_cases hlong : yla1HeaderBytes + payloadLen < packetLen
        · simp [hmax, hshort, hlong] at h
        · have hpacket : packetLen = yla1HeaderBytes + payloadLen := by omega
          have hle : yla1HeaderBytes + payloadLen ≤ maxWord := by omega
          simp only [hmax, hshort, hlong, ↓reduceIte, Except.ok.injEq] at h
          exact ⟨hle, hpacket, h.symm⟩
  · intro h
    rcases h with ⟨hmax, hpacket, htotal⟩
    subst htotal
    exact checkPacketLen_ok maxWord packetLen payloadLen hmax hpacket

/-- 完整数据包校验模型：头部字段顺序 → 长度 → CRC。 -/
def validatePacket (maxWord : Nat) (cfg : WireConfig) (expectedFormat packetLen actualCrc : Nat)
    (h : WireHeader) : Except WireError Nat :=
  match validateHeader cfg expectedFormat h with
  | some e => .error e
  | none =>
      match checkPacketLen maxWord packetLen h.payloadLen with
      | .error e => .error e
      | .ok total =>
          match checkCrc h.crc actualCrc with
          | some e => .error e
          | none => .ok total

/-- 魔数错误仍然先于长度与 CRC 返回。 -/
theorem validatePacket_magic_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hm : h.magic ≠ yla1Magic) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error .badMagic := by
  unfold validatePacket
  rw [validateHeader_bad_magic cfg expectedFormat h hm]

/-- 魔数合法时，版本错误先于格式、保留字节、配置、长度与 CRC。 -/
theorem validatePacket_version_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hm : h.magic = yla1Magic) (hv : h.version ≠ 1) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error (.badVersion h.version) := by
  unfold validatePacket
  rw [validateHeader_bad_version cfg expectedFormat h hm hv]

/-- 魔数与版本合法时，格式错误先于其余校验。 -/
theorem validatePacket_format_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format ≠ expectedFormat) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error (.badFormat h.format) := by
  unfold validatePacket
  rw [validateHeader_bad_format cfg expectedFormat h hm hv hf]

/-- 前三项合法时，保留字节错误先于配置、长度与 CRC。 -/
theorem validatePacket_reserved_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format = expectedFormat) (hr : h.reserved ≠ 0) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error (.badReserved h.reserved) := by
  unfold validatePacket
  rw [validateHeader_bad_reserved cfg expectedFormat h hm hv hf hr]

/-- 前四项合法时，配置不一致先于长度与 CRC。 -/
theorem validatePacket_config_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hm : h.magic = yla1Magic) (hv : h.version = 1)
    (hf : h.format = expectedFormat) (hr : h.reserved = 0)
    (hc : ¬ (h.channels = cfg.channels ∧ h.sampleRate = cfg.sampleRate ∧
      h.samplesPerChannel = cfg.samplesPerChannel)) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error .configMismatch := by
  unfold validatePacket
  rw [validateHeader_bad_config cfg expectedFormat h hm hv hf hr hc]

/-- 头部全合法时，长度截断（含溢出）先于 CRC 返回。 -/
theorem validatePacket_truncated_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader) (e : WireError)
    (hok : validateHeader cfg expectedFormat h = none)
    (hlen : checkPacketLen maxWord packetLen h.payloadLen = .error e) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h = .error e := by
  unfold validatePacket
  rw [hok]
  simp [hlen]

/-- 头部全合法时，尾随字节错误先于 CRC 返回。 -/
theorem validatePacket_trailing_priority (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hok : validateHeader cfg expectedFormat h = none)
    (hlong : yla1HeaderBytes + h.payloadLen ≤ maxWord ∧
      yla1HeaderBytes + h.payloadLen < packetLen) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error (.trailingBytes (yla1HeaderBytes + h.payloadLen) packetLen) := by
  unfold validatePacket
  rw [hok]
  rw [checkPacketLen_long_trailing maxWord packetLen h.payloadLen hlong.1 hlong.2]

/-- 头部与长度都合法但 CRC 不匹配时，返回带期望/实际值的 `BadCrc`。 -/
theorem validatePacket_bad_crc (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hok : validateHeader cfg expectedFormat h = none)
    (hl : checkPacketLen maxWord packetLen h.payloadLen =
      .ok (yla1HeaderBytes + h.payloadLen))
    (hcrc : h.crc ≠ actualCrc) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .error (.badCrc h.crc actualCrc) := by
  unfold validatePacket
  rw [hok, hl]
  unfold checkCrc
  simp [hcrc]

/-- 全部校验通过时返回 `26 + payload_len`。 -/
theorem validatePacket_ok_of_all (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (h : WireHeader)
    (hok : validateHeader cfg expectedFormat h = none)
    (hpacket : packetLen = yla1HeaderBytes + h.payloadLen)
    (hmax : yla1HeaderBytes + h.payloadLen ≤ maxWord)
    (hcrc : h.crc = actualCrc) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h =
      .ok (yla1HeaderBytes + h.payloadLen) := by
  unfold validatePacket
  rw [hok]
  rw [checkPacketLen_ok maxWord packetLen h.payloadLen hmax hpacket]
  unfold checkCrc
  simp [hcrc]

/-- 完整校验成功当且仅当头部五项、长度、CRC 全部合法且返回声明总长。 -/
theorem validatePacket_ok_iff (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc total : Nat) (h : WireHeader) :
    validatePacket maxWord cfg expectedFormat packetLen actualCrc h = .ok total ↔
      h.magic = yla1Magic ∧ h.version = 1 ∧ h.format = expectedFormat ∧
        h.reserved = 0 ∧ h.channels = cfg.channels ∧
        h.sampleRate = cfg.sampleRate ∧
        h.samplesPerChannel = cfg.samplesPerChannel ∧
        yla1HeaderBytes + h.payloadLen ≤ maxWord ∧
        packetLen = yla1HeaderBytes + h.payloadLen ∧
        h.crc = actualCrc ∧
        total = yla1HeaderBytes + h.payloadLen := by
  constructor
  · intro hmain
    unfold validatePacket at hmain
    cases hh : validateHeader cfg expectedFormat h with
    | some e => simp [hh] at hmain
    | none =>
        cases hl : checkPacketLen maxWord packetLen h.payloadLen with
        | error e => simp [hh, hl] at hmain
        | ok got =>
            cases hc : checkCrc h.crc actualCrc with
            | some e => simp [hh, hl, hc] at hmain
            | none =>
                have hgot : got = total := by
                  simpa [hh, hl, hc] using hmain
                have hhok := (validateHeader_none_iff cfg expectedFormat h).mp hh
                have hlok :=
                  (checkPacketLen_ok_iff maxWord packetLen h.payloadLen got).mp hl
                have hcok := (checkCrc_none_iff h.crc actualCrc).mp hc
                rcases hhok with ⟨hm, hver, hf, hr, hc1, hc2, hc3⟩
                rcases hlok with ⟨hmax, hpacket, htotal'⟩
                refine ⟨hm, hver, hf, hr, hc1, hc2, hc3, hmax, hpacket, hcok, ?_⟩
                omega
  · intro hall
    rcases hall with ⟨hm, hver, hf, hr, hc1, hc2, hc3, hmax, hpacket, hcrc, htotal⟩
    have hok : validateHeader cfg expectedFormat h = none :=
      (validateHeader_none_iff cfg expectedFormat h).mpr ⟨hm, hver, hf, hr, hc1, hc2, hc3⟩
    rw [htotal]
    exact validatePacket_ok_of_all maxWord cfg expectedFormat packetLen actualCrc h
      hok hpacket hmax hcrc

/-- `read_header` + 完整校验的串联模型：长度预检 → 字段抽取 → 字段校验 → 长度 → CRC。 -/
def parseAndValidate (maxWord : Nat) (cfg : WireConfig) (expectedFormat packetLen actualCrc : Nat)
    (bytes : List Nat) : Except WireError (WireHeader × Nat) :=
  match parseWireHeader bytes with
  | .error e => .error e
  | .ok hdr =>
      match validatePacket maxWord cfg expectedFormat packetLen actualCrc hdr with
      | .error e => .error e
      | .ok total => .ok (hdr, total)

/-- 输入不足 26 字节时，长度预检先于任何字段校验，精确返回 `Truncated 26 len`。 -/
theorem parseAndValidate_short_truncated (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (h : bytes.length < yla1HeaderBytes) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.truncated yla1HeaderBytes bytes.length) := by
  unfold parseAndValidate
  rw [parseWireHeader_error_of_short bytes h]

/-- 串联校验成功当且仅当头部解析成功且完整校验成功。 -/
theorem parseAndValidate_isOk_iff (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat) :
    (∃ result, parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
        .ok result) ↔
      ∃ hdr total, parseWireHeader bytes = .ok hdr ∧
        validatePacket maxWord cfg expectedFormat packetLen actualCrc hdr = .ok total := by
  unfold parseAndValidate
  cases hp : parseWireHeader bytes with
  | error e => simp
  | ok hdr =>
      cases hv : validatePacket maxWord cfg expectedFormat packetLen actualCrc hdr with
      | error e => simp [hv]
      | ok total => simp [hv]

/-- 输入至少 26 字节时，`parseAndValidate` 先按固定偏移解析头部，再做完整校验。 -/
theorem parseAndValidate_of_ge (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (h : yla1HeaderBytes ≤ bytes.length) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      match validatePacket maxWord cfg expectedFormat packetLen actualCrc
        (wireHeaderOfBytes bytes) with
      | .error e => .error e
      | .ok total => .ok (wireHeaderOfBytes bytes, total) := by
  unfold parseAndValidate
  rw [parseWireHeader_eq_ok_of_ge bytes h]

/-- 字节级头部五项校验全通过当且仅当原始字节在固定偏移处的五个字段全合法。 -/
theorem validateHeader_wireHeaderOfBytes_none_iff (cfg : WireConfig)
    (expectedFormat : Nat) (bytes : List Nat) :
    validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none ↔
      takeN 4 bytes = yla1Magic ∧ wireByteAt bytes 4 = 1 ∧
        wireByteAt bytes 5 = expectedFormat ∧ wireByteAt bytes 7 = 0 ∧
        wireByteAt bytes 6 = cfg.channels ∧
        wireWordAt bytes 8 4 = cfg.sampleRate ∧
        wireWordAt bytes 12 2 = cfg.samplesPerChannel := by
  rw [validateHeader_none_iff]
  simp [wireHeaderOfBytes]

/-- 原始字节至少 26 字节且偏移 0 的 4 字节不是 `YLA1`：魔数错误最先返回。 -/
theorem parseAndValidate_bad_magic_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length) (hm : takeN 4 bytes ≠ yla1Magic) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error .badMagic := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_magic_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) (by simpa [wireHeaderOfBytes] using hm)]

/-- 魔数合法但偏移 4 的版本字节不为 1：版本错误先于其余字段返回。 -/
theorem parseAndValidate_bad_version_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length) (hm : takeN 4 bytes = yla1Magic)
    (hv : wireByteAt bytes 4 ≠ 1) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.badVersion (wireByteAt bytes 4)) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_version_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) (by simpa [wireHeaderOfBytes] using hm)
    (by simpa [wireHeaderOfBytes] using hv)]
  rfl

/-- 魔数与版本合法但偏移 5 的格式字节不匹配：格式错误先于其余校验返回。 -/
theorem parseAndValidate_bad_format_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length) (hm : takeN 4 bytes = yla1Magic)
    (hv : wireByteAt bytes 4 = 1) (hf : wireByteAt bytes 5 ≠ expectedFormat) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.badFormat (wireByteAt bytes 5)) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_format_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) (by simpa [wireHeaderOfBytes] using hm)
    (by simpa [wireHeaderOfBytes] using hv)
    (by simpa [wireHeaderOfBytes] using hf)]
  rfl

/-- 前三项合法但偏移 7 的保留字节非零：保留字节错误先于配置、长度与 CRC 返回。 -/
theorem parseAndValidate_bad_reserved_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length) (hm : takeN 4 bytes = yla1Magic)
    (hv : wireByteAt bytes 4 = 1) (hf : wireByteAt bytes 5 = expectedFormat)
    (hr : wireByteAt bytes 7 ≠ 0) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.badReserved (wireByteAt bytes 7)) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_reserved_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) (by simpa [wireHeaderOfBytes] using hm)
    (by simpa [wireHeaderOfBytes] using hv)
    (by simpa [wireHeaderOfBytes] using hf)
    (by simpa [wireHeaderOfBytes] using hr)]
  rfl

/-- 前四项合法但偏移 6/8/12 的配置字段与解码器配置不一致：配置错误先于长度与 CRC 返回。 -/
theorem parseAndValidate_config_mismatch_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length) (hm : takeN 4 bytes = yla1Magic)
    (hv : wireByteAt bytes 4 = 1) (hf : wireByteAt bytes 5 = expectedFormat)
    (hr : wireByteAt bytes 7 = 0)
    (hc : ¬ (wireByteAt bytes 6 = cfg.channels ∧
      wireWordAt bytes 8 4 = cfg.sampleRate ∧
      wireWordAt bytes 12 2 = cfg.samplesPerChannel)) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error .configMismatch := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_config_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) (by simpa [wireHeaderOfBytes] using hm)
    (by simpa [wireHeaderOfBytes] using hv)
    (by simpa [wireHeaderOfBytes] using hf)
    (by simpa [wireHeaderOfBytes] using hr)]
  simpa [wireHeaderOfBytes] using hc

/-- 头部字节五项全合法时，长度截断（含溢出）先于 CRC 返回。 -/
theorem parseAndValidate_truncated_priority_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat) (e : WireError)
    (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hlen : checkPacketLen maxWord packetLen (wireWordAt bytes 18 4) = .error e) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes = .error e := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_truncated_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) e hok hlen]

/-- 头部字节五项全合法时，尾随字节错误先于 CRC 返回。 -/
theorem parseAndValidate_trailing_priority_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hlong : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord ∧
      yla1HeaderBytes + wireWordAt bytes 18 4 < packetLen) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.trailingBytes (yla1HeaderBytes + wireWordAt bytes 18 4) packetLen) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_trailing_priority maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) hok hlong]
  rfl

/-- 头部与长度都合法但偏移 22 的 CRC 与重算值不一致：返回 `BadCrc`。 -/
theorem parseAndValidate_bad_crc_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hl : checkPacketLen maxWord packetLen (wireWordAt bytes 18 4) =
      .ok (yla1HeaderBytes + wireWordAt bytes 18 4))
    (hcrc : wireWordAt bytes 22 4 ≠ actualCrc) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .error (.badCrc (wireWordAt bytes 22 4) actualCrc) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_bad_crc maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) hok hl hcrc]
  rfl

/-- 字节级全部校验通过时，返回解析出的头部与声明总长 `26 + payload_len`。 -/
theorem parseAndValidate_ok_of_bytes (maxWord : Nat) (cfg : WireConfig)
    (expectedFormat packetLen actualCrc : Nat) (bytes : List Nat)
    (hge : yla1HeaderBytes ≤ bytes.length)
    (hok : validateHeader cfg expectedFormat (wireHeaderOfBytes bytes) = none)
    (hpacket : packetLen = yla1HeaderBytes + wireWordAt bytes 18 4)
    (hmax : yla1HeaderBytes + wireWordAt bytes 18 4 ≤ maxWord)
    (hcrc : wireWordAt bytes 22 4 = actualCrc) :
    parseAndValidate maxWord cfg expectedFormat packetLen actualCrc bytes =
      .ok (wireHeaderOfBytes bytes, yla1HeaderBytes + wireWordAt bytes 18 4) := by
  rw [parseAndValidate_of_ge maxWord cfg expectedFormat packetLen actualCrc bytes hge]
  rw [validatePacket_ok_of_all maxWord cfg expectedFormat packetLen actualCrc
    (wireHeaderOfBytes bytes) hok hpacket hmax hcrc]
  rfl

end Yue
