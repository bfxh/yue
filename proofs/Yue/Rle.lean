import Yue.Basic
import Yue.Wire

namespace Yue

section Rle

variable {α : Type} [DecidableEq α]

/-- 从 `x` 后面连续多少个元素仍等于 `x`，以及剥掉这一段后的剩余。 -/
def spanEq (x : α) : List α → Nat × List α
  | [] => (0, [])
  | y :: ys =>
      if y = x then
        let r := spanEq x ys
        (r.1 + 1, r.2)
      else
        (0, y :: ys)

/-- `spanEq` 返回的剩余不会比输入更长。 -/
theorem spanEq_length (x : α) (xs : List α) :
    (spanEq x xs).2.length ≤ xs.length := by
  induction xs with
  | nil => simp [spanEq]
  | cons y ys ih =>
      unfold spanEq
      split
      · simp only [List.length_cons]
        omega
      · simp

/-- `spanEq` 的基本性质：复制 `n` 个 `x` 再接剩余，恰好还原输入。 -/
theorem spanEq_spec (x : α) (xs : List α) :
    let r := spanEq x xs
    List.replicate r.1 x ++ r.2 = xs := by
  induction xs with
  | nil => simp [spanEq]
  | cons y ys ih =>
      unfold spanEq
      by_cases h : y = x
      · subst h
        simp only [ite_true]
        cases hsp : spanEq y ys with
        | mk n rest =>
            simp only [List.replicate_succ, List.cons_append]
            have hih : List.replicate n y ++ rest = ys := by
              simpa [hsp] using ih
            rw [hih]
      · simp [h]

/-- 游程编码：贪心取最长相同前缀，输出 `(长度, 值)` 列表。 -/
def runs : List α → List (Nat × α)
  | [] => []
  | x :: xs =>
      let r := spanEq x xs
      ((r.1 + 1, x) :: runs r.2)
termination_by xs => xs.length
decreasing_by
  have h := spanEq_length x xs
  simp_wf
  omega

/-- 展开游程列表：每个 `(n, x)` 复制成 `n` 个 `x`，再接上后面的展开。 -/
def expand : List (Nat × α) → List α
  | [] => []
  | (n, x) :: rest => List.replicate n x ++ expand rest

theorem expand_runs_aux (n : Nat) (xs : List α) (h : xs.length ≤ n) :
    expand (runs xs) = xs := by
  induction n generalizing xs with
  | zero =>
      have hz : xs.length = 0 := Nat.eq_zero_of_le_zero h
      have hnil : xs = [] := List.length_eq_zero_iff.mp hz
      subst hnil
      simp [runs, expand]
  | succ n ih =>
      cases xs with
      | nil => simp [runs, expand]
      | cons x xs =>
          simp only [runs]
          cases hsp : spanEq x xs with
          | mk m rest =>
              simp only [expand, List.replicate_succ, List.cons_append]
              have hrest : rest.length ≤ n := by
                have hlen := spanEq_length x xs
                rw [hsp] at hlen
                simp only [List.length_cons] at h
                exact Nat.le_trans hlen (Nat.le_of_succ_le_succ h)
              have hih : expand (runs rest) = rest := ih rest hrest
              have hspec : List.replicate m x ++ rest = xs := by
                have hs := spanEq_spec x xs
                rw [hsp] at hs
                exact hs
              rw [hih, hspec]

/-- 游程编码的往返定理：先编码再展开，得到原序列。 -/
theorem expand_runs (xs : List α) : expand (runs xs) = xs :=
  expand_runs_aux xs.length xs (Nat.le_refl _)

/-- 把一个长度为 `n` 的同值游程按每段上限 `limit` 拆分。上限为 0 时返回空表。 -/
def splitRun (limit : Nat) (x : α) : Nat → List (Nat × α)
  | 0 => []
  | n + 1 =>
      if limit = 0 then []
      else
        let k := Nat.min (n + 1) limit
        (k, x) :: splitRun limit x (n + 1 - k)
termination_by n => n
decreasing_by
  have hpos : 0 < limit := by omega
  have hk : 0 < Nat.min (n + 1) limit := Nat.lt_min.mpr ⟨by omega, hpos⟩
  omega

omit [DecidableEq α] in
/-- 追加展开：`expand (rs ++ rest) = expand rs ++ expand rest`。 -/
theorem expand_append : ∀ (rs rest : List (Nat × α)),
    expand (rs ++ rest) = expand rs ++ expand rest := by
  intro rs
  induction rs with
  | nil => intro rest; simp [expand]
  | cons r rs ih =>
      intro rest
      simp [expand, ih, List.append_assoc]

omit [DecidableEq α] in
/-- 同值重复拼接：`replicate a x ++ replicate b x = replicate (a+b) x`。 -/
theorem replicate_add_eq (a b : Nat) (x : α) :
    List.replicate a x ++ List.replicate b x = List.replicate (a + b) x := by
  induction a with
  | zero => simp
  | succ a ih =>
      simp only [List.replicate_succ, List.cons_append, Nat.succ_add, ih, List.replicate_succ]

omit [DecidableEq α] in
/-- 同值游程按上限拆分后展开，仍得到原来的 `n` 个 `x`。 -/
theorem splitRun_expand (limit : Nat) (x : α) (hlimit : 0 < limit) :
    ∀ n, expand (splitRun limit x n) = List.replicate n x := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero => simp [splitRun, expand]
      | succ n =>
          unfold splitRun
          have hnot : ¬ limit = 0 := by omega
          rw [ite_eq_right hnot]
          have hkpos : 0 < Nat.min (n + 1) limit := Nat.lt_min.mpr ⟨by omega, hlimit⟩
          have hklt : n + 1 - Nat.min (n + 1) limit < n + 1 := by omega
          rw [expand, ih (n + 1 - Nat.min (n + 1) limit) hklt]
          have hk : Nat.min (n + 1) limit ≤ n + 1 := Nat.min_le_left _ _
          have hsum : Nat.min (n + 1) limit + (n + 1 - Nat.min (n + 1) limit) = n + 1 :=
            Nat.add_sub_of_le hk
          rw [replicate_add_eq (Nat.min (n + 1) limit) (n + 1 - Nat.min (n + 1) limit) x, hsum]

omit [DecidableEq α] in
/-- 拆分出的每段都非空且不超过上限。 -/
theorem splitRun_bounds (limit : Nat) (x : α) (hlimit : 0 < limit) :
    ∀ n r, r ∈ splitRun limit x n → 0 < r.1 ∧ r.1 ≤ limit := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
      intro r hr
      cases n with
      | zero => simp [splitRun] at hr
      | succ n =>
          unfold splitRun at hr
          have hnot : ¬ limit = 0 := by omega
          rw [ite_eq_right hnot] at hr
          simp only [List.mem_cons] at hr
          rcases hr with rfl | htail
          · constructor
            · exact Nat.lt_min.mpr ⟨by omega, hlimit⟩
            · exact Nat.min_le_right _ _
          · have hkpos : 0 < Nat.min (n + 1) limit := Nat.lt_min.mpr ⟨by omega, hlimit⟩
            have hklt : n + 1 - Nat.min (n + 1) limit < n + 1 := by omega
            exact ih (n + 1 - Nat.min (n + 1) limit) hklt r htail

/-- 对游程列表的每一段再按上限拆分。 -/
def splitRuns (limit : Nat) : List (Nat × α) → List (Nat × α)
  | [] => []
  | r :: rest => splitRun limit r.2 r.1 ++ splitRuns limit rest

omit [DecidableEq α] in
/-- 游程列表按上限拆分后展开，值与顺序不变。 -/
theorem expand_splitRuns (limit : Nat) (hlimit : 0 < limit) :
    ∀ rs : List (Nat × α), expand (splitRuns limit rs) = expand rs := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp only [splitRuns, expand_append, splitRun_expand limit r.2 hlimit r.1, expand, ih]

omit [DecidableEq α] in
/-- 拆分后的每个游程都非空且不超过上限。 -/
theorem splitRuns_bounds (limit : Nat) (hlimit : 0 < limit) :
    ∀ (rs : List (Nat × α)), ∀ r ∈ splitRuns limit rs, 0 < r.1 ∧ r.1 ≤ limit := by
  intro rs
  induction rs with
  | nil => intro r hr; simp [splitRuns] at hr
  | cons q rest ih =>
      intro r hr
      simp only [splitRuns, List.mem_append] at hr
      rcases hr with hleft | hright
      · exact splitRun_bounds limit q.2 hlimit q.1 r hleft
      · exact ih r hright

/-- 拆分 65535 上限后的游程仍可展开为原样本序列。 -/
theorem expand_splitRuns_65535 (xs : List α) :
    expand (splitRuns 65535 (runs xs)) = xs := by
  rw [expand_splitRuns 65535 (by decide) (runs xs), expand_runs xs]

/-- 拆分 65535 上限后的每个游程长度都在 `[1, 65535]`。 -/
theorem splitRuns_65535_bounds (xs : List α) :
    ∀ r ∈ splitRuns 65535 (runs xs), 0 < r.1 ∧ r.1 ≤ 65535 :=
  splitRuns_bounds 65535 (by decide) (runs xs)

/-- 两个字节的小端 16 位编码。 -/
def u16Bytes (n : Nat) : List Nat := leBytesAux 2 n

/-- 一条 RLE 记录的 4 字节：游程长度小端 2 字节 + 值小端 2 字节。 -/
def recordBytes (run value : Nat) : List Nat := u16Bytes run ++ u16Bytes value

/-- 游程记录列表的字节串：逐条拼接 4 字节记录。 -/
def recordsBytes : List (Nat × Nat) → List Nat
  | [] => []
  | r :: rest => recordBytes r.1 r.2 ++ recordsBytes rest

/-- 合法游程记录：长度为正且小于 65536，值小于 65536。 -/
def RecordsOk (rs : List (Nat × Nat)) : Prop :=
  ∀ r ∈ rs, 0 < r.1 ∧ r.1 < 65536 ∧ r.2 < 65536

/-- 解码 4 字节一条的游程记录；长度不是 4 的倍数、零游程或尾部残字节均拒绝。 -/
def decodeRecords : List Nat → Option (List (Nat × Nat))
  | [] => some []
  | a :: b :: c :: d :: rest =>
      let run := fromLE [a, b]
      let value := fromLE [c, d]
      if run = 0 then none
      else
        match decodeRecords rest with
        | none => none
        | some rs => some ((run, value) :: rs)
  | _ => none

/-- 游程记录展开后的样本总数（`YRL1` 头部的 count 字段）。 -/
def totalSamples : List (Nat × Nat) → Nat
  | [] => 0
  | r :: rest => r.1 + totalSamples rest

/-- `YRL1` 魔数（ASCII `YRL1`）。 -/
def yrl1Magic : List Nat := [89, 82, 76, 49]

/-- `YRL1` 字节流：魔数 4 字节 + count 小端 4 字节 + 4 字节游程记录。 -/
def yrl1Bytes (rs : List (Nat × Nat)) : List Nat :=
  yrl1Magic ++ leBytesAux 4 (totalSamples rs) ++ recordsBytes rs

/-- 完整解码 `YRL1` 字节流：魔数、count、记录，且 count 必须等于游程展开总数。 -/
def decodeYrl1 : List Nat → Option (List (Nat × Nat))
  | 89 :: 82 :: 76 :: 49 :: c0 :: c1 :: c2 :: c3 :: rest =>
      let count := fromLE [c0, c1, c2, c3]
      match decodeRecords rest with
      | none => none
      | some rs => if totalSamples rs = count then some rs else none
  | _ => none

/-- `YRL1` 解码错误变体，对应 Rust `CodecError::BadMagic` / `CodecError::BadLength`。 -/
inductive Yrl1Error where
  | badMagic
  | badLength
  deriving DecidableEq, Repr

/-- 带错误变体的记录解码；零游程与 1..3 字节残尾都返回 `badLength`。 -/
def decodeRecordsE : List Nat → Except Yrl1Error (List (Nat × Nat))
  | [] => .ok []
  | a :: b :: c :: d :: rest =>
      let run := fromLE [a, b]
      let value := fromLE [c, d]
      if run = 0 then .error .badLength
      else
        match decodeRecordsE rest with
        | .error e => .error e
        | .ok rs => .ok ((run, value) :: rs)
  | _ => .error .badLength

/-- 与 Rust `decode_rle` 同顺序的 `YRL1` 解码：先魔数/长度，再残尾、头部上限、记录与 count。 -/
def decodeYrl1E : List Nat → Except Yrl1Error (List (Nat × Nat))
  | 89 :: 82 :: 76 :: 49 :: c0 :: c1 :: c2 :: c3 :: rest =>
      let count := fromLE [c0, c1, c2, c3]
      if rest.length % 4 ≠ 0 then .error .badLength
      else if count > (rest.length / 4) * 65535 then .error .badLength
      else
        match decodeRecordsE rest with
        | .error e => .error e
        | .ok rs => if totalSamples rs = count then .ok rs else .error .badLength
  | _ => .error .badMagic

/-- 单条记录恒为 4 字节。 -/
theorem recordBytes_length (run value : Nat) : (recordBytes run value).length = 4 := by
  simp [recordBytes, u16Bytes, leBytesAux_length]

/-- 游程记录字节串长度恰为 `4 * 记录条数`。 -/
theorem recordsBytes_length : ∀ rs : List (Nat × Nat),
    (recordsBytes rs).length = 4 * rs.length := by
  intro rs
  induction rs with
  | nil => rfl
  | cons r rest ih =>
      simp [recordsBytes, recordBytes_length, ih, Nat.mul_succ]
      omega

/-- 合法游程记录列表先编码再解码，逐项还原（含零游程拒绝与尾字节拒绝）。 -/
theorem decodeRecords_recordsBytes : ∀ rs : List (Nat × Nat),
    RecordsOk rs → decodeRecords (recordsBytes rs) = some rs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rest ih =>
      intro hok
      have hmem : r ∈ r :: rest := by simp
      have hrpos : 0 < r.1 := (hok r hmem).1
      have hrlt : r.1 < 65536 := (hok r hmem).2.1
      have hvlt : r.2 < 65536 := (hok r hmem).2.2
      have hrest : RecordsOk rest := by
        intro q hq
        exact hok q (by simp [hq])
      have hrun : fromLE [r.1 % 256, (r.1 / 256) % 256] = r.1 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.1 hrlt
      have hval : fromLE [r.2 % 256, (r.2 / 256) % 256] = r.2 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.2 hvlt
      have hrne : fromLE [r.1 % 256, (r.1 / 256) % 256] ≠ 0 := by
        rw [hrun]; omega
      have hdec : decodeRecords (recordsBytes rest) = some rest := ih hrest
      simp only [recordsBytes, recordBytes, u16Bytes, leBytesAux, List.cons_append, List.nil_append]
      simp only [decodeRecords, hrun, hval, hdec]
      rw [ite_eq_right (by omega : ¬ r.1 = 0)]

/-- `YRL1` 字节流长度：8 字节头 + 每条记录 4 字节。 -/
theorem yrl1Bytes_length (rs : List (Nat × Nat)) :
    (yrl1Bytes rs).length = 8 + 4 * rs.length := by
  simp [yrl1Bytes, yrl1Magic, leBytesAux_length, recordsBytes_length]
  omega

/-- `YRL1` 字节层往返：合法游程记录列表编码后再解码，完整还原原列表。 -/
theorem decodeYrl1_yrl1Bytes (rs : List (Nat × Nat))
    (hok : RecordsOk rs) (hcount : totalSamples rs < 4294967296) :
    decodeYrl1 (yrl1Bytes rs) = some rs := by
  have hrec := decodeRecords_recordsBytes rs hok
  have hcnt : fromLE (leBytesAux 4 (totalSamples rs)) = totalSamples rs :=
    fromLE_leBytesAux_four (totalSamples rs) hcount
  have hcnt4 : fromLE [totalSamples rs % 256, totalSamples rs / 256 % 256,
      totalSamples rs / 256 / 256 % 256, totalSamples rs / 256 / 256 / 256 % 256] =
      totalSamples rs := by
    simpa [leBytesAux] using hcnt
  simp only [yrl1Bytes, yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp [decodeYrl1, hrec, hcnt4]

/-- 带错误变体的记录往返：合法游程记录解码为 `ok`，不产生任何错误。 -/
theorem decodeRecordsE_recordsBytes : ∀ rs : List (Nat × Nat),
    RecordsOk rs → decodeRecordsE (recordsBytes rs) = .ok rs := by
  intro rs
  induction rs with
  | nil => intro _; rfl
  | cons r rest ih =>
      intro hok
      have hmem : r ∈ r :: rest := by simp
      have hrpos : 0 < r.1 := (hok r hmem).1
      have hrlt : r.1 < 65536 := (hok r hmem).2.1
      have hvlt : r.2 < 65536 := (hok r hmem).2.2
      have hrest : RecordsOk rest := by
        intro q hq
        exact hok q (by simp [hq])
      have hrun : fromLE [r.1 % 256, (r.1 / 256) % 256] = r.1 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.1 hrlt
      have hval : fromLE [r.2 % 256, (r.2 / 256) % 256] = r.2 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.2 hvlt
      have hdec : decodeRecordsE (recordsBytes rest) = .ok rest := ih hrest
      simp only [recordsBytes, recordBytes, u16Bytes, leBytesAux, List.cons_append, List.nil_append]
      simp only [decodeRecordsE, hrun, hval, hdec]
      rw [ite_eq_right (by omega : ¬ r.1 = 0)]

/-- 合法记录前缀随后接任意尾字节：错误与成功结果都按尾字节保持。 -/
theorem decodeRecordsE_recordsBytes_append (rs : List (Nat × Nat)) (tail : List Nat)
    (hok : RecordsOk rs) :
    decodeRecordsE (recordsBytes rs ++ tail) =
      (match decodeRecordsE tail with
       | .error e => .error e
       | .ok rest => .ok (rs ++ rest)) := by
  induction rs with
  | nil =>
      simp only [recordsBytes, List.nil_append]
      cases decodeRecordsE tail with
      | error e => rfl
      | ok rest => rfl
  | cons r rest ih =>
      have hmem : r ∈ r :: rest := by simp
      have hrpos : 0 < r.1 := (hok r hmem).1
      have hrlt : r.1 < 65536 := (hok r hmem).2.1
      have hvlt : r.2 < 65536 := (hok r hmem).2.2
      have hrest : RecordsOk rest := by
        intro q hq
        exact hok q (by simp [hq])
      have hrun : fromLE [r.1 % 256, (r.1 / 256) % 256] = r.1 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.1 hrlt
      have hval : fromLE [r.2 % 256, (r.2 / 256) % 256] = r.2 := by
        simpa [u16Bytes, leBytesAux] using fromLE_leBytesAux_two r.2 hvlt
      have hih := ih hrest
      simp only [recordsBytes, recordBytes, u16Bytes, leBytesAux, List.cons_append,
        List.nil_append]
      simp only [decodeRecordsE, hrun, hval]
      rw [ite_eq_right (by omega : ¬ r.1 = 0)]
      rw [hih]
      cases decodeRecordsE tail with
      | error e => rfl
      | ok more => rfl

/-- 任意合法记录前缀后接 1 个残字节：按 `badLength` 拒绝。 -/
theorem decodeRecordsE_trailing_one (rs : List (Nat × Nat)) (hok : RecordsOk rs) (a : Nat) :
    decodeRecordsE (recordsBytes rs ++ [a]) = .error .badLength := by
  rw [decodeRecordsE_recordsBytes_append rs [a] hok]
  rfl

/-- 任意合法记录前缀后接 2 个残字节：按 `badLength` 拒绝。 -/
theorem decodeRecordsE_trailing_two (rs : List (Nat × Nat)) (hok : RecordsOk rs) (a b : Nat) :
    decodeRecordsE (recordsBytes rs ++ [a, b]) = .error .badLength := by
  rw [decodeRecordsE_recordsBytes_append rs [a, b] hok]
  rfl

/-- 任意合法记录前缀后接 3 个残字节：按 `badLength` 拒绝。 -/
theorem decodeRecordsE_trailing_three (rs : List (Nat × Nat)) (hok : RecordsOk rs)
    (a b c : Nat) :
    decodeRecordsE (recordsBytes rs ++ [a, b, c]) = .error .badLength := by
  rw [decodeRecordsE_recordsBytes_append rs [a, b, c] hok]
  rfl

/-- 零游程（前两个字节都为 0）在任意位置都会被拒绝。 -/
theorem decodeRecordsE_zero_run (c d : Nat) (rest : List Nat) :
    decodeRecordsE (0 :: 0 :: c :: d :: rest) = .error .badLength := by
  simp [decodeRecordsE, fromLE]

/-- 合法记录前缀后出现零游程：按 `badLength` 拒绝。 -/
theorem decodeRecordsE_recordsBytes_append_zero_run (rs : List (Nat × Nat))
    (hok : RecordsOk rs) (c d : Nat) (rest : List Nat) :
    decodeRecordsE (recordsBytes rs ++ 0 :: 0 :: c :: d :: rest) = .error .badLength := by
  rw [decodeRecordsE_recordsBytes_append rs (0 :: 0 :: c :: d :: rest) hok]
  rw [decodeRecordsE_zero_run]

/-- 合法游程列表的展开样本总数不超过“记录条数 × 65535”。 -/
theorem totalSamples_le_length_mul (rs : List (Nat × Nat))
    (h : ∀ r ∈ rs, r.1 < 65536) :
    totalSamples rs ≤ rs.length * 65535 := by
  induction rs with
  | nil => simp [totalSamples]
  | cons r rest ih =>
      have hr : r.1 ≤ 65535 := by
        have := h r (by simp)
        omega
      have hrest : ∀ q ∈ rest, q.1 < 65536 := fun q hq => h q (by simp [hq])
      have ih' := ih hrest
      simp only [totalSamples, List.length_cons, Nat.succ_mul]
      omega

/-- 少于 8 字节的 `YRL1` 输入按 `badMagic` 拒绝（与 Rust 的 `len < 8` 分支一致）。 -/
theorem decodeYrl1E_short : ∀ bytes : List Nat,
    bytes.length < 8 → decodeYrl1E bytes = .error .badMagic := by
  intro bytes h
  match bytes with
  | [] => rfl
  | [_] => simp [decodeYrl1E]
  | [_, _] => simp [decodeYrl1E]
  | [_, _, _] => simp [decodeYrl1E]
  | [_, _, _, _] => simp [decodeYrl1E]
  | [_, _, _, _, _] => simp [decodeYrl1E]
  | [_, _, _, _, _, _] => simp [decodeYrl1E]
  | [_, _, _, _, _, _, _] => simp [decodeYrl1E]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ =>
      exfalso
      simp [List.length_cons] at h
      omega

/-- 首字节不是 `Y`(89) 时，无论后续多少字节都按 `badMagic` 拒绝。 -/
theorem decodeYrl1E_bad_magic_first (a : Nat) (rest : List Nat) (h : a ≠ 89) :
    decodeYrl1E (a :: rest) = .error .badMagic := by
  match rest with
  | [] => simp [decodeYrl1E]
  | _ :: _ => simp [decodeYrl1E, h]

/-- 魔数第二字节不是 `R`(82) 时按 `badMagic` 拒绝。 -/
theorem decodeYrl1E_bad_magic_second (b : Nat) (rest : List Nat) (h : b ≠ 82) :
    decodeYrl1E (89 :: b :: rest) = .error .badMagic := by
  match rest with
  | [] => simp [decodeYrl1E]
  | [_] => simp [decodeYrl1E]
  | [_, _] => simp [decodeYrl1E]
  | [_, _, _] => simp [decodeYrl1E]
  | [_, _, _, _] => simp [decodeYrl1E]
  | [_, _, _, _, _] => simp [decodeYrl1E]
  | _ :: _ :: _ :: _ :: _ :: _ :: _ => simp [decodeYrl1E, h]

/-- 残尾（记录区长度不是 4 的倍数）优先按 `badLength` 拒绝。 -/
theorem decodeYrl1E_recordsBytes_trailing_one (rs : List (Nat × Nat)) (_hok : RecordsOk rs)
    (a : Nat) :
    decodeYrl1E (yrl1Magic ++ leBytesAux 4 (totalSamples rs) ++ recordsBytes rs ++ [a]) =
      .error .badLength := by
  simp only [yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp [decodeYrl1E, recordsBytes_length]

/-- 头部 count 大于“剩余记录数 × 65535”时按 `badLength` 拒绝，不进入逐记录展开。 -/
theorem decodeYrl1E_count_over_max (rs : List (Nat × Nat)) (c : Nat)
    (_hok : RecordsOk rs) (hc : c > rs.length * 65535) (hbound : c < 4294967296) :
    decodeYrl1E (yrl1Magic ++ leBytesAux 4 c ++ recordsBytes rs) = .error .badLength := by
  have hcnt4 : fromLE [c % 256, c / 256 % 256, c / 256 / 256 % 256,
      c / 256 / 256 / 256 % 256] = c := by
    simpa [leBytesAux] using fromLE_leBytesAux_four c hbound
  simp only [yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp only [decodeYrl1E, hcnt4]
  rw [ite_eq_right (by simp [recordsBytes_length] : ¬ (recordsBytes rs).length % 4 ≠ 0)]
  rw [ite_eq_left (by simpa [recordsBytes_length] using hc)]

/-- 头部 count 与游程展开总数不一致时按 `badLength` 拒绝（即使记录本身全部合法）。 -/
theorem decodeYrl1E_count_mismatch (rs : List (Nat × Nat)) (c : Nat)
    (hok : RecordsOk rs) (hne : c ≠ totalSamples rs) (hbound : c < 4294967296) :
    decodeYrl1E (yrl1Magic ++ leBytesAux 4 c ++ recordsBytes rs) = .error .badLength := by
  have hrec := decodeRecordsE_recordsBytes rs hok
  have hlen : (recordsBytes rs).length % 4 = 0 := by
    simp [recordsBytes_length]
  have hcnt4 : fromLE [c % 256, c / 256 % 256, c / 256 / 256 % 256,
      c / 256 / 256 / 256 % 256] = c := by
    simpa [leBytesAux] using fromLE_leBytesAux_four c hbound
  simp only [yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp only [decodeYrl1E, hcnt4]
  rw [ite_eq_right (by simp [recordsBytes_length] : ¬ (recordsBytes rs).length % 4 ≠ 0)]
  by_cases hmax : c > (recordsBytes rs).length / 4 * 65535
  · rw [ite_eq_left hmax]
  · rw [ite_eq_right hmax]
    simp only [hrec]
    rw [ite_eq_right (by omega : ¬ totalSamples rs = c)]

/-- 记录区出现零游程时，整条 `YRL1` 字节流按 `badLength` 拒绝。 -/
theorem decodeYrl1E_zero_run_in_body (rs : List (Nat × Nat)) (c : Nat)
    (hok : RecordsOk rs) (hbound : c < 4294967296) (x d : Nat) (rest : List Nat) :
    decodeYrl1E (yrl1Magic ++ leBytesAux 4 c ++ recordsBytes rs ++ 0 :: 0 :: x :: d :: rest) =
      .error .badLength := by
  have hcnt4 : fromLE [c % 256, c / 256 % 256, c / 256 / 256 % 256,
      c / 256 / 256 / 256 % 256] = c := by
    simpa [leBytesAux] using fromLE_leBytesAux_four c hbound
  simp only [yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp only [decodeYrl1E, hcnt4]
  by_cases hres : (recordsBytes rs ++ 0 :: 0 :: x :: d :: rest).length % 4 ≠ 0
  · rw [ite_eq_left hres]
  · rw [ite_eq_right hres]
    by_cases hmax : c > (recordsBytes rs ++ 0 :: 0 :: x :: d :: rest).length / 4 * 65535
    · rw [ite_eq_left hmax]
    · rw [ite_eq_right hmax]
      rw [decodeRecordsE_recordsBytes_append_zero_run rs hok x d rest]

/-- 合法 `YRL1` 输入在带错误变体模型中仍为 `ok`，不会落入任何拒绝分支。 -/
theorem decodeYrl1E_yrl1Bytes (rs : List (Nat × Nat))
    (hok : RecordsOk rs) (hcount : totalSamples rs < 4294967296) :
    decodeYrl1E (yrl1Bytes rs) = .ok rs := by
  have hrec := decodeRecordsE_recordsBytes rs hok
  have htot := totalSamples_le_length_mul rs (fun q hq => (hok q hq).2.1)
  have hnotmax : ¬ totalSamples rs > (recordsBytes rs).length / 4 * 65535 := by
    have hmaxeq : (recordsBytes rs).length / 4 * 65535 = rs.length * 65535 := by
      rw [recordsBytes_length, Nat.mul_div_cancel_left rs.length (by decide)]
    rw [hmaxeq]
    omega
  have hcnt4 : fromLE [totalSamples rs % 256, totalSamples rs / 256 % 256,
      totalSamples rs / 256 / 256 % 256, totalSamples rs / 256 / 256 / 256 % 256] =
      totalSamples rs := by
    simpa [leBytesAux] using fromLE_leBytesAux_four (totalSamples rs) hcount
  simp only [yrl1Bytes, yrl1Magic, leBytesAux, List.cons_append, List.nil_append]
  simp only [decodeYrl1E, hcnt4]
  rw [ite_eq_right (by simp [recordsBytes_length] : ¬ (recordsBytes rs).length % 4 ≠ 0)]
  rw [ite_eq_right hnotmax]
  simp only [hrec]
  simp

end Rle

end Yue
