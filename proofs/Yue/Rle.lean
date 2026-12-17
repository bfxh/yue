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

end Rle

end Yue
