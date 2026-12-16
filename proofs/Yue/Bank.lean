import Yue.Basic

namespace Yue

/-- 内容寻址存储的抽象模型：哈希是自然数，字节串是自然数列表。 -/
abbrev CasHash := Nat
abbrev CasBytes := List Nat
abbrev CasStore := List (CasHash × CasBytes)

/-- 按键查找：返回第一个匹配项。 -/
def casLookup (h : CasHash) : CasStore → Option CasBytes
  | [] => none
  | (k, v) :: rest => if k = h then some v else casLookup h rest

/-- 只在哈希不存在时写入；已存在时保持原条目，不覆盖。 -/
def casPut (h : CasHash) (b : CasBytes) (s : CasStore) : CasStore :=
  match casLookup h s with
  | some _ => s
  | none => (h, b) :: s

/-- 键不在库中时，写入后可查回写入的字节。 -/
theorem casLookup_put_none (h : CasHash) (b : CasBytes) (s : CasStore)
    (hmiss : casLookup h s = none) :
    casLookup h (casPut h b s) = some b := by
  unfold casPut
  rw [hmiss]
  simp [casLookup]

/-- 键已存在时，再写入同一键不会覆盖旧字节。 -/
theorem casLookup_put_some (h : CasHash) (b b0 : CasBytes) (s : CasStore)
    (hsome : casLookup h s = some b0) :
    casLookup h (casPut h b s) = some b0 := by
  simp only [casPut, hsome]

/-- 写入不会影响其他键。 -/
theorem casLookup_put_ne (h h' : CasHash) (b : CasBytes) (s : CasStore)
    (hne : h' ≠ h) :
    casLookup h' (casPut h b s) = casLookup h' s := by
  unfold casPut
  cases hc : casLookup h s with
  | some _ => rfl
  | none => simp [casLookup, Ne.symm hne]

/-- 重复写入同一个键值对是幂等的。 -/
theorem casPut_idempotent (h : CasHash) (b : CasBytes) (s : CasStore) :
    casPut h b (casPut h b s) = casPut h b s := by
  by_cases hmiss : casLookup h s = none
  · have hsome : casLookup h (casPut h b s) = some b :=
      casLookup_put_none h b s hmiss
    change (match casLookup h (casPut h b s) with
      | some _ => casPut h b s
      | none => (h, b) :: casPut h b s) = casPut h b s
    rw [hsome]
  · cases hc : casLookup h s with
    | none => exact absurd hc hmiss
    | some b0 =>
      have h1 : casLookup h (casPut h b s) = some b0 :=
        casLookup_put_some h b b0 s hc
      change (match casLookup h (casPut h b s) with
        | some _ => casPut h b s
        | none => (h, b) :: casPut h b s) = casPut h b s
      rw [h1]

/-- 每次写入最多让存储多出一个条目。 -/
theorem casPut_length_le (h : CasHash) (b : CasBytes) (s : CasStore) :
    (casPut h b s).length ≤ s.length + 1 := by
  unfold casPut
  cases casLookup h s <;> simp

/-- 存储中不存在重复键。 -/
def CasUnique : CasStore → Prop
  | [] => True
  | (k, _) :: rest => casLookup k rest = none ∧ CasUnique rest

/-- 写入保持"无重复键"不变量：写入前若按键去重，写入后仍不重复。 -/
theorem casPut_unique (h : CasHash) (b : CasBytes) (s : CasStore)
    (hu : CasUnique s) : CasUnique (casPut h b s) := by
  by_cases hmiss : casLookup h s = none
  · have hp : casPut h b s = (h, b) :: s := by
      unfold casPut
      rw [hmiss]
    rw [hp]
    exact ⟨hmiss, hu⟩
  · cases hc : casLookup h s with
    | none => exact absurd hc hmiss
    | some _ =>
      have hp : casPut h b s = s := by
        unfold casPut
        rw [hc]
      rw [hp]
      exact hu

end Yue
