import Yue.Bank

namespace Yue

/-- 模拟"从远端按清单哈希拉取"：对每个哈希在远端查找，命中则写入本地；
本地已有同键时由 `casPut` 保持不变。清单中的重复哈希会被 `casPut` 幂等吸收。 -/
def casPull (remote : CasStore) : List CasHash → CasStore → CasStore
  | [], loc => loc
  | h :: hs, loc =>
      match casLookup h remote with
      | some b => casPull remote hs (casPut h b loc)
      | none => casPull remote hs loc

/-- 对任意一个键写入不会破坏其它已存在键的绑定。 -/
theorem casLookup_put_preserve_some (x h : CasHash) (b' b : CasBytes) (s : CasStore)
    (hsome : casLookup h s = some b) :
    casLookup h (casPut x b' s) = some b := by
  by_cases hx : h = x
  · subst hx
    exact casLookup_put_some h b' b s hsome
  · rw [casLookup_put_ne x h b' s hx]
    exact hsome

/-- 拉取不会覆盖本地已存在的对象。 -/
theorem casLookup_pull_some (remote loc : CasStore) (hs : List CasHash)
    (h : CasHash) (b : CasBytes) (hsome : casLookup h loc = some b) :
    casLookup h (casPull remote hs loc) = some b := by
  induction hs generalizing loc with
  | nil => simpa [casPull] using hsome
  | cons x xs ih =>
      simp only [casPull]
      cases hx : casLookup x remote with
      | some b' =>
          exact ih (casPut x b' loc) (casLookup_put_preserve_some x h b' b loc hsome)
      | none =>
          exact ih loc hsome

/-- 本地缺失、远端有对象且哈希在清单中时，拉取后本地能查回该对象
（本地原本已有同键内容时不覆盖，见 `casLookup_pull_some`）。 -/
theorem casLookup_pull_none_mem (remote loc : CasStore) (hs : List CasHash)
    (h : CasHash) (b : CasBytes)
    (hmem : h ∈ hs) (hremote : casLookup h remote = some b)
    (hnone : casLookup h loc = none) :
    casLookup h (casPull remote hs loc) = some b := by
  induction hs generalizing loc with
  | nil => cases hmem
  | cons x xs ih =>
      by_cases heq : h = x
      · subst heq
        simp only [casPull, hremote]
        exact casLookup_pull_some remote (casPut h b loc) xs h b
          (casLookup_put_none h b loc hnone)
      · have htail : h ∈ xs := by
          cases hmem with
          | head => exact absurd rfl heq
          | tail _ h => exact h
        simp only [casPull]
        cases hx : casLookup x remote with
        | some b' =>
            have hnone' : casLookup h (casPut x b' loc) = none := by
              rw [casLookup_put_ne x h b' loc heq]
              exact hnone
            exact ih (casPut x b' loc) htail hnone'
        | none =>
            exact ih loc htail hnone

/-- 只要远端有清单中的对象，拉取结束后本地一定存在该键（原本已有则保留旧值，
否则写入远端值）。 -/
theorem casLookup_pull_present (remote loc : CasStore) (hs : List CasHash)
    (h : CasHash) (b : CasBytes)
    (hmem : h ∈ hs) (hremote : casLookup h remote = some b) :
    ∃ v, casLookup h (casPull remote hs loc) = some v := by
  cases hl : casLookup h loc with
  | none =>
      exact ⟨b, casLookup_pull_none_mem remote loc hs h b hmem hremote hl⟩
  | some b0 =>
      exact ⟨b0, casLookup_pull_some remote loc hs h b0 hl⟩

end Yue