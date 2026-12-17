import Yue.Basic

/-!
PHYS-AUDIO 事件流解析上限的离散模型：单行长度上限与总事件条数上限。
只覆盖行长度/条数过滤，不建模 JSON 语法或浮点校验。
-/

namespace Yue

/-- 事件单行最大字节数（与 Rust `MAX_EVENT_LINE_BYTES` 一致）。 -/
def physMaxLineBytes : Nat := 65_536

/-- 事件最大条数（与 Rust `MAX_EVENTS` 一致）。 -/
def physMaxEvents : Nat := 1_000_000

/-- 按行收集事件：行过长返回 `none`，最多处理 `fuel` 行。 -/
def collectEvents : Nat → List (List Nat) → Option (List (List Nat))
  | 0, [] => some []
  | 0, _ :: _ => none
  | _ + 1, [] => some []
  | fuel + 1, line :: rest =>
      if line.length > physMaxLineBytes then none
      else
        match collectEvents fuel rest with
        | none => none
        | some ok => some (line :: ok)

/-- 收集成功时输出条数不超过燃料上限。 -/
theorem collectEvents_some_length_le : ∀ (fuel : Nat) (lines out : List (List Nat)),
    collectEvents fuel lines = some out → out.length ≤ fuel
  | 0, [], out, h => by unfold collectEvents at h; simp at h; subst out; simp
  | 0, _ :: _, _, h => by unfold collectEvents at h; simp at h
  | fuel + 1, [], out, h => by unfold collectEvents at h; simp at h; subst out; simp
  | fuel + 1, line :: rest, out, h => by
      unfold collectEvents at h
      split at h
      · simp at h
      · rename_i _hlen
        cases hr : collectEvents fuel rest with
        | none => simp [hr] at h
        | some ok =>
            simp [hr] at h
            subst h
            have hle := collectEvents_some_length_le fuel rest ok hr
            simp only [List.length_cons]
            omega

/-- 收集成功时输出条数等于输入行数。 -/
theorem collectEvents_some_length_eq : ∀ (fuel : Nat) (lines out : List (List Nat)),
    collectEvents fuel lines = some out → out.length = lines.length
  | 0, [], out, h => by unfold collectEvents at h; simp at h; subst out; simp
  | 0, _ :: _, _, h => by unfold collectEvents at h; simp at h
  | fuel + 1, [], out, h => by unfold collectEvents at h; simp at h; subst out; simp
  | fuel + 1, line :: rest, out, h => by
      unfold collectEvents at h
      split at h
      · simp at h
      · rename_i _hlen
        cases hr : collectEvents fuel rest with
        | none => simp [hr] at h
        | some ok =>
            simp [hr] at h
            subst h
            have heq := collectEvents_some_length_eq fuel rest ok hr
            simp only [List.length_cons]
            omega

/-- 收集成功时每一行都不超过单行长度上限。 -/
theorem collectEvents_some_line_len : ∀ (fuel : Nat) (lines out : List (List Nat)),
    collectEvents fuel lines = some out →
    ∀ line ∈ out, line.length ≤ physMaxLineBytes
  | 0, [], out, h => by
      unfold collectEvents at h; simp at h; subst out
      intro line hmem; simp at hmem
  | 0, _ :: _, _, h => by unfold collectEvents at h; simp at h
  | fuel + 1, [], out, h => by
      unfold collectEvents at h; simp at h; subst out
      intro line hmem; simp at hmem
  | fuel + 1, line :: rest, out, h => by
      unfold collectEvents at h
      split at h
      · simp at h
      · rename_i hlen
        cases hr : collectEvents fuel rest with
        | none => simp [hr] at h
        | some ok =>
            simp [hr] at h
            subst h
            intro item hmem
            simp only [List.mem_cons] at hmem
            rcases hmem with rfl | htail
            · omega
            · exact collectEvents_some_line_len fuel rest ok hr item htail

/-- 行数超过燃料上限时收集必定失败（对应 `TooManyEvents`）。 -/
theorem collectEvents_none_of_fuel_lt (fuel : Nat) (lines : List (List Nat))
    (h : fuel < lines.length) : collectEvents fuel lines = none := by
  cases hres : collectEvents fuel lines with
  | none => rfl
  | some out =>
      have heq := collectEvents_some_length_eq fuel lines out hres
      have hle := collectEvents_some_length_le fuel lines out hres
      exfalso
      omega

/-- `parse_events` 的条数上限：事件数超过 `MAX_EVENTS` 时拒绝。 -/
theorem parseEvents_none_of_excess (lines : List (List Nat))
    (h : physMaxEvents < lines.length) :
    collectEvents physMaxEvents lines = none :=
  collectEvents_none_of_fuel_lt physMaxEvents lines h

end Yue
