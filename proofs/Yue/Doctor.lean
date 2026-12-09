import Yue.Basic

namespace Yue

/-- 静音原因。 -/
inductive Why where
  | intentional
  | unknown (code : Nat)
  | malformed
  deriving DecidableEq, Repr

/-- 诊断结论。 -/
inductive Verdict where
  | audible
  | silent (hop : String) (why : Why)
  deriving DecidableEq, Repr

/-- 信号链上的一跳。 -/
structure Hop where
  name : String
  state : TriState
  reason : Option Nat := none

/-- 扫描链，直到遇到第一处非 Active；全 Active 视为 audible。 -/
def diagnoseAux : List Hop → Verdict
  | [] => .audible
  | h :: rest =>
      match h.state with
      | .active => diagnoseAux rest
      | .inactive => .silent h.name .intentional
      | .unknown => .silent h.name (.unknown (h.reason.getD 0))

/-- 空链是 malformed，非空链交给扫描器。 -/
def diagnose : List Hop → Verdict
  | [] => .silent "<empty>" .malformed
  | h :: rest => diagnoseAux (h :: rest)

theorem diagnose_nil : diagnose [] = Verdict.silent "<empty>" Why.malformed := rfl

/-- 全 Active 的链（含空链）扫描结果为 audible。 -/
theorem diagnoseAux_all_active : ∀ (hs : List Hop),
    (∀ h ∈ hs, h.state = TriState.active) → diagnoseAux hs = Verdict.audible
  | [], _ => rfl
  | h :: rest, hall => by
      have hh : h.state = TriState.active := hall h (by simp)
      have ih := diagnoseAux_all_active rest (by
        intro x hx
        exact hall x (by simp [hx]))
      simp [diagnoseAux, hh, ih]

/-- 非空且全 Active 的链是通的。 -/
theorem diagnose_all_active (hs : List Hop) (hne : hs ≠ [])
    (hall : ∀ h ∈ hs, h.state = TriState.active) : diagnose hs = Verdict.audible := by
  cases hs with
  | nil => exact absurd rfl hne
  | cons h rest =>
      have : diagnoseAux (h :: rest) = Verdict.audible := diagnoseAux_all_active (h :: rest) hall
      simp [diagnose, this]

/-- 单跳 Active 的链是通的。 -/
theorem diagnose_singleton_active (name : String) (reason : Option Nat) :
    diagnose ([{ name := name, state := TriState.active, reason := reason }] : List Hop) =
      Verdict.audible := rfl

/-- 链首 Inactive 时，诊断停在链首，原因是主动静音。 -/
theorem diagnose_head_inactive (name : String) (reason : Option Nat) (rest : List Hop) :
    diagnose ({ name := name, state := TriState.inactive, reason := reason } :: rest) =
      Verdict.silent name Why.intentional := by
  simp [diagnose, diagnoseAux]

end Yue
