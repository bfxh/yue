import Yue.Basic

/-!
语音池的离散模型：活跃数上限、严格更低优先级抢占、最小键（优先级, id）victim 选择、
虚拟化，以及 id 唯一/新鲜不变量。
只覆盖整数列表模型与决策逻辑，不涉及音频渲染、线程或 Rust `Vec` 实现。
-/

namespace Yue

/-- 语音池中的状态。 -/
inductive PoolState where
  | active
  | virtual
  | stopped
  deriving DecidableEq, Repr

/-- 一条语音的离散模型。 -/
structure Voice where
  id : Nat
  priority : Nat
  state : PoolState
  frames : Nat
  deriving DecidableEq, Repr

/-- 语音池模型。 -/
structure Pool where
  maxActive : Nat
  voices : List Voice
  nextId : Nat
  deriving Repr

/-- 单个语音对活跃计数的贡献：`Active` 为 1，其余为 0。 -/
def voiceActive (v : Voice) : Nat :=
  match v.state with
  | .active => 1
  | _ => 0

/-- 语音列表中的活跃语音数。 -/
def activeCount : List Voice → Nat
  | [] => 0
  | v :: vs => voiceActive v + activeCount vs

/-- 语音 id 列表无重复。 -/
def idsUnique (vs : List Voice) : Prop :=
  (vs.map Voice.id).Nodup

/-- 所有已有语音 id 严格小于下一个待分配的 id。 -/
def idsFresh (vs : List Voice) (nextId : Nat) : Prop :=
  ∀ v ∈ vs, v.id < nextId

/-- 把指定 id 的语音标记为 `stopped`（其余字段不变）。 -/
def markStoppedVoice (id : Nat) (v : Voice) : Voice :=
  if v.id = id then { v with state := .stopped } else v

/-- 把列表中指定 id 的语音标记为 `stopped`；id 唯一时等价于按 id 停止一条。 -/
def markStopped (id : Nat) (vs : List Voice) : List Voice :=
  vs.map (markStoppedVoice id)

/-- 抢占候选：活跃且优先级严格低于新语音。 -/
def eligibleBool (p : Nat) (v : Voice) : Bool :=
  decide (v.state = .active ∧ v.priority < p)

/-- 键 `(priority, id)` 的字典序不增比较。 -/
def keyLeBool (a b : Voice) : Bool :=
  decide (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.id ≤ b.id))

/-- 从列表中选出键 `(priority, id)` 最小的可抢占语音。 -/
def pickVictim (p : Nat) : List Voice → Option Voice
  | [] => none
  | v :: rest =>
      match pickVictim p rest with
      | none =>
          if eligibleBool p v then some v else none
      | some w =>
          if eligibleBool p v then
            if keyLeBool v w then some v else some w
          else some w

/-- `start` 的结果。 -/
inductive StartOutcome where
  | started (id : Nat)
  | virtualized (id : Nat)
  | stolen (id victim : Nat)
  deriving DecidableEq, Repr

/-- 构造一条新语音。 -/
def newVoice (id p frames : Nat) (state : PoolState) : Voice :=
  { id := id, priority := p, state := state, frames := frames }

/-- 申请一条语音：有空位则活跃，否则抢占最小可抢占者，否则虚拟化。 -/
def start (pool : Pool) (p frames : Nat) : StartOutcome × Pool :=
  if activeCount pool.voices < pool.maxActive then
    (StartOutcome.started pool.nextId,
     { pool with
       voices := pool.voices ++ [newVoice pool.nextId p frames .active]
       nextId := pool.nextId + 1 })
  else
    match pickVictim p pool.voices with
    | some victim =>
        (StartOutcome.stolen pool.nextId victim.id,
         { pool with
           voices := markStopped victim.id pool.voices ++
             [newVoice pool.nextId p frames .active]
           nextId := pool.nextId + 1 })
    | none =>
        (StartOutcome.virtualized pool.nextId,
         { pool with
           voices := pool.voices ++ [newVoice pool.nextId p frames .virtual]
           nextId := pool.nextId + 1 })

/-- Bool 不为 `true` 时必为 `false`（避免在证明里猜 `¬ b = true` 的化简）。 -/
theorem bool_eq_false_of_not_true (b : Bool) (h : ¬ b = true) : b = false := by
  cases b with
  | false => rfl
  | true => exact False.elim (h rfl)

/-- 追加一条活跃语音后，活跃数加一。 -/
theorem activeCount_append_active (vs : List Voice) (id p frames : Nat) :
    activeCount (vs ++ [newVoice id p frames .active]) = activeCount vs + 1 := by
  induction vs with
  | nil => simp [activeCount, newVoice, voiceActive]
  | cons v rest ih =>
      simp only [List.cons_append, activeCount, ih]
      omega

/-- 追加一条虚拟语音后，活跃数不变。 -/
theorem activeCount_append_virtual (vs : List Voice) (id p frames : Nat) :
    activeCount (vs ++ [newVoice id p frames .virtual]) = activeCount vs := by
  induction vs with
  | nil => simp [activeCount, newVoice, voiceActive]
  | cons v rest ih =>
      simp only [List.cons_append, activeCount, ih]

/-- 标记停止不会增加活跃数。 -/
theorem activeCount_markStopped_le (id : Nat) (vs : List Voice) :
    activeCount (markStopped id vs) ≤ activeCount vs := by
  induction vs with
  | nil => simp [markStopped, activeCount]
  | cons v rest ih =>
      unfold markStopped at ih ⊢
      simp only [List.map_cons, activeCount]
      have hv : voiceActive (markStoppedVoice id v) ≤ voiceActive v := by
        by_cases h : v.id = id
        · cases v.state <;> simp [markStoppedVoice, h, voiceActive]
        · simp [markStoppedVoice, h]
      omega

/-- `markStopped` 不改变语音 id。 -/
theorem markStoppedVoice_id (id : Nat) (v : Voice) :
    (markStoppedVoice id v).id = v.id := by
  unfold markStoppedVoice
  split <;> rfl

/-- `markStopped` 整体不改变 id 列表。 -/
theorem markStopped_ids (id : Nat) (vs : List Voice) :
    (markStopped id vs).map Voice.id = vs.map Voice.id := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      change ((markStoppedVoice id v) :: rest.map (markStoppedVoice id)).map Voice.id =
        v.id :: rest.map Voice.id
      simp only [List.map_cons, markStoppedVoice_id]
      change v.id :: (markStopped id rest).map Voice.id = v.id :: rest.map Voice.id
      rw [ih]

/-- 标记停止保持 id 唯一性。 -/
theorem idsUnique_markStopped (id : Nat) (vs : List Voice) (h : idsUnique vs) :
    idsUnique (markStopped id vs) := by
  unfold idsUnique at h ⊢
  rw [markStopped_ids]
  exact h

/-- 若列表中没有某个 id，则标记该 id 是空操作。 -/
theorem markStopped_eq_self (id : Nat) (vs : List Voice)
    (h : ∀ v ∈ vs, v.id ≠ id) : markStopped id vs = vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      have hv : v.id ≠ id := h v (by simp)
      have hrest : ∀ w ∈ rest, w.id ≠ id := by
        intro w hw
        exact h w (by simp [hw])
      change markStoppedVoice id v :: markStopped id rest = v :: rest
      rw [ih hrest]
      unfold markStoppedVoice
      simp [hv]

/-- 被抢占语音活跃且 id 唯一时，标记停止后活跃数恰减一。 -/
theorem activeCount_markStopped_of_mem_active (id : Nat) (vs : List Voice)
    (huniq : idsUnique vs)
    (hactive : ∃ v ∈ vs, v.id = id ∧ v.state = .active) :
    activeCount (markStopped id vs) + 1 = activeCount vs := by
  induction vs with
  | nil =>
      rcases hactive with ⟨_, hv, _⟩
      cases hv
  | cons v rest ih =>
      unfold idsUnique at huniq
      simp only [List.map_cons, List.nodup_cons] at huniq
      rcases hactive with ⟨w, hw, hwid, hwstate⟩
      by_cases hvid : v.id = id
      · have hv_active : v.state = .active := by
          cases hw with
          | head =>
              exact hwstate
          | tail _ htail =>
              have hmem : w.id ∈ rest.map Voice.id :=
                List.mem_map.mpr ⟨w, htail, rfl⟩
              have hne : w.id ≠ v.id := by
                intro heq
                have hmem' : v.id ∈ rest.map Voice.id := by
                  rw [← heq]
                  exact hmem
                exact huniq.1 hmem'
              exact False.elim (hne (hwid.trans hvid.symm))
        have hmark : markStopped id rest = rest := by
          apply markStopped_eq_self
          intro x hx hxid
          apply huniq.1
          rw [List.mem_map]
          exact ⟨x, hx, by rw [hxid, hvid]⟩
        have hstop_v : markStoppedVoice id v = { v with state := .stopped } := by
          simp [markStoppedVoice, hvid]
        have hleft : activeCount (markStopped id (v :: rest)) = activeCount rest := by
          change activeCount (markStoppedVoice id v :: markStopped id rest) = activeCount rest
          rw [hstop_v, hmark]
          simp [activeCount, voiceActive]
        have hright : activeCount (v :: rest) = 1 + activeCount rest := by
          simp [activeCount, voiceActive, hv_active]
        omega
      · have hmark_v : markStoppedVoice id v = v := by
          unfold markStoppedVoice
          simp [hvid]
        have hw_tail : w ∈ rest := by
          cases hw with
          | head =>
              exact False.elim (hvid hwid)
          | tail _ htail => exact htail
        have huniq_rest : idsUnique rest := by
          unfold idsUnique
          exact huniq.2
        have hrec := ih huniq_rest ⟨w, hw_tail, hwid, hwstate⟩
        have hleft : activeCount (markStopped id (v :: rest)) =
            voiceActive v + activeCount (markStopped id rest) := by
          change activeCount (markStoppedVoice id v :: markStopped id rest) =
            voiceActive v + activeCount (markStopped id rest)
          rw [hmark_v]
          simp [activeCount]
        have hright : activeCount (v :: rest) = voiceActive v + activeCount rest := rfl
        omega

/-- `eligibleBool` 为真当且仅当语音活跃且优先级严格低于 `p`。 -/
theorem eligibleBool_eq_true_iff (p : Nat) (v : Voice) :
    eligibleBool p v = true ↔ v.state = .active ∧ v.priority < p := by
  simp [eligibleBool]

/-- `keyLeBool` 为真当且仅当键 `(priority, id)` 字典序不增。 -/
theorem keyLeBool_eq_true_iff (a b : Voice) :
    keyLeBool a b = true ↔
      a.priority < b.priority ∨ (a.priority = b.priority ∧ a.id ≤ b.id) := by
  simp [keyLeBool]

/-- 键 `(priority, id)` 字典序的传递性。 -/
theorem keyLe_trans (a b c : Voice)
    (hab : a.priority < b.priority ∨ (a.priority = b.priority ∧ a.id ≤ b.id))
    (hbc : b.priority < c.priority ∨ (b.priority = c.priority ∧ b.id ≤ c.id)) :
    a.priority < c.priority ∨ (a.priority = c.priority ∧ a.id ≤ c.id) := by
  rcases hab with h | ⟨h1, h2⟩ <;> rcases hbc with h' | ⟨h1', h2'⟩ <;> omega

/-- 两个键中至少有一个不大于另一个。 -/
theorem keyLe_total (a b : Voice) :
    (a.priority < b.priority ∨ (a.priority = b.priority ∧ a.id ≤ b.id)) ∨
    (b.priority < a.priority ∨ (b.priority = a.priority ∧ b.id ≤ a.id)) := by
  by_cases hp : a.priority < b.priority
  · exact Or.inl (Or.inl hp)
  · by_cases heq : a.priority = b.priority
    · by_cases hid : a.id ≤ b.id
      · exact Or.inl (Or.inr ⟨heq, hid⟩)
      · exact Or.inr (Or.inr ⟨heq.symm, by omega⟩)
    · exact Or.inr (Or.inl (by omega))

/-- 选出的 victim 必来自原列表。 -/
theorem pickVictim_mem (p : Nat) (vs : List Voice) (v : Voice)
    (h : pickVictim p vs = some v) : v ∈ vs := by
  induction vs generalizing v with
  | nil => simp [pickVictim] at h
  | cons x rest ih =>
      simp only [pickVictim] at h
      cases hx : pickVictim p rest with
      | none =>
          simp only [hx] at h
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte, Option.some.injEq] at h
            subst v
            simp
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse] at h
      | some w =>
          simp only [hx] at h
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte] at h
            by_cases hle : keyLeBool x w
            · simp only [hle, ↓reduceIte, Option.some.injEq] at h
              subst v
              simp
            · have hfalse := bool_eq_false_of_not_true _ hle
              simp [hfalse, Option.some.injEq] at h
              subst v
              exact List.mem_cons_of_mem x (ih w hx)
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse, Option.some.injEq] at h
            subst v
            exact List.mem_cons_of_mem x (ih w hx)

/-- 选出的 victim 一定是活跃且优先级严格更低的可抢占语音。 -/
theorem pickVictim_eligible (p : Nat) (vs : List Voice) (v : Voice)
    (h : pickVictim p vs = some v) :
    v.state = .active ∧ v.priority < p := by
  induction vs generalizing v with
  | nil => simp [pickVictim] at h
  | cons x rest ih =>
      simp only [pickVictim] at h
      cases hx : pickVictim p rest with
      | none =>
          simp only [hx] at h
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte, Option.some.injEq] at h
            subst v
            exact (eligibleBool_eq_true_iff p x).mp hel
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse] at h
      | some w =>
          simp only [hx] at h
          have hw := ih w hx
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte] at h
            by_cases hle : keyLeBool x w
            · simp only [hle, ↓reduceIte, Option.some.injEq] at h
              subst v
              exact (eligibleBool_eq_true_iff p x).mp hel
            · have hfalse := bool_eq_false_of_not_true _ hle
              simp [hfalse, Option.some.injEq] at h
              subst v
              exact hw
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse, Option.some.injEq] at h
            subst v
            exact hw

/-- 若 `pickVictim = none`，则列表里没有可抢占语音。 -/
theorem pickVictim_none_all (p : Nat) (vs : List Voice)
    (h : pickVictim p vs = none) :
    ∀ v ∈ vs, ¬ (v.state = .active ∧ v.priority < p) := by
  induction vs with
  | nil =>
      intro v hv
      cases hv
  | cons x rest ih =>
      cases hx : pickVictim p rest with
      | none =>
          have hxnot : ¬ (x.state = .active ∧ x.priority < p) := by
            intro hxe
            have hel : eligibleBool p x = true := (eligibleBool_eq_true_iff p x).mpr hxe
            simp [pickVictim, hx, hel] at h
          intro v hv helig
          cases hv with
          | head =>
              exact hxnot helig
          | tail _ htail =>
              exact ih hx v htail helig
      | some w =>
          exfalso
          by_cases hel : eligibleBool p x
          · by_cases hle : keyLeBool x w <;> simp [pickVictim, hx, hel, hle] at h
          · simp [pickVictim, hx, hel] at h

/-- 若没有可抢占语音，则返回 `none`。 -/
theorem pickVictim_eq_none_of_no_eligible (p : Nat) (vs : List Voice)
    (h : ∀ v ∈ vs, v.state = .active → ¬ v.priority < p) :
    pickVictim p vs = none := by
  induction vs with
  | nil => rfl
  | cons x rest ih =>
      have hx : ¬ (x.state = .active ∧ x.priority < p) := by
        intro hx
        exact h x (by simp) hx.1 hx.2
      have hrest : pickVictim p rest = none := by
        apply ih
        intro v hv hvact
        exact h v (by simp [hv]) hvact
      have hxelig : eligibleBool p x = false := by
        simp [eligibleBool, hx]
      simp [pickVictim, hrest, hxelig]

/-- 若选出 `some v`，则它不劣于任何可抢占语音的键 `(priority, id)`。 -/
theorem pickVictim_min : ∀ (p : Nat) (vs : List Voice) (v : Voice),
    pickVictim p vs = some v →
    ∀ w ∈ vs, w.state = .active → w.priority < p →
      v.priority < w.priority ∨ (v.priority = w.priority ∧ v.id ≤ w.id) := by
  intro p vs
  induction vs with
  | nil => intro v h; simp [pickVictim] at h
  | cons x rest ih =>
      intro v hv w hw hwact hwprio
      simp only [pickVictim] at hv
      cases hx : pickVictim p rest with
      | none =>
          simp only [hx] at hv
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte, Option.some.injEq] at hv
            subst v
            cases hw with
            | head =>
                exact Or.inr ⟨rfl, Nat.le_refl _⟩
            | tail _ htail =>
                have hnone := pickVictim_none_all p rest hx w htail
                exact False.elim (hnone ⟨hwact, hwprio⟩)
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse] at hv
      | some y =>
          simp only [hx] at hv
          have hymin := ih y hx
          by_cases hel : eligibleBool p x
          · simp only [hel, ↓reduceIte] at hv
            by_cases hle : keyLeBool x y
            · simp only [hle, ↓reduceIte, Option.some.injEq] at hv
              subst v
              cases hw with
              | head =>
                  exact Or.inr ⟨rfl, Nat.le_refl _⟩
              | tail _ htail =>
                  have hxle := (keyLeBool_eq_true_iff x y).mp hle
                  have hyw := hymin w htail hwact hwprio
                  exact keyLe_trans x y w hxle hyw
            · have hfalse := bool_eq_false_of_not_true _ hle
              simp [hfalse, Option.some.injEq] at hv
              subst v
              cases hw with
              | head =>
                  rcases keyLe_total x y with hxy | hyx
                  · exact False.elim (hle ((keyLeBool_eq_true_iff x y).mpr hxy))
                  · exact hyx
              | tail _ htail =>
                  exact hymin w htail hwact hwprio
          · have hfalse := bool_eq_false_of_not_true _ hel
            simp [hfalse, Option.some.injEq] at hv
            subst v
            cases hw with
            | head =>
                exact False.elim (hel ((eligibleBool_eq_true_iff p x).mpr ⟨hwact, hwprio⟩))
            | tail _ htail =>
                exact hymin w htail hwact hwprio

/-- 新语音有空位时必定直接启动。 -/
theorem start_started_of_slot (pool : Pool) (p frames : Nat)
    (h : activeCount pool.voices < pool.maxActive) :
    (start pool p frames).1 = StartOutcome.started pool.nextId := by
  unfold start
  simp [h]

/-- `start` 保持活跃数不超过上限（需要 id 唯一）。 -/
theorem start_active_le (pool : Pool) (p frames : Nat)
    (hcap : activeCount pool.voices ≤ pool.maxActive)
    (huniq : idsUnique pool.voices) :
    activeCount (start pool p frames).2.voices ≤ pool.maxActive := by
  unfold start
  by_cases hfree : activeCount pool.voices < pool.maxActive
  · simp only [hfree, ↓reduceIte]
    rw [activeCount_append_active]
    omega
  · simp only [hfree, ↓reduceIte]
    cases hpick : pickVictim p pool.voices with
    | none =>
        rw [activeCount_append_virtual]
        omega
    | some victim =>
        rw [activeCount_append_active]
        have hmem := pickVictim_mem p pool.voices victim hpick
        have helig := pickVictim_eligible p pool.voices victim hpick
        have had : ∃ v ∈ pool.voices, v.id = victim.id ∧ v.state = .active :=
          ⟨victim, hmem, rfl, helig.1⟩
        have hmark := activeCount_markStopped_of_mem_active victim.id pool.voices huniq had
        omega

/-- 若发生抢占，victim 来自原列表、活跃、优先级严格更低、是键最小者，且在新池中为停止。 -/
theorem start_stolen_victim (pool : Pool) (p frames id victimId : Nat)
    (h : (start pool p frames).1 = StartOutcome.stolen id victimId) :
    ∃ v ∈ pool.voices,
      v.id = victimId ∧
      v.state = .active ∧
      v.priority < p ∧
      (∀ w ∈ pool.voices, w.state = .active ∧ w.priority < p →
        v.priority < w.priority ∨ (v.priority = w.priority ∧ v.id ≤ w.id)) ∧
      (∃ v' ∈ (start pool p frames).2.voices,
        v'.id = victimId ∧ v'.state = .stopped) := by
  unfold start at h
  by_cases hfree : activeCount pool.voices < pool.maxActive
  · simp only [hfree, ↓reduceIte] at h
    cases h
  · simp only [hfree, ↓reduceIte] at h
    cases hpick : pickVictim p pool.voices with
    | none =>
        simp only [hpick] at h
        cases h
    | some victim =>
        simp only [hpick, StartOutcome.stolen.injEq] at h
        rcases h with ⟨hvid, hvictim⟩
        subst id
        subst victimId
        have hmem := pickVictim_mem p pool.voices victim hpick
        have helig := pickVictim_eligible p pool.voices victim hpick
        have hmin : ∀ w ∈ pool.voices, w.state = .active ∧ w.priority < p →
            victim.priority < w.priority ∨ (victim.priority = w.priority ∧ victim.id ≤ w.id) := by
          intro w hw hwelig
          exact pickVictim_min p pool.voices victim hpick w hw hwelig.1 hwelig.2
        have hstopmem : (markStoppedVoice victim.id victim) ∈ markStopped victim.id pool.voices :=
          List.mem_map.mpr ⟨victim, hmem, rfl⟩
        have hstop : (markStoppedVoice victim.id victim).state = .stopped := by
          simp [markStoppedVoice]
        have hout : (start pool p frames).2.voices =
            markStopped victim.id pool.voices ++ [newVoice pool.nextId p frames .active] := by
          unfold start
          simp [hfree, hpick]
        refine ⟨victim, hmem, rfl, helig.1, helig.2, hmin, ?_⟩
        refine ⟨markStoppedVoice victim.id victim, ?_, markStoppedVoice_id victim.id victim, hstop⟩
        rw [hout]
        exact List.mem_append.mpr (Or.inl hstopmem)

/-- 若被虚拟化，则原池里没有任何严格更低优先级的活跃语音。 -/
theorem start_virtualized_no_lower (pool : Pool) (p frames id : Nat)
    (h : (start pool p frames).1 = StartOutcome.virtualized id) :
    ∀ v ∈ pool.voices, v.state = .active → p ≤ v.priority := by
  unfold start at h
  by_cases hfree : activeCount pool.voices < pool.maxActive
  · simp only [hfree, ↓reduceIte] at h
    cases h
  · simp only [hfree, ↓reduceIte] at h
    cases hpick : pickVictim p pool.voices with
    | none =>
        intro v hv hvact
        have hnot := pickVictim_none_all p pool.voices hpick v hv
        by_cases hlt : v.priority < p
        · exact False.elim (hnot ⟨hvact, hlt⟩)
        · omega
    | some victim =>
        simp only [hpick] at h
        cases h

/-- 池满且没有更低优先级的活跃语音时，新语音一定被虚拟化，不会抢占同/更高优先级。 -/
theorem start_full_no_lower_virtualizes (pool : Pool) (p frames : Nat)
    (hfull : pool.maxActive ≤ activeCount pool.voices)
    (hnolower : ∀ v ∈ pool.voices, v.state = .active → p ≤ v.priority) :
    ∃ id, (start pool p frames).1 = StartOutcome.virtualized id := by
  unfold start
  have hnotfree : ¬ activeCount pool.voices < pool.maxActive := by omega
  simp only [hnotfree, ↓reduceIte]
  have hnone : pickVictim p pool.voices = none := by
    apply pickVictim_eq_none_of_no_eligible
    intro v hv hvact hlt
    have := hnolower v hv hvact
    omega
  simp only [hnone]
  exact ⟨pool.nextId, rfl⟩

/-- 追加一条语音并保持 id 新鲜性（旧 id 严格小于新 id）。 -/
theorem idsFresh_snoc (vs : List Voice) (fresh : Nat) (v : Voice)
    (hfresh : ∀ x ∈ vs, x.id < fresh)
    (hvid : v.id = fresh) :
    ∀ x ∈ vs ++ [v], x.id < fresh + 1 := by
  intro x hx
  rw [List.mem_append] at hx
  cases hx with
  | inl h =>
      have := hfresh x h
      omega
  | inr h =>
      simp only [List.mem_singleton] at h
      subst x
      omega

/-- 向 id 唯一且都小于 `fresh` 的列表末尾追加 `id = fresh` 的语音后仍唯一。 -/
theorem idsUnique_append_fresh (vs : List Voice) (fresh : Nat) (v : Voice)
    (huniq : idsUnique vs)
    (hfresh : ∀ w ∈ vs, w.id < fresh)
    (hvid : v.id = fresh) :
    idsUnique (vs ++ [v]) := by
  unfold idsUnique at huniq ⊢
  have hmap : (vs ++ [v]).map Voice.id = vs.map Voice.id ++ [fresh] := by
    simp [List.map_append, hvid]
  rw [hmap, List.nodup_append]
  refine ⟨huniq, by simp, ?_⟩
  intro a ha b hb
  simp only [List.mem_singleton] at hb
  subst b
  rcases List.mem_map.mp ha with ⟨w, hw, rfl⟩
  have := hfresh w hw
  omega

/-- 标记停止保持 id 新鲜性。 -/
theorem idsFresh_markStopped (id : Nat) (vs : List Voice) (nextId : Nat)
    (h : idsFresh vs nextId) : idsFresh (markStopped id vs) nextId := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
  rw [markStoppedVoice_id]
  exact h u hu

/-- `start` 保持 id 唯一性（需要原列表唯一且 id 都小于 `nextId`）。 -/
theorem start_idsUnique (pool : Pool) (p frames : Nat)
    (huniq : idsUnique pool.voices)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    idsUnique (start pool p frames).2.voices := by
  unfold start
  by_cases hfree : activeCount pool.voices < pool.maxActive
  · simp only [hfree, ↓reduceIte]
    exact idsUnique_append_fresh pool.voices pool.nextId
      (newVoice pool.nextId p frames .active) huniq hfresh rfl
  · simp only [hfree, ↓reduceIte]
    cases hpick : pickVictim p pool.voices with
    | none =>
        exact idsUnique_append_fresh pool.voices pool.nextId
          (newVoice pool.nextId p frames .virtual) huniq hfresh rfl
    | some victim =>
        apply idsUnique_append_fresh (markStopped victim.id pool.voices) pool.nextId
          (newVoice pool.nextId p frames .active)
        · exact idsUnique_markStopped victim.id pool.voices huniq
        · exact idsFresh_markStopped victim.id pool.voices pool.nextId hfresh
        · rfl

/-- `start` 保持“所有旧 id 都小于下一个 id”。 -/
theorem start_idsFresh (pool : Pool) (p frames : Nat)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    ∀ v ∈ (start pool p frames).2.voices, v.id < (start pool p frames).2.nextId := by
  unfold start
  by_cases hfree : activeCount pool.voices < pool.maxActive
  · simp only [hfree, ↓reduceIte]
    exact idsFresh_snoc pool.voices pool.nextId
      (newVoice pool.nextId p frames .active) hfresh rfl
  · simp only [hfree, ↓reduceIte]
    cases hpick : pickVictim p pool.voices with
    | none =>
        exact idsFresh_snoc pool.voices pool.nextId
          (newVoice pool.nextId p frames .virtual) hfresh rfl
    | some victim =>
        apply idsFresh_snoc (markStopped victim.id pool.voices) pool.nextId
          (newVoice pool.nextId p frames .active)
        · exact idsFresh_markStopped victim.id pool.voices pool.nextId hfresh
        · rfl

/-- `start` 同时保持容量、id 唯一与 id 新鲜三个不变量。 -/
theorem start_invariants (pool : Pool) (p frames : Nat)
    (hcap : activeCount pool.voices ≤ pool.maxActive)
    (huniq : idsUnique pool.voices)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    activeCount (start pool p frames).2.voices ≤ pool.maxActive ∧
    idsUnique (start pool p frames).2.voices ∧
    (∀ v ∈ (start pool p frames).2.voices, v.id < (start pool p frames).2.nextId) :=
  ⟨start_active_le pool p frames hcap huniq,
   start_idsUnique pool p frames huniq hfresh,
   start_idsFresh pool p frames hfresh⟩

end Yue