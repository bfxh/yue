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

/-- 某个 id 是否存在于语音列表中。 -/
def hasVoiceBool (id : Nat) (vs : List Voice) : Bool :=
  decide (∃ v ∈ vs, v.id = id)

/-- 某个 id 是否对应至少一条虚拟语音。 -/
def hasVirtualBool (id : Nat) (vs : List Voice) : Bool :=
  decide (∃ v ∈ vs, v.id = id ∧ v.state = .virtual)

/-- 停止指定 id 的语音：命中时标记为停止并返回 `true`，否则池不变并返回 `false`。 -/
def stop (pool : Pool) (id : Nat) : Bool × Pool :=
  if hasVoiceBool id pool.voices then
    (true, { pool with voices := markStopped id pool.voices })
  else
    (false, pool)

/-- 把指定 id 的虚拟语音转为活跃；其他语音保持不变。 -/
def reviveVoice (id : Nat) (v : Voice) : Voice :=
  if v.id = id ∧ v.state = .virtual then
    { v with state := .active }
  else v

/-- 复活指定 id 的虚拟语音：池未满且存在该虚拟语音时成功并返回 `true`，否则池不变。 -/
def revive (pool : Pool) (id : Nat) : Bool × Pool :=
  if activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices then
    (true, { pool with voices := pool.voices.map (reviveVoice id) })
  else
    (false, pool)

/-- `hasVoiceBool` 为真当且仅当列表中存在该 id。 -/
theorem hasVoiceBool_eq_true_iff (id : Nat) (vs : List Voice) :
    hasVoiceBool id vs = true ↔ ∃ v ∈ vs, v.id = id := by
  simp [hasVoiceBool]

/-- `hasVirtualBool` 为真当且仅当列表中存在该 id 的虚拟语音。 -/
theorem hasVirtualBool_eq_true_iff (id : Nat) (vs : List Voice) :
    hasVirtualBool id vs = true ↔ ∃ v ∈ vs, v.id = id ∧ v.state = .virtual := by
  simp [hasVirtualBool]

/-- 标记停止是幂等的。 -/
theorem markStoppedVoice_idem (id : Nat) (v : Voice) :
    markStoppedVoice id (markStoppedVoice id v) = markStoppedVoice id v := by
  unfold markStoppedVoice
  by_cases h : v.id = id <;> simp [h]

/-- 对整个列表标记停止是幂等的。 -/
theorem markStopped_idem (id : Nat) (vs : List Voice) :
    markStopped id (markStopped id vs) = markStopped id vs := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      simp [markStopped, markStoppedVoice_idem]

/-- 标记停止保持“该 id 是否存在”。 -/
theorem hasVoiceBool_markStopped (id : Nat) (vs : List Voice) :
    hasVoiceBool id (markStopped id vs) = hasVoiceBool id vs := by
  by_cases hb : hasVoiceBool id vs = true
  · have hb' : hasVoiceBool id (markStopped id vs) = true := by
      rw [hasVoiceBool_eq_true_iff] at hb ⊢
      rcases hb with ⟨v, hv, hvid⟩
      exact ⟨markStoppedVoice id v, List.mem_map.mpr ⟨v, hv, rfl⟩,
        by rw [markStoppedVoice_id, hvid]⟩
    rw [hb, hb']
  · have hbf := bool_eq_false_of_not_true _ hb
    have hb' : hasVoiceBool id (markStopped id vs) = false := by
      cases hm : hasVoiceBool id (markStopped id vs) with
      | false => rfl
      | true =>
          rw [hasVoiceBool_eq_true_iff] at hm
          rcases hm with ⟨v, hv, hvid⟩
          rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
          have huid : u.id = id := by
            rw [← markStoppedVoice_id id u]
            exact hvid
          have hu_true : hasVoiceBool id vs = true :=
            (hasVoiceBool_eq_true_iff id vs).mpr ⟨u, hu, huid⟩
          rw [hbf] at hu_true
          cases hu_true
    rw [hb', hbf]

/-- `stop` 返回 `true` 当且仅当列表中原来存在该 id。 -/
theorem stop_fst_eq_true_iff (pool : Pool) (id : Nat) :
    (stop pool id).1 = true ↔ hasVoiceBool id pool.voices = true := by
  unfold stop
  by_cases hb : hasVoiceBool id pool.voices = true <;> simp [hb]

/-- 标记停止后，所有匹配该 id 的语音状态都是 `stopped`。 -/
theorem markStopped_mem_state_of_id (id : Nat) (vs : List Voice) (v : Voice)
    (hv : v ∈ markStopped id vs) (hvid : v.id = id) : v.state = .stopped := by
  rcases List.mem_map.mp hv with ⟨u, _, rfl⟩
  have huid : u.id = id := by
    rw [← markStoppedVoice_id id u]
    exact hvid
  simp [markStoppedVoice, huid]

/-- 标记停止后，不存在该 id 的虚拟语音。 -/
theorem hasVirtualBool_markStopped_false (id : Nat) (vs : List Voice) :
    hasVirtualBool id (markStopped id vs) = false := by
  cases hb : hasVirtualBool id (markStopped id vs) with
  | false => rfl
  | true =>
      rcases (hasVirtualBool_eq_true_iff id (markStopped id vs)).mp hb with
        ⟨v, hv, hvid, hvirt⟩
      have hstop := markStopped_mem_state_of_id id vs v hv hvid
      rw [hstop] at hvirt
      cases hvirt

/-- `stop` 命中时返回 `true`，并把目标 id 标记为停止。 -/
theorem stop_voices_of_hit (pool : Pool) (id : Nat)
    (h : hasVoiceBool id pool.voices = true) :
    (stop pool id).1 = true ∧
    (stop pool id).2.voices = markStopped id pool.voices := by
  unfold stop
  simp [h]

/-- `stop` 命中后，新池中存在同 id 且状态为 `stopped` 的语音。 -/
theorem stop_hit_marks_stopped (pool : Pool) (id : Nat)
    (h : hasVoiceBool id pool.voices = true) :
    ∃ v' ∈ (stop pool id).2.voices, v'.id = id ∧ v'.state = .stopped := by
  rcases (hasVoiceBool_eq_true_iff id pool.voices).mp h with ⟨v, hv, hvid⟩
  have hstop := stop_voices_of_hit pool id h
  rw [hstop.2]
  refine ⟨markStoppedVoice id v, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_, ?_⟩
  · rw [markStoppedVoice_id, hvid]
  · simp [markStoppedVoice, hvid]

/-- `stop` 不增加活跃语音数。 -/
theorem stop_activeCount_le (pool : Pool) (id : Nat) :
    activeCount (stop pool id).2.voices ≤ activeCount pool.voices := by
  unfold stop
  by_cases hb : hasVoiceBool id pool.voices = true
  · rw [ite_eq_left hb]
    exact activeCount_markStopped_le id pool.voices
  · rw [ite_eq_right hb]
    exact Nat.le_refl _

/-- 目标活跃且 id 唯一时，`stop` 恰使活跃数减一。 -/
theorem stop_activeCount_of_active_hit (pool : Pool) (id : Nat)
    (huniq : idsUnique pool.voices)
    (hact : ∃ v ∈ pool.voices, v.id = id ∧ v.state = .active) :
    activeCount (stop pool id).2.voices + 1 = activeCount pool.voices := by
  have hhit : hasVoiceBool id pool.voices = true := by
    rcases hact with ⟨v, hv, hvid, _⟩
    exact (hasVoiceBool_eq_true_iff id pool.voices).mpr ⟨v, hv, hvid⟩
  have hstop := stop_voices_of_hit pool id hhit
  rw [hstop.2]
  exact activeCount_markStopped_of_mem_active id pool.voices huniq hact

/-- `stop` 保持 id 唯一性。 -/
theorem stop_idsUnique (pool : Pool) (id : Nat) (huniq : idsUnique pool.voices) :
    idsUnique (stop pool id).2.voices := by
  unfold stop
  by_cases hb : hasVoiceBool id pool.voices = true
  · rw [ite_eq_left hb]
    exact idsUnique_markStopped id pool.voices huniq
  · rw [ite_eq_right hb]
    exact huniq

/-- `stop` 保持“所有 id 小于下一个 id”。 -/
theorem stop_idsFresh (pool : Pool) (id : Nat)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    ∀ v ∈ (stop pool id).2.voices, v.id < (stop pool id).2.nextId := by
  unfold stop
  by_cases hb : hasVoiceBool id pool.voices = true
  · rw [ite_eq_left hb]
    exact idsFresh_markStopped id pool.voices pool.nextId hfresh
  · rw [ite_eq_right hb]
    exact hfresh

/-- `stop` 同时保持容量、id 唯一与 id 新鲜三个不变量。 -/
theorem stop_invariants (pool : Pool) (id : Nat)
    (hcap : activeCount pool.voices ≤ pool.maxActive)
    (huniq : idsUnique pool.voices)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    activeCount (stop pool id).2.voices ≤ pool.maxActive ∧
    idsUnique (stop pool id).2.voices ∧
    (∀ v ∈ (stop pool id).2.voices, v.id < (stop pool id).2.nextId) :=
  ⟨Nat.le_trans (stop_activeCount_le pool id) hcap,
   stop_idsUnique pool id huniq,
   stop_idsFresh pool id hfresh⟩

/-- 对同一 id 连续 `stop` 是幂等的（语音列表不变）。 -/
theorem stop_idempotent_voices (pool : Pool) (id : Nat) :
    (stop (stop pool id).2 id).2.voices = (stop pool id).2.voices := by
  unfold stop
  by_cases hb : hasVoiceBool id pool.voices = true
  · have h1 : hasVoiceBool id (markStopped id pool.voices) = true := by
      rw [hasVoiceBool_markStopped, hb]
    simp only [hb, h1, ↓reduceIte]
    exact markStopped_idem id pool.voices
  · have hbf := bool_eq_false_of_not_true _ hb
    simp [hbf]

/-- `reviveVoice` 不改变语音 id。 -/
theorem reviveVoice_id (id : Nat) (v : Voice) : (reviveVoice id v).id = v.id := by
  unfold reviveVoice
  split <;> rfl

/-- `stopped` 语音不会被 `reviveVoice` 改变。 -/
theorem reviveVoice_stopped (id : Nat) (v : Voice) (h : v.state = .stopped) :
    reviveVoice id v = v := by
  unfold reviveVoice
  have hnot : ¬ (v.id = id ∧ v.state = .virtual) := by
    intro hc
    rw [h] at hc
    cases hc.2
  simp [hnot]

/-- `reviveVoice` 不改变语音的 id 列表。 -/
theorem revive_ids (id : Nat) (vs : List Voice) :
    (vs.map (reviveVoice id)).map Voice.id = vs.map Voice.id := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      simp [List.map_cons, reviveVoice_id, ih]

/-- `reviveVoice` 保持 id 唯一性。 -/
theorem idsUnique_revive (id : Nat) (vs : List Voice) (h : idsUnique vs) :
    idsUnique (vs.map (reviveVoice id)) := by
  unfold idsUnique at h ⊢
  rw [revive_ids]
  exact h

/-- `reviveVoice` 保持 id 新鲜性。 -/
theorem idsFresh_revive (id : Nat) (vs : List Voice) (nextId : Nat)
    (h : idsFresh vs nextId) :
    idsFresh (vs.map (reviveVoice id)) nextId := by
  intro v hv
  rcases List.mem_map.mp hv with ⟨u, hu, rfl⟩
  rw [reviveVoice_id]
  exact h u hu

/-- `reviveVoice` 不减少语音的活跃贡献。 -/
theorem voiceActive_reviveVoice_le (id : Nat) (v : Voice) :
    voiceActive v ≤ voiceActive (reviveVoice id v) := by
  unfold reviveVoice
  by_cases hc : v.id = id ∧ v.state = .virtual
  · simp [hc, voiceActive]
  · simp [hc]

/-- `reviveVoice` 最多让一条语音的活跃贡献增加一。 -/
theorem voiceActive_reviveVoice_le_succ (id : Nat) (v : Voice) :
    voiceActive (reviveVoice id v) ≤ voiceActive v + 1 := by
  unfold reviveVoice
  by_cases hc : v.id = id ∧ v.state = .virtual
  · simp [hc, voiceActive]
  · simp [hc]

/-- 复活映射不减少整个列表的活跃数。 -/
theorem activeCount_revive_le (id : Nat) (vs : List Voice) :
    activeCount vs ≤ activeCount (vs.map (reviveVoice id)) := by
  induction vs with
  | nil => simp [activeCount]
  | cons v rest ih =>
      simp only [List.map_cons, activeCount]
      have hv := voiceActive_reviveVoice_le id v
      omega

/-- id 唯一且存在目标虚拟语音时，复活映射恰使活跃数加一。 -/
theorem activeCount_revive_eq_add (id : Nat) (vs : List Voice)
    (huniq : idsUnique vs)
    (hex : ∃ v ∈ vs, v.id = id ∧ v.state = .virtual) :
    activeCount (vs.map (reviveVoice id)) = activeCount vs + 1 := by
  induction vs with
  | nil =>
      rcases hex with ⟨_, hv, _⟩
      cases hv
  | cons x rest ih =>
      unfold idsUnique at huniq
      simp only [List.map_cons, List.nodup_cons] at huniq
      rcases hex with ⟨w, hw, hwid, hwstate⟩
      by_cases hxid : x.id = id
      · have hxstate : x.state = .virtual := by
          cases hw with
          | head => exact hwstate
          | tail _ htail =>
              have hmem : w.id ∈ rest.map Voice.id := List.mem_map.mpr ⟨w, htail, rfl⟩
              have hne : w.id ≠ x.id := by
                intro heq
                apply huniq.1
                have hmem' : x.id ∈ rest.map Voice.id := by
                  rw [← heq]
                  exact hmem
                exact hmem'
              exact False.elim (hne (hwid.trans hxid.symm))
        have hrest_no : ¬ ∃ u ∈ rest, u.id = id ∧ u.state = .virtual := by
          rintro ⟨u, hu, huid, _⟩
          apply huniq.1
          have hux : u.id = x.id := huid.trans hxid.symm
          have hmem : u.id ∈ rest.map Voice.id := List.mem_map.mpr ⟨u, hu, rfl⟩
          simpa [hux] using hmem
        have hrest_same : rest.map (reviveVoice id) = rest := by
          have hmap : rest.map (reviveVoice id) = rest.map (fun x => x) := by
            apply List.map_congr_left
            intro u hu
            unfold reviveVoice
            have hnot : ¬ (u.id = id ∧ u.state = .virtual) := by
              intro hc
              exact hrest_no ⟨u, hu, hc⟩
            simp [hnot]
          simpa using hmap
        have hxmap : reviveVoice id x = { x with state := .active } := by
          unfold reviveVoice
          simp [hxid, hxstate]
        have hleft : activeCount ((x :: rest).map (reviveVoice id)) = 1 + activeCount rest := by
          simp only [List.map_cons, activeCount]
          rw [hxmap, hrest_same]
          simp [voiceActive]
        have hright : activeCount (x :: rest) = activeCount rest := by
          simp [activeCount, voiceActive, hxstate]
        omega
      · have hw_tail : w ∈ rest := by
          cases hw with
          | head => exact False.elim (hxid hwid)
          | tail _ htail => exact htail
        have hrec := ih huniq.2 ⟨w, hw_tail, hwid, hwstate⟩
        have hxmap : reviveVoice id x = x := by
          unfold reviveVoice
          have hnot : ¬ (x.id = id ∧ x.state = .virtual) := fun hc => hxid hc.1
          simp [hnot]
        simp only [List.map_cons, activeCount]
        rw [hxmap]
        omega

/-- id 唯一时，复活映射最多让整个列表的活跃数增加一。 -/
theorem activeCount_revive_le_succ (id : Nat) (vs : List Voice)
    (huniq : idsUnique vs) :
    activeCount (vs.map (reviveVoice id)) ≤ activeCount vs + 1 := by
  by_cases hb : hasVirtualBool id vs = true
  · have hex := (hasVirtualBool_eq_true_iff id vs).mp hb
    have heq := activeCount_revive_eq_add id vs huniq hex
    omega
  · have hbf := bool_eq_false_of_not_true _ hb
    have hsame : vs.map (reviveVoice id) = vs := by
      have hmap : vs.map (reviveVoice id) = vs.map (fun x => x) := by
        apply List.map_congr_left
        intro v hv
        unfold reviveVoice
        have hnot : ¬ (v.id = id ∧ v.state = .virtual) := by
          intro hc
          have htrue : hasVirtualBool id vs = true :=
            (hasVirtualBool_eq_true_iff id vs).mpr ⟨v, hv, hc.1, hc.2⟩
          rw [hbf] at htrue
          cases htrue
        simp [hnot]
      simpa using hmap
    rw [hsame]
    omega

/-- `revive` 成功时返回 `true`，并把语音列表映射为 `reviveVoice id`。 -/
theorem revive_voices_of_hit (pool : Pool) (id : Nat)
    (h : activeCount pool.voices < pool.maxActive ∧
      hasVirtualBool id pool.voices = true) :
    (revive pool id).1 = true ∧
    (revive pool id).2.voices = pool.voices.map (reviveVoice id) := by
  unfold revive
  simp [h]

/-- `revive` 返回 `true` 当且仅当池未满且存在目标虚拟语音。 -/
theorem revive_fst_eq_true_iff (pool : Pool) (id : Nat) :
    (revive pool id).1 = true ↔
      activeCount pool.voices < pool.maxActive ∧
      hasVirtualBool id pool.voices = true := by
  unfold revive
  by_cases hc : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true
  · rw [ite_eq_left hc]
    exact ⟨fun _ => hc, fun _ => rfl⟩
  · rw [ite_eq_right hc]
    simp [hc]

/-- 复活成功时，新池中存在同 id、保持优先级与帧位置且状态为 `active` 的语音。 -/
theorem revive_marks_active_of_mem (pool : Pool) (id : Nat) (v : Voice)
    (hv : v ∈ pool.voices) (hvid : v.id = id) (hvirt : v.state = .virtual)
    (hslot : activeCount pool.voices < pool.maxActive) :
    (revive pool id).1 = true ∧
    ∃ v' ∈ (revive pool id).2.voices,
      v'.id = id ∧ v'.priority = v.priority ∧ v'.frames = v.frames ∧
      v'.state = .active := by
  have hbv : hasVirtualBool id pool.voices = true :=
    (hasVirtualBool_eq_true_iff id pool.voices).mpr ⟨v, hv, hvid, hvirt⟩
  have hcond : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true :=
    ⟨hslot, hbv⟩
  have hres := revive_voices_of_hit pool id hcond
  refine ⟨hres.1, ?_⟩
  rw [hres.2]
  refine ⟨reviveVoice id v, List.mem_map.mpr ⟨v, hv, rfl⟩, ?_, ?_, ?_, ?_⟩
  · rw [reviveVoice_id, hvid]
  · unfold reviveVoice
    simp [hvid, hvirt]
  · unfold reviveVoice
    simp [hvid, hvirt]
  · unfold reviveVoice
    simp [hvid, hvirt]

/-- `revive` 保持活跃数不超过上限（需要原池已满足上限且 id 唯一）。 -/
theorem revive_activeCount_le (pool : Pool) (id : Nat)
    (hcap : activeCount pool.voices ≤ pool.maxActive)
    (huniq : idsUnique pool.voices) :
    activeCount (revive pool id).2.voices ≤ pool.maxActive := by
  unfold revive
  by_cases hc : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true
  · rw [ite_eq_left hc]
    change activeCount (pool.voices.map (reviveVoice id)) ≤ pool.maxActive
    have hs := activeCount_revive_le_succ id pool.voices huniq
    omega
  · rw [ite_eq_right hc]
    exact hcap

/-- 池未满、目标为虚拟语音且 id 唯一时，`revive` 恰使活跃数加一。 -/
theorem revive_activeCount_of_virtual_hit (pool : Pool) (id : Nat)
    (huniq : idsUnique pool.voices) (hslot : activeCount pool.voices < pool.maxActive)
    (hex : ∃ v ∈ pool.voices, v.id = id ∧ v.state = .virtual) :
    activeCount (revive pool id).2.voices = activeCount pool.voices + 1 := by
  have hbv : hasVirtualBool id pool.voices = true :=
    (hasVirtualBool_eq_true_iff id pool.voices).mpr hex
  have hcond : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true :=
    ⟨hslot, hbv⟩
  have hres := revive_voices_of_hit pool id hcond
  rw [hres.2]
  exact activeCount_revive_eq_add id pool.voices huniq hex

/-- `revive` 保持 id 唯一性。 -/
theorem revive_idsUnique (pool : Pool) (id : Nat) (huniq : idsUnique pool.voices) :
    idsUnique (revive pool id).2.voices := by
  unfold revive
  by_cases hc : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true
  · rw [ite_eq_left hc]
    exact idsUnique_revive id pool.voices huniq
  · rw [ite_eq_right hc]
    exact huniq

/-- `revive` 保持“所有 id 小于下一个 id”。 -/
theorem revive_idsFresh (pool : Pool) (id : Nat)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    ∀ v ∈ (revive pool id).2.voices, v.id < (revive pool id).2.nextId := by
  unfold revive
  by_cases hc : activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true
  · rw [ite_eq_left hc]
    exact idsFresh_revive id pool.voices pool.nextId hfresh
  · rw [ite_eq_right hc]
    exact hfresh

/-- 池满时 `revive` 失败且池不变。 -/
theorem revive_full (pool : Pool) (id : Nat)
    (hfull : pool.maxActive ≤ activeCount pool.voices) :
    revive pool id = (false, pool) := by
  unfold revive
  have hnot : ¬ (activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true) := by
    intro hc
    omega
  rw [ite_eq_right hnot]

/-- 不存在目标虚拟语音时 `revive` 失败且池不变。 -/
theorem revive_no_virtual (pool : Pool) (id : Nat)
    (h : ∀ v ∈ pool.voices, v.id = id → v.state ≠ .virtual) :
    revive pool id = (false, pool) := by
  have hb : hasVirtualBool id pool.voices = false := by
    cases hv : hasVirtualBool id pool.voices with
    | false => rfl
    | true =>
        rcases (hasVirtualBool_eq_true_iff id pool.voices).mp hv with ⟨v, hvm, hvid, hvirt⟩
        exact False.elim (h v hvm hvid hvirt)
  unfold revive
  have hnot : ¬ (activeCount pool.voices < pool.maxActive ∧ hasVirtualBool id pool.voices = true) := by
    intro hc
    rw [hb] at hc
    cases hc.2
  rw [ite_eq_right hnot]

/-- 已停止的语音不能被 `revive` 复活：停止后池不变且返回 `false`。 -/
theorem revive_after_stop (pool : Pool) (id : Nat)
    (h : hasVoiceBool id pool.voices = true) :
    (revive (stop pool id).2 id).1 = false ∧
    (revive (stop pool id).2 id).2 = (stop pool id).2 := by
  have hstop := stop_voices_of_hit pool id h
  have hnov : hasVirtualBool id (stop pool id).2.voices = false := by
    rw [hstop.2]
    exact hasVirtualBool_markStopped_false id pool.voices
  have hnot : ¬ (activeCount (stop pool id).2.voices < (stop pool id).2.maxActive ∧
      hasVirtualBool id (stop pool id).2.voices = true) := by
    intro hc
    rw [hnov] at hc
    cases hc.2
  unfold revive
  rw [ite_eq_right hnot]
  simp

/-- `revive` 同时保持容量、id 唯一与 id 新鲜三个不变量。 -/
theorem revive_invariants (pool : Pool) (id : Nat)
    (hcap : activeCount pool.voices ≤ pool.maxActive)
    (huniq : idsUnique pool.voices)
    (hfresh : ∀ v ∈ pool.voices, v.id < pool.nextId) :
    activeCount (revive pool id).2.voices ≤ pool.maxActive ∧
    idsUnique (revive pool id).2.voices ∧
    (∀ v ∈ (revive pool id).2.voices, v.id < (revive pool id).2.nextId) :=
  ⟨revive_activeCount_le pool id hcap huniq,
   revive_idsUnique pool id huniq,
   revive_idsFresh pool id hfresh⟩

/-- 按存储顺序列出活跃语音的 id。 -/
def activeIds : List Voice → List Nat
  | [] => []
  | v :: vs =>
      match v.state with
      | .active => v.id :: activeIds vs
      | _ => activeIds vs

/-- 把活跃语音 id 按存储顺序写入缓冲区模型；成功返回（写入数，写入后的缓冲区）。 -/
def writeActiveAux : List Voice → List Nat → Option (Nat × List Nat)
  | [], buf => some (0, buf)
  | v :: vs, buf =>
      match v.state with
      | .active =>
          match buf with
          | [] => none
          | _ :: bs =>
              match writeActiveAux vs bs with
              | some (n, out) => some (n + 1, v.id :: out)
              | none => none
      | _ => writeActiveAux vs buf

/-- `active_ids_into` 的纯函数模型：容量不足返回 `Except.error activeCount`；
成功返回写入数和只改写前缀的新缓冲区。 -/
def activeIdsInto (vs : List Voice) (buf : List Nat) : Except Nat (Nat × List Nat) :=
  if buf.length < activeCount vs then
    .error (activeCount vs)
  else
    match writeActiveAux vs buf with
    | some (n, out) => .ok (n, out)
    | none => .error (activeCount vs)

/-- 活跃数与按存储顺序列出的活跃 id 长度一致。 -/
theorem activeCount_eq_length_activeIds (vs : List Voice) :
    activeCount vs = (activeIds vs).length := by
  induction vs with
  | nil => rfl
  | cons v rest ih =>
      cases hv : v.state <;> simp [activeCount, voiceActive, activeIds, hv, ih]
      omega

/-- 写入辅助函数失败当且仅当缓冲区长度小于活跃语音数。 -/
theorem writeActiveAux_none_iff (vs : List Voice) (buf : List Nat) :
    writeActiveAux vs buf = none ↔ buf.length < activeCount vs := by
  induction vs generalizing buf with
  | nil => simp [writeActiveAux, activeCount]
  | cons v rest ih =>
      cases hv : v.state with
      | active =>
          cases buf with
          | nil =>
              simp [writeActiveAux, activeCount, voiceActive, hv]
              omega
          | cons b bs =>
              constructor
              · intro h
                cases hw : writeActiveAux rest bs with
                | none =>
                    have hlt : bs.length < activeCount rest := (ih bs).mp hw
                    simp only [activeCount, voiceActive, hv, List.length_cons]
                    omega
                | some p =>
                    simp [writeActiveAux, hv, hw] at h
              · intro h
                have hlt : bs.length < activeCount rest := by
                  simp only [activeCount, voiceActive, hv, List.length_cons] at h
                  omega
                have hw : writeActiveAux rest bs = none := (ih bs).mpr hlt
                simp [writeActiveAux, hv, hw]
      | virtual =>
          simp [writeActiveAux, activeCount, voiceActive, hv, ih buf]
      | stopped =>
          simp [writeActiveAux, activeCount, voiceActive, hv, ih buf]

/-- 写入成功时的精确语义：写入数等于活跃数、长度不变、前缀恰为活跃 id、尾部不变。 -/
theorem writeActiveAux_spec (vs : List Voice) (buf : List Nat) (n : Nat) (out : List Nat)
    (h : writeActiveAux vs buf = some (n, out)) :
    n = activeCount vs ∧ out.length = buf.length ∧
    out.take n = activeIds vs ∧ out.drop n = buf.drop n := by
  induction vs generalizing buf n out with
  | nil =>
      simp [writeActiveAux] at h
      rcases h with ⟨rfl, rfl⟩
      simp [activeCount, activeIds]
  | cons v rest ih =>
      cases hv : v.state with
      | active =>
          cases buf with
          | nil => simp [writeActiveAux, hv] at h
          | cons b bs =>
              simp only [writeActiveAux, hv] at h
              cases hw : writeActiveAux rest bs with
              | none => simp [hw] at h
              | some pair =>
                  rcases pair with ⟨m, o⟩
                  simp [hw] at h
                  rcases h with ⟨rfl, rfl⟩
                  have hs := ih bs m o hw
                  refine ⟨?_, ?_, ?_, ?_⟩
                  · simp only [activeCount, voiceActive, hv]
                    omega
                  · simp [hs.2.1]
                  · simp [List.take_succ_cons, hs.2.2.1, activeIds, hv]
                  · simp [List.drop_succ_cons, hs.2.2.2]
      | virtual =>
          simp only [writeActiveAux, hv] at h
          have hs := ih buf n out h
          refine ⟨?_, hs.2.1, ?_, hs.2.2.2⟩
          · simp only [activeCount, voiceActive, hv]
            omega
          · simp [activeIds, hv, hs.2.2.1]
      | stopped =>
          simp only [writeActiveAux, hv] at h
          have hs := ih buf n out h
          refine ⟨?_, hs.2.1, ?_, hs.2.2.2⟩
          · simp only [activeCount, voiceActive, hv]
            omega
          · simp [activeIds, hv, hs.2.2.1]

/-- 缓冲区足够时写入必定成功，且写入数等于活跃数。 -/
theorem writeActiveAux_some_of_ge (vs : List Voice) (buf : List Nat)
    (hge : activeCount vs ≤ buf.length) :
    ∃ out : List Nat, writeActiveAux vs buf = some (activeCount vs, out) := by
  have hnot : writeActiveAux vs buf ≠ none := by
    intro hn
    have hlt : buf.length < activeCount vs := (writeActiveAux_none_iff vs buf).mp hn
    omega
  cases hw : writeActiveAux vs buf with
  | none => exact False.elim (hnot hw)
  | some pair =>
      rcases pair with ⟨n, out⟩
      have hs := writeActiveAux_spec vs buf n out hw
      exact ⟨out, by rw [← hs.1]⟩

/-- 容量不足时 `activeIdsInto` 返回 `Except.error activeCount`。 -/
theorem activeIdsInto_short_error (vs : List Voice) (buf : List Nat)
    (h : buf.length < activeCount vs) :
    activeIdsInto vs buf = .error (activeCount vs) := by
  simp [activeIdsInto, h]

/-- `activeIdsInto` 返回错误当且仅当容量不足，且错误值恰为活跃语音数。 -/
theorem activeIdsInto_error_iff (vs : List Voice) (buf : List Nat) (k : Nat) :
    activeIdsInto vs buf = .error k ↔ buf.length < activeCount vs ∧ k = activeCount vs := by
  by_cases h : buf.length < activeCount vs
  · simp [activeIdsInto, h]
    omega
  · have hge : activeCount vs ≤ buf.length := by omega
    obtain ⟨out, hw⟩ := writeActiveAux_some_of_ge vs buf hge
    have hok : activeIdsInto vs buf = .ok (activeCount vs, out) := by
      simp [activeIdsInto, h, hw]
    rw [hok]
    simp [h]

/-- 缓冲区足够时 `activeIdsInto` 成功，且新缓冲区满足前缀/尾部/长度规格。 -/
theorem activeIdsInto_ok_of_ge (vs : List Voice) (buf : List Nat)
    (hge : activeCount vs ≤ buf.length) :
    ∃ out : List Nat,
      activeIdsInto vs buf = .ok (activeCount vs, out) ∧
      out.length = buf.length ∧
      out.take (activeCount vs) = activeIds vs ∧
      out.drop (activeCount vs) = buf.drop (activeCount vs) := by
  obtain ⟨out, hw⟩ := writeActiveAux_some_of_ge vs buf hge
  have hnot : ¬ buf.length < activeCount vs := by omega
  have hres : activeIdsInto vs buf = .ok (activeCount vs, out) := by
    simp [activeIdsInto, hnot, hw]
  have hs := writeActiveAux_spec vs buf (activeCount vs) out hw
  exact ⟨out, hres, hs.2.1, hs.2.2.1, hs.2.2.2⟩

/-- `activeIdsInto` 的任何成功结果都满足与 `writeActiveAux_spec` 相同的精确规格。 -/
theorem activeIdsInto_ok_spec (vs : List Voice) (buf : List Nat) (n : Nat) (out : List Nat)
    (h : activeIdsInto vs buf = .ok (n, out)) :
    n = activeCount vs ∧ out.length = buf.length ∧
    out.take n = activeIds vs ∧ out.drop n = buf.drop n := by
  unfold activeIdsInto at h
  by_cases hshort : buf.length < activeCount vs
  · simp [hshort] at h
  · simp only [hshort, ↓reduceIte] at h
    cases hw : writeActiveAux vs buf with
    | none => simp [hw] at h
    | some pair =>
        rcases pair with ⟨m, o⟩
        simp [hw] at h
        rcases h with ⟨rfl, rfl⟩
        exact writeActiveAux_spec vs buf m o hw

/-- `activeIdsInto` 存在成功结果当且仅当缓冲区长度不小于活跃语音数。 -/
theorem activeIdsInto_ok_exists_iff (vs : List Voice) (buf : List Nat) :
    (∃ n out, activeIdsInto vs buf = .ok (n, out)) ↔ activeCount vs ≤ buf.length := by
  constructor
  · intro hex
    rcases hex with ⟨n, out, h⟩
    by_cases hshort : buf.length < activeCount vs
    · simp [activeIdsInto, hshort] at h
    · omega
  · intro hge
    obtain ⟨out, hres, _⟩ := activeIdsInto_ok_of_ge vs buf hge
    exact ⟨activeCount vs, out, hres⟩

/-- 没有活跃语音时，任意缓冲区（包括空缓冲区）都成功写入 0 且原样保留。 -/
theorem activeIdsInto_zero (vs : List Voice) (buf : List Nat) (hzero : activeCount vs = 0) :
    activeIdsInto vs buf = .ok (0, buf) := by
  have hge : activeCount vs ≤ buf.length := by omega
  obtain ⟨out, hres, hlen, htake, hdrop⟩ := activeIdsInto_ok_of_ge vs buf hge
  rw [hzero] at hres hdrop
  simp only [List.drop_zero] at hdrop
  rw [hdrop] at hres
  simpa [hzero] using hres


/-! ## Rust 保留上限淘汰与 id 回绕的离散模型 -/

/-- 非活跃（`Virtual`/`Stopped`）语音计数。 -/
def retainedCount : List Voice → Nat
  | [] => 0
  | v :: vs =>
      (match v.state with | .active => 0 | _ => 1) + retainedCount vs

/-- 删除列表中第一条非活跃语音（对应 Rust 淘汰最旧保留语音的前半段）。 -/
def dropFirstRetained : List Voice → Option (List Voice)
  | [] => none
  | v :: vs =>
      if v.state = .active then
        match dropFirstRetained vs with
        | none => none
        | some rest => some (v :: rest)
      else some vs

/-- 删除一条非活跃语音不改变活跃计数。 -/
theorem activeCount_dropFirstRetained (vs rest : List Voice)
    (h : dropFirstRetained vs = some rest) : activeCount rest = activeCount vs := by
  induction vs generalizing rest with
  | nil => simp [dropFirstRetained] at h
  | cons v vs ih =>
      by_cases hv : v.state = .active
      · simp only [dropFirstRetained, hv, ite_true] at h
        cases hd : dropFirstRetained vs with
        | none => simp [hd] at h
        | some tail =>
            simp [hd] at h
            subst h
            have ht := ih tail hd
            simp [activeCount, hv, voiceActive, ht]
      · simp only [dropFirstRetained, hv, ite_false] at h
        simp only [Option.some.injEq] at h
        subst h
        simp [activeCount, voiceActive]

/-- 删除一条非活跃语音使非活跃计数恰好减一。 -/
theorem retainedCount_dropFirstRetained (vs rest : List Voice)
    (h : dropFirstRetained vs = some rest) : retainedCount rest + 1 = retainedCount vs := by
  induction vs generalizing rest with
  | nil => simp [dropFirstRetained] at h
  | cons v vs ih =>
      by_cases hv : v.state = .active
      · simp only [dropFirstRetained, hv, ite_true] at h
        cases hd : dropFirstRetained vs with
        | none => simp [hd] at h
        | some tail =>
            simp [hd] at h
            subst h
            have ht := ih tail hd
            simp only [retainedCount, hv]
            omega
      · simp only [dropFirstRetained, hv, ite_false] at h
        simp only [Option.some.injEq] at h
        subst h
        simp only [retainedCount]
        omega

/-- 存在保留语音时，`dropFirstRetained` 必定返回某个更短的列表。 -/
theorem dropFirstRetained_exists (vs : List Voice) (h : 0 < retainedCount vs) :
    ∃ rest, dropFirstRetained vs = some rest := by
  induction vs with
  | nil => simp [retainedCount] at h
  | cons v vs ih =>
      by_cases hv : v.state = .active
      · simp only [retainedCount, hv, ite_true, Nat.zero_add] at h
        obtain ⟨rest, hr⟩ := ih h
        simp only [dropFirstRetained, hv, ite_true, hr]
        exact ⟨v :: rest, rfl⟩
      · simp only [dropFirstRetained, hv, ite_false]
        exact ⟨vs, rfl⟩

/-- 从 `candidate` 起在 `fuel` 个候选内扫描未被占用的 id。 -/
def scanUnused (candidate : Nat) (used : List Nat) : Nat → Option Nat
  | 0 => none
  | fuel + 1 =>
      if candidate ∈ used then scanUnused (candidate + 1) used fuel
      else some candidate

/-- 扫描返回的 id 一定不在已用列表中。 -/
theorem scanUnused_some_not_mem (candidate fuel id : Nat) (used : List Nat)
    (h : scanUnused candidate used fuel = some id) : id ∉ used := by
  induction fuel generalizing candidate with
  | zero => simp [scanUnused] at h
  | succ fuel ih =>
      simp only [scanUnused] at h
      split at h
      · rename_i hmem
        exact ih (candidate + 1) h
      · rename_i hnot
        simp at h
        subst h
        exact hnot

/-- 候选空闲时一次扫描直接返回该候选（对应 id 跳过已用后的命中）。 -/
theorem scanUnused_some_head (candidate fuel : Nat) (used : List Nat)
    (h : candidate ∉ used) :
    scanUnused candidate used (fuel + 1) = some candidate := by
  simp [scanUnused, h]

/-- 候选被占用时扫描前进到下一个候选。 -/
theorem scanUnused_step (candidate fuel : Nat) (used : List Nat)
    (h : candidate ∈ used) :
    scanUnused candidate used (fuel + 1) = scanUnused (candidate + 1) used fuel := by
  simp [scanUnused, h]

/-! ## 保留上限淘汰顺序：先 `Stopped` 后 `Virtual`（对齐 `evict_oldest_retained`） -/

/-- 删除列表中第一条状态为 `target` 的语音。 -/
def dropFirstState (target : PoolState) : List Voice → Option (List Voice)
  | [] => none
  | v :: vs =>
      if v.state = target then some vs
      else
        match dropFirstState target vs with
        | none => none
        | some rest => some (v :: rest)

/-- Rust `evict_oldest_retained` 的模型：先找最旧的 `stopped`，没有才找最旧的 `virtual`。 -/
def dropOldestRetained (vs : List Voice) : Option (List Voice) :=
  match dropFirstState .stopped vs with
  | some rest => some rest
  | none => dropFirstState .virtual vs

/-- 状态为 `stopped`/`virtual` 的语音贡献 1 条保留记录。 -/
theorem retainedCount_cons_nonactive (v : Voice) (vs : List Voice)
    (h : v.state ≠ .active) : retainedCount (v :: vs) = retainedCount vs + 1 := by
  simp only [retainedCount]
  omega

theorem retainedCount_cons_active (v : Voice) (vs : List Voice)
    (h : v.state = .active) : retainedCount (v :: vs) = retainedCount vs := by
  simp [retainedCount, h]

/-- 删除任一非活跃状态不改变活跃计数。 -/
theorem activeCount_dropFirstState (target : PoolState) (ht : target ≠ .active)
    (vs rest : List Voice) (h : dropFirstState target vs = some rest) :
    activeCount rest = activeCount vs := by
  induction vs generalizing rest with
  | nil => simp [dropFirstState] at h
  | cons v vs ih =>
      by_cases hv : v.state = target
      · simp only [dropFirstState, hv, ite_true] at h
        simp only [Option.some.injEq] at h
        subst h
        have hnot : v.state ≠ .active := by rw [hv]; exact ht
        simp [activeCount, voiceActive]
      · simp only [dropFirstState, hv, ite_false] at h
        cases hd : dropFirstState target vs with
        | none => simp [hd] at h
        | some tail =>
            simp [hd] at h
            subst h
            have ht' := ih tail hd
            by_cases ha : v.state = .active
            · simp [activeCount, voiceActive, ha, ht']
            · simp [activeCount, voiceActive, ht']

/-- 删除任一非活跃状态使保留计数恰好减一。 -/
theorem retainedCount_dropFirstState (target : PoolState) (ht : target ≠ .active)
    (vs rest : List Voice) (h : dropFirstState target vs = some rest) :
    retainedCount rest + 1 = retainedCount vs := by
  induction vs generalizing rest with
  | nil => simp [dropFirstState] at h
  | cons v vs ih =>
      by_cases hv : v.state = target
      · simp only [dropFirstState, hv, ite_true] at h
        simp only [Option.some.injEq] at h
        subst h
        have hnot : v.state ≠ .active := by rw [hv]; exact ht
        rw [retainedCount_cons_nonactive v vs hnot]
      · simp only [dropFirstState, hv, ite_false] at h
        cases hd : dropFirstState target vs with
        | none => simp [hd] at h
        | some tail =>
            simp [hd] at h
            subst h
            have ht' := ih tail hd
            by_cases ha : v.state = .active
            · rw [retainedCount_cons_active v tail ha, retainedCount_cons_active v vs ha]
              exact ht'
            · rw [retainedCount_cons_nonactive v tail ha, retainedCount_cons_nonactive v vs ha]
              omega

/-- 只要列表中存在目标状态，删除模型必定返回某个更短列表。 -/
theorem dropFirstState_exists (target : PoolState) (vs : List Voice)
    (h : ∃ v ∈ vs, v.state = target) : ∃ rest, dropFirstState target vs = some rest := by
  induction vs with
  | nil => rcases h with ⟨_, hmem, _⟩; simp at hmem
  | cons v vs ih =>
      by_cases hv : v.state = target
      · simp only [dropFirstState, hv, ite_true]
        exact ⟨vs, rfl⟩
      · rcases h with ⟨w, hw, hwt⟩
        simp only [List.mem_cons] at hw
        rcases hw with rfl | htail
        · exact absurd hwt hv
        · obtain ⟨rest, hr⟩ := ih ⟨w, htail, hwt⟩
          simp only [dropFirstState, hv, ite_false, hr]
          exact ⟨v :: rest, rfl⟩

/-- 列表中不存在目标状态时删除模型返回 `none`（不会误删其它状态）。 -/
theorem dropFirstState_none_of_forall (target : PoolState) (vs : List Voice)
    (h : ∀ v ∈ vs, v.state ≠ target) : dropFirstState target vs = none := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
      have hv : v.state ≠ target := h v (by simp)
      have htail : ∀ w ∈ vs, w.state ≠ target := fun w hw => h w (by simp [hw])
      simp only [dropFirstState, hv, ite_false, ih htail]

/-- 保留计数为正时必存在至少一条非活跃语音。 -/
theorem retained_exists_nonactive (vs : List Voice) (h : 0 < retainedCount vs) :
    ∃ v ∈ vs, v.state ≠ .active := by
  induction vs with
  | nil => simp [retainedCount] at h
  | cons v vs ih =>
      by_cases ha : v.state = .active
      · rw [retainedCount_cons_active v vs ha] at h
        obtain ⟨w, hw, hwt⟩ := ih h
        exact ⟨w, by simp [hw], hwt⟩
      · exact ⟨v, by simp, ha⟩

/-- 有保留语音时，按“先 Stopped 后 Virtual”总能淘汰一条。 -/
theorem dropOldestRetained_exists (vs : List Voice) (h : 0 < retainedCount vs) :
    ∃ rest, dropOldestRetained vs = some rest := by
  by_cases hs : ∃ v ∈ vs, v.state = .stopped
  · obtain ⟨rest, hr⟩ := dropFirstState_exists .stopped vs hs
    exact ⟨rest, by simp [dropOldestRetained, hr]⟩
  · have hno : ∀ v ∈ vs, v.state ≠ .stopped := fun v hv hst => hs ⟨v, hv, hst⟩
    obtain ⟨w, hw, hwn⟩ := retained_exists_nonactive vs h
    have hwv : w.state = .virtual := by
      cases hst : w.state <;> simp_all
    have hex : ∃ v ∈ vs, v.state = .virtual := ⟨w, hw, hwv⟩
    obtain ⟨rest, hr⟩ := dropFirstState_exists .virtual vs hex
    have hnone := dropFirstState_none_of_forall .stopped vs hno
    exact ⟨rest, by simp [dropOldestRetained, hnone, hr]⟩

/-- 淘汰一条保留语音不改变活跃计数（无论命中 Stopped 还是 Virtual）。 -/
theorem activeCount_dropOldestRetained (vs rest : List Voice)
    (h : dropOldestRetained vs = some rest) : activeCount rest = activeCount vs := by
  unfold dropOldestRetained at h
  cases hs : dropFirstState .stopped vs with
  | some r =>
      simp only [hs, Option.some.injEq] at h
      subst h
      exact activeCount_dropFirstState .stopped (by decide) vs r hs
  | none =>
      simp only [hs] at h
      exact activeCount_dropFirstState .virtual (by decide) vs rest h

/-- 淘汰一条保留语音使保留计数恰好减一。 -/
theorem retainedCount_dropOldestRetained (vs rest : List Voice)
    (h : dropOldestRetained vs = some rest) : retainedCount rest + 1 = retainedCount vs := by
  unfold dropOldestRetained at h
  cases hs : dropFirstState .stopped vs with
  | some r =>
      simp only [hs, Option.some.injEq] at h
      subst h
      exact retainedCount_dropFirstState .stopped (by decide) vs r hs
  | none =>
      simp only [hs] at h
      exact retainedCount_dropFirstState .virtual (by decide) vs rest h

end Yue
