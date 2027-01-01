module

public import Fir.RatioCovers

set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

@[expose] public section

noncomputable section

namespace Fir

/-- Model of the `for half_len in 1..=MAX_HALF_LEN` loop in
    `DesignSpec::min_verified_half_len`: at each candidate `K`, first run the
    exact pruning predicate `prune K`; only when it returns `true` run the full
    verification predicate `accept K`; return the first accepted `K`. -/
def halfSearchModel (prune accept : Nat → Bool) : Nat → Nat → Option Nat
  | 0, _ => none
  | fuel + 1, start =>
      if prune start then
        if accept start then some start
        else halfSearchModel prune accept fuel (start + 1)
      else halfSearchModel prune accept fuel (start + 1)

/-- Concrete `min_verified_half_len` scan over `1..=128`. -/
def minVerifiedHalfModel (prune accept : Nat → Bool) : Option Nat :=
  halfSearchModel prune accept 128 1

/-- Exact characterization of the candidate returned by the half-length scan:
    it is the first index in the search window for which both pruning and
    verification pass. -/
theorem halfSearchModel_some_iff
    (prune accept : Nat → Bool) (fuel start K : Nat) :
    halfSearchModel prune accept fuel start = some K ↔
      start ≤ K ∧ K < start + fuel ∧
      prune K = true ∧ accept K = true ∧
      ∀ j, start ≤ j → j < K →
        ¬ (prune j = true ∧ accept j = true) := by
  induction fuel generalizing start with
  | zero =>
      simp [halfSearchModel]
      omega
  | succ fuel ih =>
      unfold halfSearchModel
      by_cases hp : prune start = true
      · by_cases ha : accept start = true
        · simp only [hp, ha, ↓reduceIte, Option.some.injEq]
          constructor
          · intro hK
            subst hK
            refine ⟨le_rfl, by omega, hp, ha, ?_⟩
            intro j hj1 hj2
            omega
          · rintro ⟨h1, h2, _hp, _ha, hfirst⟩
            have hle : start ≤ K := h1
            have hlt : K < start + (fuel + 1) := h2
            have hK : K = start := by
              by_contra hne
              have hltK : start < K := by omega
              exact hfirst start le_rfl hltK ⟨hp, ha⟩
            omega
        · have ha' : accept start = false := by
            cases h : accept start <;> simp_all
          simp only [hp, ha', Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1)]
          constructor
          · rintro ⟨h1, h2, hpK, haK, hfirst⟩
            refine ⟨Nat.le_trans (Nat.le_succ start) h1, ?_, hpK, haK, ?_⟩
            · rw [show start + (fuel + 1) = start + 1 + fuel by ac_rfl]
              exact h2
            intro j hj1 hj2
            by_cases hjstart : j = start
            · subst j; simp [hp, ha']
            · exact hfirst j (by omega) hj2
          · rintro ⟨h1, h2, hpK, haK, hfirst⟩
            have hne : K ≠ start := by
              intro hK; subst K; simp [ha'] at haK
            refine ⟨by omega, ?_, hpK, haK, ?_⟩
            · rw [show start + 1 + fuel = start + (fuel + 1) by ac_rfl]
              exact h2
            intro j hj1 hj2
            exact hfirst j (by omega) hj2
      · have hp' : prune start = false := by
          cases h : prune start <;> simp_all
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        rw [ih (start + 1)]
        constructor
        · rintro ⟨h1, h2, hpK, haK, hfirst⟩
          refine ⟨Nat.le_trans (Nat.le_succ start) h1, ?_, hpK, haK, ?_⟩
          · rw [show start + (fuel + 1) = start + 1 + fuel by ac_rfl]
            exact h2
          intro j hj1 hj2
          by_cases hjstart : j = start
          · subst j; simp [hp']
          · exact hfirst j (by omega) hj2
        · rintro ⟨h1, h2, hpK, haK, hfirst⟩
          have hne : K ≠ start := by
            intro hK; subst K; simp [hp'] at hpK
          refine ⟨by omega, ?_, hpK, haK, ?_⟩
          · rw [show start + 1 + fuel = start + (fuel + 1) by ac_rfl]
            exact h2
          intro j hj1 hj2
          exact hfirst j (by omega) hj2

/-- Exact failure characterization of the half-length scan: it returns `none`
    iff no index in the search window passes both pruning and verification. -/
theorem halfSearchModel_none_iff
    (prune accept : Nat → Bool) (fuel start : Nat) :
    halfSearchModel prune accept fuel start = none ↔
      ∀ K, start ≤ K → K < start + fuel →
        ¬ (prune K = true ∧ accept K = true) := by
  induction fuel generalizing start with
  | zero =>
      simp [halfSearchModel]
      intro K h1 h2
      omega
  | succ fuel ih =>
      unfold halfSearchModel
      by_cases hp : prune start = true
      · by_cases ha : accept start = true
        · simp only [hp, ha, ↓reduceIte]
          constructor
          · intro h; simp at h
          · intro h
            exact False.elim (h start le_rfl (by omega) ⟨hp, ha⟩)
        · have ha' : accept start = false := by
            cases h : accept start <;> simp_all
          simp only [hp, ha', Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1)]
          constructor
          · intro h K h1 h2
            by_cases hK : K = start
            · subst K; simp [ha']
            · exact h K (by omega) (by omega)
          · intro h K h1 h2
            by_cases hK : K = start
            · subst K; simp [ha']
            · exact h K (by omega) (by omega)
      · have hp' : prune start = false := by
          cases h : prune start <;> simp_all
        simp only [hp', Bool.false_eq_true, ↓reduceIte]
        rw [ih (start + 1)]
        constructor
        · intro h K h1 h2
          by_cases hK : K = start
          · subst K; simp [hp']
          · exact h K (by omega) (by omega)
        · intro h K h1 h2
          by_cases hK : K = start
          · subst K; simp [hp']
          · exact h K (by omega) (by omega)

/-- Characterization of `min_verified_half_len`: if it returns `K`, then
    `1 ≤ K ≤ 128`, pruning and verification pass at `K`, and no smaller
    `half_len` in `1..=128` passes both. -/
theorem minVerifiedHalfModel_some_spec
    (prune accept : Nat → Bool) {K : Nat}
    (h : minVerifiedHalfModel prune accept = some K) :
    1 ≤ K ∧ K ≤ 128 ∧ prune K = true ∧ accept K = true ∧
      ∀ j, 1 ≤ j → j < K → ¬ (prune j = true ∧ accept j = true) := by
  have h' := (halfSearchModel_some_iff prune accept 128 1 K).mp h
  obtain ⟨h1, h2, hp, ha, hfirst⟩ := h'
  exact ⟨h1, by omega, hp, ha, hfirst⟩

/-- If the pruning predicate is sound on the whole search window (every
    accepted candidate passes pruning), then running the Rust-style pruned scan
    returns exactly the same first candidate as an unpruned scan. -/
theorem halfSearchModel_eq_unpruned_of_sound
    (prune accept : Nat → Bool) (fuel start : Nat)
    (hsound : ∀ K, start ≤ K → K < start + fuel →
      accept K = true → prune K = true) :
    halfSearchModel prune accept fuel start =
      halfSearchModel (fun _ => true) accept fuel start := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
      unfold halfSearchModel
      by_cases ha : accept start = true
      · have hp : prune start = true := hsound start le_rfl (by omega) ha
        simp [hp, ha]
      · have ha' : accept start = false := by
          cases h : accept start <;> simp_all
        by_cases hp : prune start = true
        · simp only [hp, ha', Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1)]
          intro K h1 h2
          exact hsound K (by omega) (by omega)
        · have hp' : prune start = false := by
            cases h : prune start <;> simp_all
          simp only [hp', ha', Bool.false_eq_true, ↓reduceIte]
          rw [ih (start + 1)]
          intro K h1 h2
          exact hsound K (by omega) (by omega)

/-- Concrete `min_verified_half_len` corollary: if every accepted candidate in
    `1..=128` passes `phases_can_meet_spec` pruning, then pruning never changes
    the chosen minimum verified `half_len`. -/
theorem minVerifiedHalfModel_eq_unpruned_of_sound
    (prune accept : Nat → Bool)
    (hsound : ∀ K, 1 ≤ K → K ≤ 128 →
      accept K = true → prune K = true) :
    minVerifiedHalfModel prune accept =
      minVerifiedHalfModel (fun _ => true) accept := by
  unfold minVerifiedHalfModel
  apply halfSearchModel_eq_unpruned_of_sound
  intro K h1 h2
  exact hsound K h1 (by omega)

/-- Concrete instantiation for `phases_can_meet_spec`: if every verified
    candidate in `1..=128` passes the pruning model, the pruned
    `min_verified_half_len` scan returns the same minimum as an unpruned scan. -/
theorem minVerifiedHalfModel_phasesCanMeetSpecModel_eq_unpruned
    (up : Nat) (rowsOf : Nat → List (List ℤ)) (spec : PruneSpec)
    (accept : Nat → Bool)
    (hsound : ∀ K, 1 ≤ K → K ≤ 128 →
      accept K = true →
      phasesCanMeetSpecModel up K (rowsOf K) spec = true) :
    minVerifiedHalfModel
        (fun K => phasesCanMeetSpecModel up K (rowsOf K) spec) accept =
      minVerifiedHalfModel (fun _ => true) accept := by
  apply minVerifiedHalfModel_eq_unpruned_of_sound
  intro K h1 h2
  exact hsound K h1 h2

end Fir
