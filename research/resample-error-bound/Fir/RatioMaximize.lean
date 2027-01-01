module

public import Fir.RatioThreshold

@[expose] public section

noncomputable section

namespace Fir

/-- Result of the upward probe loop in `maximize_feasible`: either the
    maximum domain value has been reached, or a feasible/failing bracket has
    been found. -/
inductive UpResult where
  | done (good : Nat)
  | bracket (good bad : Nat)

/-- Fueled model of the upward exponential probe loop.  `good` always equals
    `probe` on entry, so the loop state only needs `probe`. -/
def upLoopAux (ok : Nat → Bool) : Nat → Nat → UpResult
  | 0, probe => .done probe
  | fuel + 1, probe =>
      if probe = maxGainDenNat then .done probe
      else
        let next := min (probe * 2) maxGainDenNat
        if next = probe then .done probe
        else if ok next then upLoopAux ok fuel next
        else .bracket probe next

/-- Fueled model of the downward probe loop used when `initial` fails. -/
def downLoopAux (ok : Nat → Bool) : Nat → Nat → Nat → Nat → Option (Nat × Nat)
  | 0, _lo, _bad, _probe => none
  | fuel + 1, lo, bad, probe =>
      let next := max (probe / 2) lo
      if next = probe then none
      else if ok next then some (next, bad)
      else downLoopAux ok fuel lo next next

/-- Fueled binary search for the greatest feasible value inside a bracket. -/
def binLoopAux (ok : Nat → Bool) : Nat → Nat → Nat → Nat
  | 0, good, _bad => good
  | fuel + 1, good, bad =>
      if bad - good ≤ 1 then good
      else
        let mid := good + (bad - good) / 2
        if ok mid then binLoopAux ok fuel mid bad
        else binLoopAux ok fuel good mid

/-- Model of Rust `maximize_feasible`: clamp the starting interval, probe
    exponentially around `initial`, then binary-search the bracket. -/
def maximizeFeasible (ok : Nat → Bool) (lo initial : Nat) : Option Nat :=
  let lo' := max lo 1
  let init' := min (max initial lo') maxGainDenNat
  if ok lo' then
    if ok init' then
      match upLoopAux ok maxGainDenNat init' with
      | .done g => some g
      | .bracket g b => some (binLoopAux ok maxGainDenNat g b)
    else
      match downLoopAux ok maxGainDenNat lo' init' init' with
      | none => none
      | some (g, b) => some (binLoopAux ok maxGainDenNat g b)
  else none

private theorem upNext_gt {p : Nat} (hp1 : 1 ≤ p) (hpM : p < maxGainDenNat) :
    p < min (p * 2) maxGainDenNat := by
  by_cases h2 : p * 2 ≤ maxGainDenNat
  · simp [Nat.min_eq_left h2]; omega
  · have hM : maxGainDenNat ≤ p * 2 := by omega
    simp [Nat.min_eq_right hM]; omega

private theorem downNext_lt {lo p : Nat} (h : lo < p) :
    max (p / 2) lo < p := by
  have hp : 0 < p := by omega
  have hdiv : p / 2 < p := Nat.div_lt_self hp (by decide : 1 < 2)
  omega

/-- Upward probe correctness: with enough fuel and a feasible starting
    probe, the loop either reaches `maxGainDenNat` or returns a feasible
    parameter below a failing one. -/
theorem upLoopAux_spec (ok : Nat → Bool)
    (_hdown : ∀ a b, 0 < a → a ≤ b → ok b = true → ok a = true) :
    ∀ (fuel probe : Nat), maxGainDenNat - probe ≤ fuel →
      1 ≤ probe → probe ≤ maxGainDenNat → ok probe = true →
      match upLoopAux ok fuel probe with
      | .done g => g = maxGainDenNat ∧ ok g = true
      | .bracket g b => 1 ≤ g ∧ ok g = true ∧ ok b = false ∧ g < b ∧
          b ≤ maxGainDenNat := by
  intro fuel
  induction fuel with
  | zero =>
      intro probe hfuel hp1 hpM hok
      have hpeq : probe = maxGainDenNat := by omega
      simp only [upLoopAux, hpeq]
      exact ⟨trivial, by rwa [hpeq] at hok⟩
  | succ fuel ih =>
      intro probe hfuel hp1 hpM hok
      by_cases hpm : probe = maxGainDenNat
      · simp only [upLoopAux, hpm]
        rw [hpm] at hok
        exact ⟨rfl, hok⟩
      · have hpgt : probe < maxGainDenNat := by omega
        have hnextgt := upNext_gt hp1 hpgt
        have hnextne : min (probe * 2) maxGainDenNat ≠ probe :=
          Nat.ne_of_gt hnextgt
        have hnextle : min (probe * 2) maxGainDenNat ≤ maxGainDenNat :=
          Nat.min_le_right _ _
        have hnext1 : 1 ≤ min (probe * 2) maxGainDenNat := by omega
        by_cases hokn : ok (min (probe * 2) maxGainDenNat) = true
        · have hfuel' : maxGainDenNat - min (probe * 2) maxGainDenNat ≤ fuel := by
            omega
          have hrec := ih (min (probe * 2) maxGainDenNat) hfuel' hnext1 hnextle hokn
          simp only [upLoopAux, hpm]
          rw [ite_eq_right hnextne]
          simp only [hokn]
          exact hrec
        · have hoknfalse : ok (min (probe * 2) maxGainDenNat) = false := by
            cases h : ok (min (probe * 2) maxGainDenNat) <;> simp_all
          simp only [upLoopAux, hpm]
          rw [ite_eq_right hnextne]
          simp only [hoknfalse, Bool.false_eq_true]
          exact ⟨hp1, hok, hoknfalse, hnextgt, hnextle⟩

/-- Downward probe correctness: when `lo` is feasible and `probe` fails, the
    loop returns a feasible/failing bracket. -/
theorem downLoopAux_spec (ok : Nat → Bool)
    (_hdown : ∀ a b, 0 < a → a ≤ b → ok b = true → ok a = true) :
    ∀ (fuel lo bad probe B : Nat), probe - lo ≤ fuel → bad = probe →
      bad ≤ B → probe ≤ B → lo ≤ probe → ok lo = true → ok probe = false →
      ∃ g b, downLoopAux ok fuel lo bad probe = some (g, b) ∧
        ok g = true ∧ ok b = false ∧ lo ≤ g ∧ g < b ∧ b ≤ B := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo bad probe B hfuel hbad hB hprobeB hle hoklo hokprobe
      have hlt : lo < probe := by
        by_contra hnot
        have hple : probe ≤ lo := by omega
        have : lo = probe := by omega
        subst this
        rw [hoklo] at hokprobe
        contradiction
      omega
  | succ fuel ih =>
      intro lo bad probe B hfuel hbad hB hprobeB hle hoklo hokprobe
      have hlt : lo < probe := by
        by_contra hnot
        have hple : probe ≤ lo := by omega
        have heq : lo = probe := by omega
        subst heq
        rw [hoklo] at hokprobe
        contradiction
      have hnextlt := downNext_lt hlt
      have hnextne : max (probe / 2) lo ≠ probe :=
        Nat.ne_of_lt hnextlt
      have hnextle : max (probe / 2) lo ≤ probe := by
        have hdiv : probe / 2 ≤ probe := by omega
        omega
      have hnextge : lo ≤ max (probe / 2) lo := Nat.le_max_right _ _
      by_cases hokn : ok (max (probe / 2) lo) = true
      · refine ⟨max (probe / 2) lo, bad, ?_, hokn, ?_, hnextge, ?_, hB⟩
        · simp only [downLoopAux]
          rw [ite_eq_right hnextne]
          simp only [hokn, ↓reduceIte]
        · rw [hbad]; exact hokprobe
        · rw [hbad]; exact hnextlt
      · have hoknfalse : ok (max (probe / 2) lo) = false := by
          cases h : ok (max (probe / 2) lo) <;> simp_all
        have hfuel' : max (probe / 2) lo - lo ≤ fuel := by omega
        have hrec := ih lo (max (probe / 2) lo) (max (probe / 2) lo) B hfuel'
          rfl (by omega) (by omega) hnextge hoklo hoknfalse
        obtain ⟨g, b, hmodel, hg, hb, hlog, hgltb, hbB⟩ := hrec
        refine ⟨g, b, ?_, hg, hb, hlog, hgltb, hbB⟩
        simp only [downLoopAux]
        rw [ite_eq_right hnextne]
        simp only [hoknfalse, Bool.false_eq_true, ↓reduceIte]
        exact hmodel

/-- Binary bracket-search correctness: from a feasible `good` and a failing
    `bad`, the loop returns the greatest feasible value (and every feasible
    value is at most it). -/
theorem binLoopAux_spec (ok : Nat → Bool)
    (hdown : ∀ a b, 0 < a → a ≤ b → ok b = true → ok a = true) :
    ∀ (fuel good bad : Nat), bad - good ≤ fuel → good < bad →
      ok good = true → ok bad = false →
      let r := binLoopAux ok fuel good bad
      ok r = true ∧ good ≤ r ∧ r < bad ∧ ∀ y, ok y = true → y ≤ r := by
  intro fuel
  induction fuel with
  | zero =>
      intro good bad hfuel hlt hg hb
      omega
  | succ fuel ih =>
      intro good bad hfuel hlt hg hb
      by_cases hsmall : bad - good ≤ 1
      · simp only [binLoopAux, hsmall, ↓reduceIte]
        refine ⟨hg, Nat.le_refl _, hlt, ?_⟩
        intro y hy
        by_contra hygt
        have hge : bad ≤ y := by omega
        have hbadpos : 0 < bad := by omega
        have : ok bad = true := hdown bad y hbadpos hge hy
        rw [hb] at this
        contradiction
      · have hdiff : 2 ≤ bad - good := by omega
        let mid := good + (bad - good) / 2
        have hmidgt : good < mid := by omega
        have hmidlt : mid < bad := by omega
        by_cases hokmid : ok mid = true
        · have hfuel' : bad - mid ≤ fuel := by omega
          have hrec := ih mid bad hfuel' hmidlt hokmid hb
          have hcond : ok (good + (bad - good) / 2) = true := by
            simpa [mid] using hokmid
          have hstep : binLoopAux ok (fuel + 1) good bad =
              binLoopAux ok fuel mid bad := by
            simp only [binLoopAux, hsmall, ↓reduceIte, hcond]
            rfl
          rw [hstep]
          refine ⟨hrec.1, Nat.le_trans (Nat.le_of_lt hmidgt) hrec.2.1, hrec.2.2.1,
            hrec.2.2.2⟩
        · have hokmidfalse : ok mid = false := by
            cases h : ok mid <;> simp_all
          have hfuel' : mid - good ≤ fuel := by omega
          have hrec := ih good mid hfuel' hmidgt hg hokmidfalse
          have hcond : ok (good + (bad - good) / 2) = false := by
            simpa [mid] using hokmidfalse
          have hstep : binLoopAux ok (fuel + 1) good bad =
              binLoopAux ok fuel good mid := by
            simp only [binLoopAux, hsmall, ↓reduceIte, hcond,
              Bool.false_eq_true]
            rfl
          rw [hstep]
          refine ⟨hrec.1, hrec.2.1, Nat.lt_trans hrec.2.2.1 hmidlt, ?_⟩
          intro y hy
          have hyr := hrec.2.2.2 y hy
          omega

/-- When the clamped lower bound is feasible, `maximize_feasible` returns
    the greatest feasible parameter in `[1, MAX_GAIN_DEN]`. -/
theorem maximizeFeasible_some_spec (ok : Nat → Bool)
    (hdown : ∀ a b, 0 < a → a ≤ b → ok b = true → ok a = true)
    {lo initial g : Nat} (hloM : lo ≤ maxGainDenNat)
    (hres : maximizeFeasible ok lo initial = some g) :
    ok g = true ∧ 1 ≤ g ∧ g ≤ maxGainDenNat ∧
      ∀ y, y ≤ maxGainDenNat → ok y = true → y ≤ g := by
  unfold maximizeFeasible at hres
  set lo' := max lo 1 with hlo'
  set init' := min (max initial lo') maxGainDenNat with hinit'
  simp only [← hinit'] at hres
  have hloM' : lo' ≤ maxGainDenNat := by
    rw [hlo']; exact max_le (by omega) (by norm_num [maxGainDenNat])
  have hlo1 : 1 ≤ lo' := Nat.le_max_right _ _
  have hinitGeLo : lo' ≤ init' := by
    rw [hinit']; exact Nat.le_min.mpr ⟨Nat.le_max_right _ _, hloM'⟩
  have hinitM : init' ≤ maxGainDenNat := by
    rw [hinit']; exact Nat.min_le_right _ _
  by_cases hoklo : ok lo' = true
  · by_cases hokinit : ok init' = true
    · -- upward probe
      have hinit1 : 1 ≤ init' := Nat.le_trans hlo1 hinitGeLo
      have hupspec := upLoopAux_spec ok hdown maxGainDenNat init' (Nat.sub_le _ _)
        hinit1 hinitM hokinit
      simp only [hoklo, hokinit, ↓reduceIte] at hres
      cases hup : upLoopAux ok maxGainDenNat init' with
      | done u =>
          rw [hup] at hres hupspec
          simp at hres
          subst hres
          obtain ⟨huM, huok⟩ := hupspec
          refine ⟨huok, ?_, ?_, ?_⟩
          · omega
          · omega
          · intro y hyM _hok
            omega
      | bracket a b =>
          rw [hup] at hres hupspec
          simp at hres
          subst hres
          obtain ⟨ha1, haok, hbfalse, haltb, hbM⟩ := hupspec
          have hspec := binLoopAux_spec ok hdown maxGainDenNat a b
            (by omega) haltb haok hbfalse
          refine ⟨hspec.1, ?_, ?_, ?_⟩
          · exact Nat.le_trans ha1 hspec.2.1
          · exact Nat.le_trans (Nat.le_of_lt hspec.2.2.1) hbM
          · intro y _hyM hok
            exact hspec.2.2.2 y hok
    · -- downward probe
      have hinitfalse : ok init' = false := by
        cases h : ok init' <;> simp_all
      simp only [hoklo, hokinit, ↓reduceIte] at hres
      have hdspec := downLoopAux_spec ok hdown maxGainDenNat lo' init' init' init'
        (by omega) rfl (Nat.le_refl _) (Nat.le_refl _) hinitGeLo hoklo hinitfalse
      obtain ⟨a, b, hdownEq, haok, hbfalse, hla, haltb, hbB⟩ := hdspec
      rw [hdownEq] at hres
      simp at hres
      subst hres
      have hspec := binLoopAux_spec ok hdown maxGainDenNat a b
        (by omega) haltb haok hbfalse
      refine ⟨hspec.1, ?_, ?_, ?_⟩
      · exact Nat.le_trans hlo1 (Nat.le_trans hla hspec.2.1)
      · exact Nat.le_trans (Nat.le_of_lt hspec.2.2.1)
          (Nat.le_trans hbB hinitM)
      · intro y _hyM hok
        exact hspec.2.2.2 y hok
  · have hfalse : ok lo' = false := by
      cases h : ok lo' <;> simp_all
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte] at hres
    contradiction

/-- `maximize_feasible` returns `none` exactly when its clamped lower bound
    fails the predicate. -/
theorem maximizeFeasible_none_iff (ok : Nat → Bool)
    (hdown : ∀ a b, 0 < a → a ≤ b → ok b = true → ok a = true)
    {lo initial : Nat} (hloM : lo ≤ maxGainDenNat) :
    maximizeFeasible ok lo initial = none ↔ ok (max lo 1) = false := by
  constructor
  · intro hnone
    unfold maximizeFeasible at hnone
    set lo' := max lo 1 with hlo'
    set init' := min (max initial lo') maxGainDenNat with hinit'
    simp only [← hinit'] at hnone
    have hloM' : lo' ≤ maxGainDenNat := by
      rw [hlo']; exact max_le (by omega) (by norm_num [maxGainDenNat])
    have hlo1 : 1 ≤ lo' := Nat.le_max_right _ _
    have hinitGeLo : lo' ≤ init' := by
      rw [hinit']; exact Nat.le_min.mpr ⟨Nat.le_max_right _ _, hloM'⟩
    have hinitM : init' ≤ maxGainDenNat := by
      rw [hinit']; exact Nat.min_le_right _ _
    by_cases hoklo : ok lo' = true
    · by_cases hokinit : ok init' = true
      · have hinit1 : 1 ≤ init' := Nat.le_trans hlo1 hinitGeLo
        have hupspec := upLoopAux_spec ok hdown maxGainDenNat init' (Nat.sub_le _ _)
          hinit1 hinitM hokinit
        simp only [hoklo, hokinit, ↓reduceIte] at hnone
        cases hup : upLoopAux ok maxGainDenNat init' with
        | done u =>
            rw [hup] at hnone
            simp at hnone
        | bracket a b =>
            rw [hup] at hnone
            simp at hnone
      · have hinitfalse : ok init' = false := by
          cases h : ok init' <;> simp_all
        simp only [hoklo, hokinit, ↓reduceIte] at hnone
        have hdspec := downLoopAux_spec ok hdown maxGainDenNat lo' init' init' init'
          (by omega) rfl (Nat.le_refl _) (Nat.le_refl _) hinitGeLo hoklo hinitfalse
        obtain ⟨a, b, hdownEq, _⟩ := hdspec
        rw [hdownEq] at hnone
        simp at hnone
    · have hfalse : ok lo' = false := by
        cases h : ok lo' <;> simp_all
      simpa [hlo'] using hfalse
  · intro hfalse
    unfold maximizeFeasible
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]

end Fir
