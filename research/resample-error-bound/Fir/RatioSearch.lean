module

public import Fir.RatioSlope

@[expose] public section

noncomputable section

namespace Fir

/-- Rational comparison `a/b ≤ c/d` by cross multiplication. -/
def ratioLe (a b c d : ℕ) : Prop := a * d ≤ c * b

/-- `n` is the least natural number satisfying `P`: it satisfies `P` and every
    smaller number fails. -/
def leastOK (P : ℕ → Prop) (n : ℕ) : Prop := P n ∧ ∀ y : ℕ, P y → n ≤ y

/-- Rust `MAX_GAIN_DEN`. -/
def maxGainDenNat : ℕ := 1_000_000_000

/-- Fueled binary search for the least feasible parameter. -/
def searchMinAux (ok : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ
  | 0, lo, _hi => lo
  | fuel + 1, lo, hi =>
      if lo < hi then
        let mid := lo + (hi - lo) / 2
        if ok mid then searchMinAux ok fuel lo mid
        else searchMinAux ok fuel (mid + 1) hi
      else lo

/-- Binary search on `[lo, hi]` with fuel `hi - lo`. -/
def searchMin (ok : ℕ → Bool) (lo hi : ℕ) : ℕ :=
  searchMinAux ok (hi - lo) lo hi

/-- Correctness of the fueled binary search: if `ok` is upward closed,
    nothing below `lo` passes, and `hi` passes, the result is the least
    passing natural number. -/
theorem searchMinAux_spec (ok : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → ok a = true → ok b = true) :
    ∀ (fuel lo hi : ℕ), lo ≤ hi → hi - lo ≤ fuel → ok hi = true →
      (∀ y < lo, ok y = false) →
      ok (searchMinAux ok fuel lo hi) = true ∧
        ∀ y < searchMinAux ok fuel lo hi, ok y = false := by
  intro fuel
  induction fuel with
  | zero =>
      intro lo hi hle hdiff hhi hbelow
      have hlohi : lo = hi := by omega
      subst hlohi
      simp only [searchMinAux]
      exact ⟨hhi, hbelow⟩
  | succ fuel ih =>
      intro lo hi hle hdiff hhi hbelow
      by_cases hlt : lo < hi
      · have hstep : searchMinAux ok (fuel + 1) lo hi =
            (if ok (lo + (hi - lo) / 2) = true then
              searchMinAux ok fuel lo (lo + (hi - lo) / 2)
            else
              searchMinAux ok fuel (lo + (hi - lo) / 2 + 1) hi) := by
          simp only [searchMinAux, ite_eq_left hlt]
        rw [hstep]
        let mid := lo + (hi - lo) / 2
        have hmiddef : lo + (hi - lo) / 2 = mid := rfl
        have hmid_eq : mid = lo + (hi - lo) / 2 := rfl
        rw [hmiddef]
        have hdpos : 0 < hi - lo := by omega
        have hmid_ge : lo ≤ mid := by omega
        have hdiv_lt : (hi - lo) / 2 < hi - lo :=
          Nat.div_lt_self hdpos (by decide : 1 < 2)
        have hmid_lt : mid < hi := by omega
        cases hm : ok mid with
        | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            have hbelow' : ∀ y < mid + 1, ok y = false := by
              intro y hy
              have hyLe : y ≤ mid := by omega
              cases hyok : ok y with
              | false => rfl
              | true =>
                  have := hmono y mid hyLe hyok
                  rw [hm] at this
                  contradiction
            have hdiffsub : hi - (mid + 1) ≤ fuel := by omega
            exact ih (mid + 1) hi (by omega) hdiffsub hhi hbelow'
        | true =>
            simp only [↓reduceIte]
            have hdiffsub : mid - lo ≤ fuel := by omega
            exact ih lo mid hmid_ge hdiffsub hm hbelow
      · have hlohi : lo = hi := by omega
        subst hlohi
        simp only [searchMinAux, ite_eq_right hlt]
        exact ⟨hhi, hbelow⟩

/-- Fuel-free binary search returns the least satisfying input. -/
theorem searchMin_leastOK (ok : ℕ → Bool)
    (hmono : ∀ a b, a ≤ b → ok a = true → ok b = true)
    {lo hi : ℕ} (hle : lo ≤ hi) (hhi : ok hi = true)
    (hbelow : ∀ y < lo, ok y = false) :
    leastOK (fun n => ok n = true) (searchMin ok lo hi) := by
  have h := searchMinAux_spec ok hmono (hi - lo) lo hi hle (Nat.le_refl _) hhi hbelow
  refine ⟨h.1, ?_⟩
  intro y hy
  by_cases hle' : searchMin ok lo hi ≤ y
  · exact hle'
  · exfalso
    have hyfalse := h.2 y (Nat.lt_of_not_le hle')
    rw [hyfalse] at hy
    contradiction

/-- Integer predicate for `required_slope`: some error numerator satisfies the
    requested rational error limit. -/
def SlopeOK (passN Ln Ld slope : ℕ) : Prop :=
  ∃ e, errorBoundNum passN slope = some e ∧ ratioLe e errorScaleNat Ln Ld

/-- Boolean `ok(slope)` model used by `required_slope`. -/
def slopeOKB (passN Ln Ld slope : ℕ) : Bool :=
  match errorBoundNum passN slope with
  | none => false
  | some e => decide (e * Ld ≤ Ln * errorScaleNat)

theorem slopeOKB_eq_true {passN Ln Ld slope : ℕ} :
    slopeOKB passN Ln Ld slope = true ↔ SlopeOK passN Ln Ld slope := by
  unfold slopeOKB SlopeOK
  cases h : errorBoundNum passN slope with
  | none =>
      simp
  | some e =>
      simp only [decide_eq_true_eq, ratioLe]
      constructor
      · intro he
        exact ⟨e, rfl, he⟩
      · intro hle
        obtain ⟨e', he', hratio⟩ := hle
        injection he' with heq
        subst heq
        exact hratio

private theorem ceilDiv_mono_den {a b1 b2 : ℕ} (hb1 : 0 < b1) (hb2 : 0 < b2)
    (h : b1 ≤ b2) : ceilDiv a b2 ≤ ceilDiv a b1 := by
  have h1 : a ≤ ceilDiv a b1 * b1 := (ceilDiv_le_iff hb1).mp (Nat.le_refl _)
  have h2 : ceilDiv a b1 * b1 ≤ ceilDiv a b1 * b2 :=
    Nat.mul_le_mul_left (ceilDiv a b1) h
  exact (ceilDiv_le_iff hb2).mpr (Nat.le_trans h1 h2)

/-- The exact error numerator is antitone in `slope`. -/
theorem errorBoundNum_antitone {passN s1 s2 e1 e2 : ℕ} (hs : s1 ≤ s2)
    (h1 : errorBoundNum passN s1 = some e1)
    (h2 : errorBoundNum passN s2 = some e2) : e2 ≤ e1 := by
  have hs1 : 0 < s1 := by
    by_cases hzero : s1 = 0
    · subst hzero
      simp [errorBoundNum] at h1
    · omega
  have hs2 : 0 < s2 := by omega
  have he1 := (errorBoundNum_eq_some_iff hs1).mp h1
  have he2 := (errorBoundNum_eq_some_iff hs2).mp h2
  rw [he1.1, he2.1]
  apply ceilDiv_mono_den
  · unfold twoPiDenNat bandScaleNat
    omega
  · unfold twoPiDenNat bandScaleNat
    omega
  · unfold twoPiDenNat bandScaleNat
    omega

/-- Slopes below `minimum_slope` cannot make `errorBoundNum` succeed. -/
theorem errorBoundNum_none_of_lt_minimumSlope {passN slope : ℕ} (hn : 0 < passN)
    (hlt : slope < minimumSlope passN) :
    errorBoundNum passN slope = none := by
  cases h : errorBoundNum passN slope with
  | none => rfl
  | some e =>
      exfalso
      have hle : minimumSlope passN ≤ slope :=
        (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e, h⟩
      omega

/-- Below `minimum_slope`, the binary-search predicate is false. -/
theorem slopeOKB_below_minimumSlope_false {passN Ln Ld slope : ℕ} (hn : 0 < passN)
    (hlt : slope < minimumSlope passN) :
    slopeOKB passN Ln Ld slope = false := by
  unfold slopeOKB
  rw [errorBoundNum_none_of_lt_minimumSlope hn hlt]

/-- `slopeOKB` is upward closed for positive `pass_n`. -/
theorem slopeOKB_mono {passN Ln Ld : ℕ} (hn : 0 < passN) :
    ∀ a b, a ≤ b → slopeOKB passN Ln Ld a = true →
      slopeOKB passN Ln Ld b = true := by
  intro a b hab ha
  rw [slopeOKB_eq_true] at ha ⊢
  obtain ⟨e1, he1, hratio⟩ := ha
  have haMin : minimumSlope passN ≤ a :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e1, he1⟩
  have hbMin : minimumSlope passN ≤ b := by omega
  have hbsome : ∃ e2, errorBoundNum passN b = some e2 :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mpr hbMin
  obtain ⟨e2, he2⟩ := hbsome
  have hle : e2 ≤ e1 := errorBoundNum_antitone hab he1 he2
  refine ⟨e2, he2, ?_⟩
  unfold ratioLe at hratio ⊢
  exact Nat.le_trans (Nat.mul_le_mul_right Ld hle) hratio

/-- Model of `required_slope` with explicit upper bound `hi`. -/
def requiredSlopeModel (passN Ln Ld hi : ℕ) : Option ℕ :=
  if slopeOKB passN Ln Ld hi then
    some (searchMin (fun s => slopeOKB passN Ln Ld s) (minimumSlope passN) hi)
  else none

/-- Correctness of `requiredSlopeModel`: the returned slope satisfies
    `SlopeOK` and is least among all satisfying slopes. -/
theorem requiredSlopeModel_leastOK {passN Ln Ld hi : ℕ} (hn : 0 < passN)
    (hhi : slopeOKB passN Ln Ld hi = true) :
    ∃ s, requiredSlopeModel passN Ln Ld hi = some s ∧
      leastOK (SlopeOK passN Ln Ld) s := by
  have hsome := (slopeOKB_eq_true).mp hhi
  obtain ⟨e, he, _⟩ := hsome
  have hminhi : minimumSlope passN ≤ hi :=
    (errorBoundNum_some_iff_minimumSlope_le hn).mp ⟨e, he⟩
  have hleastB := searchMin_leastOK (fun s => slopeOKB passN Ln Ld s)
    (slopeOKB_mono (passN := passN) (Ln := Ln) (Ld := Ld) hn) hminhi hhi
    (by
      intro y hy
      exact slopeOKB_below_minimumSlope_false hn hy)
  refine ⟨searchMin (fun s => slopeOKB passN Ln Ld s) (minimumSlope passN) hi, ?_, ?_⟩
  · unfold requiredSlopeModel
    rw [ite_eq_left hhi]
  · refine ⟨(slopeOKB_eq_true).mp hleastB.1, ?_⟩
    intro y hy
    exact hleastB.2 y ((slopeOKB_eq_true).mpr hy)

/-- Rust concrete model with `hi = MAX_GAIN_DEN`. -/
def requiredSlopeRustModel (passN Ln Ld : ℕ) : Option ℕ :=
  requiredSlopeModel passN Ln Ld maxGainDenNat

theorem requiredSlopeRustModel_leastOK {passN Ln Ld : ℕ} (hn : 0 < passN)
    (hhi : slopeOKB passN Ln Ld maxGainDenNat = true) :
    ∃ s, requiredSlopeRustModel passN Ln Ld = some s ∧
      leastOK (SlopeOK passN Ln Ld) s :=
  requiredSlopeModel_leastOK hn hhi

/-- End-to-end passband certificate with the slope obtained from the
    `required_slope` binary search: given its model output `slope` and the
    integer `passOKG` checks at that slope, the result supplies the error
    numerator and the whole-bank `WithinPass` certificate. -/
theorem certificate_pass_rows_at_rated_band_required_slope
    {u K num den n r d ripple slope Ln Ld : ℕ}
    {rows : List (List ℤ)} {δ : ℝ}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hr : 0 < (ripple : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) ripple slope p
        (rowAt rows p) = true)
    (hhi : slopeOKB n Ln Ld maxGainDenNat = true)
    (hmodel : requiredSlopeRustModel n Ln Ld = some slope) :
    ∃ e, errorBoundNum n slope = some e ∧
      leastOK (SlopeOK n Ln Ld) slope ∧
      ∀ p < u, ∀ ω : ℝ,
        |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
        WithinPass K (frac u p) (rowAt rows p) ω δ slope
          ((e : ℝ) / (errorScaleNat : ℝ)) := by
  have hn0 : 0 < n := ((quantizePassCeil_eq_some_iff hv).mp hq).2.1
  obtain ⟨s, hmodelS, hleastS⟩ := requiredSlopeRustModel_leastOK hn0 hhi
  have hseq : s = slope := by
    rw [hmodelS] at hmodel
    injection hmodel
  rw [hseq] at hleastS
  obtain ⟨e, he, _⟩ := hleastS.1
  refine ⟨e, he, hleastS, ?_⟩
  exact certificate_pass_rows_at_rated_band_error_bound (u := u) (K := K)
    (num := num) (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (e := e) (rows := rows) (δ := δ)
    hu hv hq hpick hr hδ ht _hrows hok he

end Fir
