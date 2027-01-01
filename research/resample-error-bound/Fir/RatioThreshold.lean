module

public import Fir.RatioSearch

@[expose] public section

noncomputable section

namespace Fir

/-- `RippleOK r Ln Ld`: the passband ripple bound `1/(2r-1)` is at most
    `Ln/Ld`. -/
def RippleOK (r Ln Ld : ℕ) : Prop :=
  ratioLe 1 (2 * r - 1) Ln Ld

/-- `StopOK q Ln Ld`: the stopband amplitude bound `1/q` is at most
    `Ln/Ld`. -/
def StopOK (q Ln Ld : ℕ) : Prop :=
  ratioLe 1 q Ln Ld

/-- Boolean model of the ripple threshold predicate used by
    `required_ripple_den`. -/
def rippleOKB (r Ln Ld : ℕ) : Bool :=
  decide (1 * Ld ≤ Ln * (2 * r - 1))

/-- Boolean model of the stopband threshold predicate used by
    `required_stop_den`. -/
def stopOKB (q Ln Ld : ℕ) : Bool :=
  decide (1 * Ld ≤ Ln * q)

theorem rippleOKB_eq_true {r Ln Ld : ℕ} :
    rippleOKB r Ln Ld = true ↔ RippleOK r Ln Ld := by
  simp only [rippleOKB, RippleOK, ratioLe]
  exact decide_eq_true_iff

theorem stopOKB_eq_true {q Ln Ld : ℕ} :
    stopOKB q Ln Ld = true ↔ StopOK q Ln Ld := by
  simp only [stopOKB, StopOK, ratioLe]
  exact decide_eq_true_iff

/-- With a positive denominator, `r = 0` fails the ripple threshold. -/
theorem rippleOKB_zero_false {Ln Ld : ℕ} (hLd : 0 < Ld) :
    rippleOKB 0 Ln Ld = false := by
  apply decide_eq_false
  simp only [Nat.one_mul, Nat.mul_zero]
  omega

/-- With a positive denominator, `q = 0` fails the stop threshold. -/
theorem stopOKB_zero_false {Ln Ld : ℕ} (hLd : 0 < Ld) :
    stopOKB 0 Ln Ld = false := by
  apply decide_eq_false
  simp only [Nat.one_mul, Nat.mul_zero]
  omega

/-- `RippleOK` is upward closed in its denominator parameter. -/
theorem RippleOK_mono_up {r R Ln Ld : ℕ} (hr : 1 ≤ r) (hle : r ≤ R)
    (h : RippleOK r Ln Ld) : RippleOK R Ln Ld := by
  unfold RippleOK ratioLe at h ⊢
  have hden : 2 * r - 1 ≤ 2 * R - 1 := by omega
  have hm := Nat.mul_le_mul_left Ln hden
  omega

/-- `StopOK` is upward closed in its denominator parameter. -/
theorem StopOK_mono_up {q Q Ln Ld : ℕ} (hle : q ≤ Q)
    (h : StopOK q Ln Ld) : StopOK Q Ln Ld := by
  unfold StopOK ratioLe at h ⊢
  have hm := Nat.mul_le_mul_left Ln hle
  omega

/-- The ripple boolean predicate is upward closed when `Ld > 0`. -/
theorem rippleOKB_mono {Ln Ld : ℕ} (hLd : 0 < Ld) :
    ∀ a b, a ≤ b → rippleOKB a Ln Ld = true →
      rippleOKB b Ln Ld = true := by
  intro a b hab ha
  rw [rippleOKB_eq_true] at ha ⊢
  have ha1 : 1 ≤ a := by
    by_cases h1 : 1 ≤ a
    · exact h1
    · exfalso
      have ha0 : a = 0 := by omega
      subst ha0
      unfold RippleOK ratioLe at ha
      simp at ha
      omega
  exact RippleOK_mono_up ha1 hab ha

/-- The stop boolean predicate is upward closed when `Ld > 0`. -/
theorem stopOKB_mono {Ln Ld : ℕ} (_hLd : 0 < Ld) :
    ∀ a b, a ≤ b → stopOKB a Ln Ld = true →
      stopOKB b Ln Ld = true := by
  intro a b hab ha
  rw [stopOKB_eq_true] at ha ⊢
  exact StopOK_mono_up hab ha

/-- Model of `required_ripple_den` with explicit upper bound `hi`. -/
def requiredRippleDenModel (Ln Ld hi : ℕ) : Option ℕ :=
  if rippleOKB hi Ln Ld then
    some (searchMin (fun r => rippleOKB r Ln Ld) 1 hi)
  else none

/-- Correctness of `requiredRippleDenModel`: it returns the least `r` with
    `RippleOK r Ln Ld` whenever the upper bound passes. -/
theorem requiredRippleDenModel_leastOK {Ln Ld hi : ℕ} (hLd : 0 < Ld)
    (hhiPos : 1 ≤ hi) (hhi : rippleOKB hi Ln Ld = true) :
    ∃ r, requiredRippleDenModel Ln Ld hi = some r ∧
      leastOK (fun r => RippleOK r Ln Ld) r := by
  have hleastB := searchMin_leastOK (fun r => rippleOKB r Ln Ld)
    (rippleOKB_mono (Ln := Ln) (Ld := Ld) hLd) hhiPos hhi
    (by
      intro y hy
      have hy0 : y = 0 := by omega
      subst hy0
      exact rippleOKB_zero_false hLd)
  refine ⟨searchMin (fun r => rippleOKB r Ln Ld) 1 hi, ?_, ?_⟩
  · unfold requiredRippleDenModel
    rw [ite_eq_left hhi]
  · refine ⟨(rippleOKB_eq_true).mp hleastB.1, ?_⟩
    intro y hy
    exact hleastB.2 y ((rippleOKB_eq_true).mpr hy)

/-- Model of `required_stop_den` with explicit upper bound `hi`. -/
def requiredStopDenModel (Ln Ld hi : ℕ) : Option ℕ :=
  if stopOKB hi Ln Ld then
    some (searchMin (fun q => stopOKB q Ln Ld) 1 hi)
  else none

/-- Correctness of `requiredStopDenModel`: it returns the least `q` with
    `StopOK q Ln Ld` whenever the upper bound passes. -/
theorem requiredStopDenModel_leastOK {Ln Ld hi : ℕ} (hLd : 0 < Ld)
    (hhiPos : 1 ≤ hi) (hhi : stopOKB hi Ln Ld = true) :
    ∃ q, requiredStopDenModel Ln Ld hi = some q ∧
      leastOK (fun q => StopOK q Ln Ld) q := by
  have hleastB := searchMin_leastOK (fun q => stopOKB q Ln Ld)
    (stopOKB_mono (Ln := Ln) (Ld := Ld) hLd) hhiPos hhi
    (by
      intro y hy
      have hy0 : y = 0 := by omega
      subst hy0
      exact stopOKB_zero_false hLd)
  refine ⟨searchMin (fun q => stopOKB q Ln Ld) 1 hi, ?_, ?_⟩
  · unfold requiredStopDenModel
    rw [ite_eq_left hhi]
  · refine ⟨(stopOKB_eq_true).mp hleastB.1, ?_⟩
    intro y hy
    exact hleastB.2 y ((stopOKB_eq_true).mpr hy)

/-- Concrete Rust model of `required_ripple_den` with
    `hi = MAX_GAIN_DEN`. -/
def requiredRippleRustModel (Ln Ld : ℕ) : Option ℕ :=
  requiredRippleDenModel Ln Ld maxGainDenNat

theorem requiredRippleRustModel_leastOK {Ln Ld : ℕ} (hLd : 0 < Ld)
    (hhi : rippleOKB maxGainDenNat Ln Ld = true) :
    ∃ r, requiredRippleRustModel Ln Ld = some r ∧
      leastOK (fun r => RippleOK r Ln Ld) r :=
  requiredRippleDenModel_leastOK hLd (by norm_num [maxGainDenNat]) hhi

/-- Concrete Rust model of `required_stop_den` with
    `hi = MAX_GAIN_DEN`. -/
def requiredStopRustModel (Ln Ld : ℕ) : Option ℕ :=
  requiredStopDenModel Ln Ld maxGainDenNat

theorem requiredStopRustModel_leastOK {Ln Ld : ℕ} (hLd : 0 < Ld)
    (hhi : stopOKB maxGainDenNat Ln Ld = true) :
    ∃ q, requiredStopRustModel Ln Ld = some q ∧
      leastOK (fun q => StopOK q Ln Ld) q :=
  requiredStopDenModel_leastOK hLd (by norm_num [maxGainDenNat]) hhi

/-- End-to-end passband certificate using the `required_ripple_den` model:
    from the model output `ripple`, the upper-bound feasibility check, the
    exact error numerator, and the integer row checks at `(ripple, slope)`,
    derive the whole-bank `WithinPass` certificate. -/
theorem certificate_pass_rows_at_rated_band_required_ripple
    {u K num den n r d ripple slope e Ln Ld : ℕ}
    {rows : List (List ℤ)} {δ : ℝ}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hLd : 0 < Ld)
    (hrippleHi : rippleOKB maxGainDenNat Ln Ld = true)
    (hrippleModel : requiredRippleRustModel Ln Ld = some ripple)
    (hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) ripple slope p
        (rowAt rows p) = true)
    (herror : errorBoundNum n slope = some e) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope
        ((e : ℝ) / (errorScaleNat : ℝ)) := by
  obtain ⟨s, hmodelS, hleastS⟩ := requiredRippleRustModel_leastOK hLd hrippleHi
  have hseq : s = ripple := by
    rw [hmodelS] at hrippleModel
    injection hrippleModel
  rw [hseq] at hleastS
  have hrippleOK : rippleOKB ripple Ln Ld = true :=
    (rippleOKB_eq_true).mpr hleastS.1
  have hrNat : 0 < ripple := by
    by_contra h0
    have hz : ripple = 0 := by omega
    subst hz
    rw [rippleOKB_zero_false hLd] at hrippleOK
    contradiction
  have hr : 0 < (ripple : ℝ) := by exact_mod_cast hrNat
  exact certificate_pass_rows_at_rated_band_error_bound (u := u) (K := K)
    (num := num) (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (e := e) (rows := rows) (δ := δ)
    hu hv hq hpick hr hδ ht _hrows hok herror

/-- End-to-end stopband certificate using the `required_stop_den` model:
    from the model output `q`, the upper-bound feasibility check, and the
    integer stop row checks at that `q`, derive the whole-bank stopbound. -/
theorem certificate_stop_rows_at_rated_band_required_stop
    {u K num den n r d q Ln Ld : ℕ}
    {rows : List (List ℤ)} {ω : ℝ}
    (hv : validBand num den)
    (hq : quantizeStopFloor num den = some n)
    (hpick : stopPickRatio n = some (r, d))
    (_hrows : rows.length = u)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hLd : 0 < Ld)
    (hstopHi : stopOKB maxGainDenNat Ln Ld = true)
    (hstopModel : requiredStopRustModel Ln Ld = some q)
    (hok : ∀ p < u,
      stopOKG ((r : ℤ) - (d : ℤ)) (r : ℤ) (d : ℤ) q (rowAt rows p) = true)
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    ∀ p < u, ∀ a : ℝ, ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
  obtain ⟨s, hmodelS, hleastS⟩ := requiredStopRustModel_leastOK hLd hstopHi
  have hseq : s = q := by
    rw [hmodelS] at hstopModel
    injection hstopModel
  rw [hseq] at hleastS
  have hstopOK : stopOKB q Ln Ld = true := (stopOKB_eq_true).mpr hleastS.1
  have hqNat : 0 < q := by
    by_contra h0
    have hz : q = 0 := by omega
    subst hz
    rw [stopOKB_zero_false hLd] at hstopOK
    contradiction
  exact certificate_stop_rows_at_rated_band (u := u) (K := K) (num := num)
    (den := den) (n := n) (r := r) (d := d) (q := q) (rows := rows)
    hv hq hpick _hrows hqNat hlen hok hreq hpi

/-- `minimum_slope` never exceeds `MAX_GAIN_DEN` on the quantized passband
    domain, matching the Rust acceptance filter `x <= MAX_GAIN_DEN`. -/
theorem minimumSlope_le_maxGainDenNat {passN : ℕ} (hpass : passN < bandHalfNat) :
    minimumSlope passN ≤ maxGainDenNat := by
  have h := minimumSlope_le_four hpass
  unfold maxGainDenNat
  omega

end Fir
