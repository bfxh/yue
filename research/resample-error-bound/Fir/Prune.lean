module

public import Fir.Certificate

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Concrete monotonicity and decomposition lemmas for the integer certificate
    predicates used by the phase-pruning search (`passOKG`, `stopOKG`,
    `powerOK`). The abstract threshold argument lives in `Yue.CertPrune`; this
    module instantiates it on the exact predicates of `Fir.Certificate`. -/

/-- Fixed-point DC gain magnitude `2^30`. -/
def gateH : ℤ := 1073741824

theorem gateH_pos : (0 : ℤ) < gateH := by decide

@[simp] theorem gateH_sq : gateH * gateH = 1152921504606846976 := by decide

theorem mass_nonneg : ∀ xs : List ℤ, 0 ≤ mass xs
  | [] => by simp [mass]
  | a :: as => by
      rw [mass]
      have ha : 0 ≤ |a| := abs_nonneg a
      have ih := mass_nonneg as
      linarith

/-- L¹ mass of the integer residual is nonnegative, so `powerOK` is downward
    closed in its final denominator argument: a stronger threshold implies all
    weaker positive thresholds. Mirrors the phase-pruning monotonicity in
    `cert.rs`. -/
theorem powerOK_den_mono {b r d goal tolerance den den' : ℤ} {xs : List ℤ}
    (h : powerOK b r d goal tolerance den xs = true)
    (h0 : 0 < den') (hle : den' ≤ den) :
    powerOK b r d goal tolerance den' xs = true := by
  unfold powerOK at h ⊢
  simp only [decide_eq_true_eq] at h ⊢
  obtain ⟨hpos, _, hbound⟩ := h
  refine ⟨hpos, h0, ?_⟩
  set s := d * (backward b r d (lags xs)).1 with hs
  set w := combine [d * (backward b r d (lags xs)).1 *
      (energy0 xs - goal)]
      (combine (sweep b r (backward b r d (lags xs)).2.1)
        (times (-2*d) (backward b r d (lags xs)).2.2)) with hw
  have hm : 0 ≤ mass w := mass_nonneg w
  calc
    den' * mass w ≤ den * mass w := mul_le_mul_of_nonneg_right hle hm
    _ ≤ tolerance * s := hbound

/-- `powerOK` with `goal = gateH²`, `tolerance = gateH²` is the ripple test. -/
theorem powerOK_ripple_iff {b r d ripple : ℤ} {xs : List ℤ} :
    powerOK b r d (gateH * gateH) (gateH * gateH) ripple xs = true ↔
      (0 < d * (backward b r d (lags xs)).1 ∧ 0 < ripple ∧
        ripple * mass (combine [d * (backward b r d (lags xs)).1 *
            (energy0 xs - gateH * gateH)]
          (combine (sweep b r (backward b r d (lags xs)).2.1)
            (times (-2*d) (backward b r d (lags xs)).2.2))) ≤
          (gateH * gateH) * (d * (backward b r d (lags xs)).1)) := by
  simp only [powerOK, decide_eq_true_eq]

/-- Expanded boolean decomposition of `passOKG` into its explicit DC head,
    ripple test and derivative/slope test. -/
theorem passOKG_eq_tests (u K : ℕ) (b r d : ℤ) (ripple slope p : ℕ)
    (xs : List ℤ) :
    passOKG u K b r d ripple slope p xs = true ↔
      xs.length = 2*K+1 ∧ xs.sum = gateH ∧
      powerOK b r d (gateH * gateH) (gateH * gateH) (ripple : ℤ) xs = true ∧
      powerOK b r d 0 (((u : ℤ) * gateH) * ((u : ℤ) * gateH))
        ((slope : ℤ) * slope)
        (weighted (u : ℤ) (-((u : ℤ) * (K : ℤ)) - (p : ℤ)) xs) = true := by
  simp only [passOKG, gateH, Bool.and_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨hlen, hsum⟩, hrip⟩, hslope⟩
    exact ⟨hlen, hsum, hrip, hslope⟩
  · rintro ⟨hlen, hsum, hrip, hslope⟩
    exact ⟨⟨⟨hlen, hsum⟩, hrip⟩, hslope⟩

/-- Expanded boolean form of `stopOKG`. -/
theorem stopOKG_eq_test (b r d : ℤ) (q : ℕ) (xs : List ℤ) :
    stopOKG b r d q xs = true ↔
      powerOK b r d 0 (gateH * gateH) ((q : ℤ) * q) xs = true := by
  simp only [stopOKG, gateH]

private theorem int_sq_le_sq {a b : ℕ} (_ha : 0 < a) (h : a ≤ b) :
    (a : ℤ) * a ≤ (b : ℤ) * b := by
  have ha' : (0 : ℤ) ≤ (a : ℤ) := by exact_mod_cast Nat.zero_le a
  have h' : (a : ℤ) ≤ (b : ℤ) := by exact_mod_cast h
  nlinarith

private theorem int_sq_pos {a : ℕ} (ha : 0 < a) : (0 : ℤ) < (a : ℤ) * a := by
  have ha' : (0 : ℤ) < (a : ℤ) := by exact_mod_cast ha
  nlinarith

/-- `passOKG` is downward closed in both threshold integers. -/
theorem passOKG_mono {u K : ℕ} {b r d : ℤ}
    {ripple ripple' slope slope' p : ℕ} {xs : List ℤ}
    (hc : passOKG u K b r d ripple slope p xs = true)
    (hr0 : 0 < ripple') (hsl0 : 0 < slope')
    (hr : ripple' ≤ ripple) (hsl : slope' ≤ slope) :
    passOKG u K b r d ripple' slope' p xs = true := by
  rw [passOKG_eq_tests] at hc ⊢
  obtain ⟨hlen, hsum, hrip, hslope⟩ := hc
  refine ⟨hlen, hsum, ?_, ?_⟩
  · exact powerOK_den_mono hrip (by exact_mod_cast hr0) (by exact_mod_cast hr)
  · have hsq := int_sq_le_sq hsl0 hsl
    have hpos := int_sq_pos hsl0
    exact powerOK_den_mono hslope hpos hsq

/-- `stopOKG` is downward closed in its amplitude threshold `q`. -/
theorem stopOKG_mono {b r d : ℤ} {q q' : ℕ} {xs : List ℤ}
    (hc : stopOKG b r d q xs = true) (hq0 : 0 < q') (hq : q' ≤ q) :
    stopOKG b r d q' xs = true := by
  rw [stopOKG_eq_test] at hc ⊢
  exact powerOK_den_mono hc (int_sq_pos hq0) (int_sq_le_sq hq0 hq)

/-- The DC head check of `passOKG` as a standalone boolean predicate. -/
def passHeadOK (K : ℕ) (xs : List ℤ) : Bool :=
  decide (xs.length = 2*K+1 ∧ xs.sum = gateH)

theorem passHeadOK_iff (K : ℕ) (xs : List ℤ) :
    passHeadOK K xs = true ↔ xs.length = 2*K+1 ∧ xs.sum = gateH := by
  simp only [passHeadOK, decide_eq_true_eq]

/-- Extracting the three concrete checks from a successful `passOKG`. -/
theorem passOKG_head {u K : ℕ} {b r d : ℤ} {ripple slope p : ℕ} {xs : List ℤ}
    (hc : passOKG u K b r d ripple slope p xs = true) : passHeadOK K xs = true := by
  rw [passHeadOK_iff]
  have h := (passOKG_eq_tests u K b r d ripple slope p xs).mp hc
  exact ⟨h.1, h.2.1⟩

/-- A successful `stopOKG` supplies the exact integer `powerOK` premise used by
    `Fir.row_stop_general`; this theorem names the instantiation explicitly. -/
theorem stopOKG_imp_powerOK {b r d : ℤ} {q : ℕ} {xs : List ℤ}
    (hc : stopOKG b r d q xs = true) :
    powerOK b r d 0 (gateH * gateH) ((q : ℤ) * q) xs = true :=
  (stopOKG_eq_test b r d q xs).mp hc

/-- A successful `passOKG` supplies both concrete `powerOK` premises used by
    `Fir.pass_power_general`. -/
theorem passOKG_imp_powerOK {u K : ℕ} {b r d : ℤ} {ripple slope p : ℕ}
    {xs : List ℤ} (hc : passOKG u K b r d ripple slope p xs = true) :
    powerOK b r d (gateH * gateH) (gateH * gateH) (ripple : ℤ) xs = true ∧
    powerOK b r d 0 (((u : ℤ) * gateH) * ((u : ℤ) * gateH))
      ((slope : ℤ) * slope)
      (weighted (u : ℤ) (-((u : ℤ) * (K : ℤ)) - (p : ℤ)) xs) = true := by
  have h := (passOKG_eq_tests u K b r d ripple slope p xs).mp hc
  exact ⟨h.2.2.1, h.2.2.2⟩

end Fir
