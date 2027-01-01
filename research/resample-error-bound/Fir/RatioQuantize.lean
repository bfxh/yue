module

public import Fir.RatioCover

@[expose] public section

noncomputable section

namespace Fir

/-- Upper end of the allowed band-bin range (`2^11`), matching Rust
    `BAND_SCALE / 2` and the strict upper bound `n < 2048`. -/
def bandHalfNat : ℕ := 2048

/-- Exact rational model of a legal band input `num / den`: positive and at
    most half the sample rate. -/
def validBand (num den : ℕ) : Prop :=
  0 < den ∧ 0 < num ∧ 2 * num ≤ den

instance (num den : ℕ) : Decidable (validBand num den) := by
  unfold validBand
  infer_instance

/-- Exact rational grid ceiling `ceil(4096 * num / den)`. -/
def gridCeil (num den : ℕ) : ℕ :=
  (num * bandScaleNat + (den - 1)) / den

/-- Exact rational grid floor `floor(4096 * num / den)`. -/
def gridFloor (num den : ℕ) : ℕ :=
  (num * bandScaleNat) / den

/-- `quantize_pass_ceil` correction loop in the exact rational model:
    `n < 2048` and `n / 4096 < num / den` increments `n`. -/
def passCeilLoop (num den : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
      if n < bandHalfNat ∧ n * den < num * bandScaleNat then
        passCeilLoop num den fuel (n + 1)
      else n

/-- `quantize_stop_floor` correction loop in the exact rational model:
    `n > 0` and `num / den < n / 4096` decrements `n`. -/
def stopFloorLoop (num den : ℕ) : ℕ → ℕ → ℕ
  | 0, n => n
  | fuel + 1, n =>
      if 0 < n ∧ num * bandScaleNat < n * den then
        stopFloorLoop num den fuel (n - 1)
      else n

/-- Exact rational model of `quantize_pass_ceil`: positive input at most
    `1/2`, ceiling grid bin, run the correction loop, require `0 < n < 2048`. -/
def quantizePassCeil (num den : ℕ) : Option ℕ :=
  if validBand num den then
    let n := passCeilLoop num den bandHalfNat (gridCeil num den)
    if 0 < n ∧ n < bandHalfNat then some n else none
  else none

/-- Exact rational model of `quantize_stop_floor`: positive input at most
    `1/2`, floor grid bin, run the correction loop, require `0 < n < 2048`. -/
def quantizeStopFloor (num den : ℕ) : Option ℕ :=
  if validBand num den then
    let n := stopFloorLoop num den bandHalfNat (gridFloor num den)
    if 0 < n ∧ n < bandHalfNat then some n else none
  else none

theorem gridCeil_mul_ge (num den : ℕ) (hden : 0 < den) :
    num * bandScaleNat ≤ gridCeil num den * den := by
  unfold gridCeil
  have hdm := Nat.div_add_mod (num * bandScaleNat + (den - 1)) den
  have hmod := Nat.mod_lt (num * bandScaleNat + (den - 1)) hden
  rw [Nat.mul_comm] at hdm
  omega

theorem gridFloor_mul_le (num den : ℕ) :
    gridFloor num den * den ≤ num * bandScaleNat := by
  unfold gridFloor
  exact Nat.div_mul_le_self (num * bandScaleNat) den

private theorem gridCeil_pos {num den : ℕ} (hv : validBand num den) :
    0 < gridCeil num den := by
  have hden := hv.1
  have hnum := hv.2.1
  have hge := gridCeil_mul_ge num den hden
  have hpos : 0 < num * bandScaleNat := by
    apply Nat.mul_pos hnum
    unfold bandScaleNat
    omega
  by_cases hz : gridCeil num den = 0
  · rw [hz] at hge
    simp only [Nat.zero_mul] at hge
    omega
  · omega

/-- On `gridCeil`, the pass-ceil correction loop has already stopped. -/
theorem passCeilLoop_fixed {num den : ℕ} (hden : 0 < den) :
    ∀ fuel, passCeilLoop num den fuel (gridCeil num den) = gridCeil num den := by
  intro fuel
  have hge := gridCeil_mul_ge num den hden
  have hnot : ¬ (gridCeil num den < bandHalfNat ∧
      gridCeil num den * den < num * bandScaleNat) := by
    intro h
    omega
  cases fuel with
  | zero => rfl
  | succ fuel =>
      unfold passCeilLoop
      rw [ite_eq_right hnot]

/-- On `gridFloor`, the stop-floor correction loop has already stopped. -/
theorem stopFloorLoop_fixed (num den : ℕ) :
    ∀ fuel, stopFloorLoop num den fuel (gridFloor num den) = gridFloor num den := by
  intro fuel
  have hle := gridFloor_mul_le num den
  have hnot : ¬ (0 < gridFloor num den ∧
      num * bandScaleNat < gridFloor num den * den) := by
    intro h
    omega
  cases fuel with
  | zero => rfl
  | succ fuel =>
      unfold stopFloorLoop
      rw [ite_eq_right hnot]

/-- Exact characterization of `quantizePassCeil` on legal rational inputs. -/
theorem quantizePassCeil_eq_some_iff {num den n : ℕ} (hv : validBand num den) :
    quantizePassCeil num den = some n ↔
      n = gridCeil num den ∧ 0 < n ∧ n < bandHalfNat := by
  unfold quantizePassCeil
  rw [ite_eq_left hv]
  dsimp only
  rw [passCeilLoop_fixed hv.1 bandHalfNat]
  have hpos := gridCeil_pos hv
  by_cases hc : 0 < gridCeil num den ∧ gridCeil num den < bandHalfNat
  · rw [ite_eq_left hc]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_, ?_⟩ <;> omega
    · intro h
      have hn : n = gridCeil num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hc]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hc
      constructor
      · have := h.2.1
        omega
      · have := h.2.2
        omega

/-- Exact characterization of `quantizeStopFloor` on legal rational inputs. -/
theorem quantizeStopFloor_eq_some_iff {num den n : ℕ} (hv : validBand num den) :
    quantizeStopFloor num den = some n ↔
      n = gridFloor num den ∧ 1 ≤ n ∧ n < bandHalfNat := by
  unfold quantizeStopFloor
  rw [ite_eq_left hv]
  dsimp only
  rw [stopFloorLoop_fixed]
  by_cases hcond : 0 < gridFloor num den ∧ gridFloor num den < bandHalfNat
  · rw [ite_eq_left hcond]
    constructor
    · intro heq
      injection heq with hval
      refine ⟨hval.symm, ?_⟩
      constructor
      · omega
      · omega
    · intro h
      have hn : n = gridFloor num den := h.1
      subst hn
      rfl
  · rw [ite_eq_right hcond]
    constructor
    · intro h
      cases h
    · intro h
      exfalso
      apply hcond
      have hg := h.1
      constructor
      · have := h.2.1
        omega
      · have := h.2.2
        omega

/-- Pass-ceil quantization covers the requested band: `num/den ≤ n/4096`. -/
theorem quantizePassCeil_sound {num den n : ℕ} (hv : validBand num den)
    (h : quantizePassCeil num den = some n) :
    num * bandScaleNat ≤ n * den := by
  have hn := (quantizePassCeil_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridCeil_mul_ge num den hv.1

/-- Stop-floor quantization covers the requested band: `n/4096 ≤ num/den`. -/
theorem quantizeStopFloor_sound {num den n : ℕ} (hv : validBand num den)
    (h : quantizeStopFloor num den = some n) :
    n * den ≤ num * bandScaleNat := by
  have hn := (quantizeStopFloor_eq_some_iff hv).mp h
  rw [hn.1]
  exact gridFloor_mul_le num den

/-- End-to-end passband certificate at a rational requested band `num/den`:
    `quantize_pass_ceil` produces a bin covered by `passPickRatio`, and the
    integer row tests at the resulting `(b,r,d) = (d-r,r,d)` imply
    `WithinPass` everywhere in the requested passband. -/
theorem certificate_pass_rows_at_rated_band {u K num den n r d ripple slope : ℕ}
    {rows : List (List ℤ)} {δ err : ℝ}
    (hu : 0 < u) (hv : validBand num den)
    (hq : quantizePassCeil num den = some n)
    (hpick : passPickRatio n = some (r, d))
    (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ) * (2 * δ - δ ^ 2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u,
      passOKG u K ((d : ℤ) - (r : ℤ)) (r : ℤ) (d : ℤ) ripple slope p
        (rowAt rows p) = true)
    (hA : 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) ≤ (slope : ℝ) * err)
    (he : err < 1) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope err := by
  have hqiff := (quantizePassCeil_eq_some_iff hv).mp hq
  have hn0 : 0 < n := hqiff.2.1
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hge := quantizePassCeil_sound hv hq
  have hdenpos : 0 < den := hv.1
  have hsRpos : (0 : ℝ) < (bandScaleNat : ℝ) := by
    dsimp [bandScaleNat]; norm_num
  have hratio : (num : ℝ) / (den : ℝ) ≤ (n : ℝ) / (bandScaleNat : ℝ) := by
    rw [div_le_div_iff₀ (by exact_mod_cast hdenpos) hsRpos]
    have hgeR : (num : ℝ) * (bandScaleNat : ℝ) ≤ (n : ℝ) * (den : ℝ) := by
      exact_mod_cast hge
    nlinarith
  have hband : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤
      2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  intro p hp ω hw
  exact certificate_pass_rows_ratio (u := u) (K := K) (n := n) (r := r) (d := d)
    (ripple := ripple) (slope := slope) (rows := rows)
    (A := 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ))) (δ := δ) (err := err)
    hu hn0 hn2 hpick hr hs hδ ht _hrows hok hA he le_rfl p hp ω (hw.trans hband)

/-- End-to-end stopband certificate at a rational requested band `num/den`:
    `quantize_stop_floor` produces a bin covered by `stopPickRatio`, and the
    integer row tests imply the stopband gain bound from the requested
    stopband frequency through Nyquist. -/
theorem certificate_stop_rows_at_rated_band {u K num den n r d q : ℕ}
    {rows : List (List ℤ)} {ω : ℝ}
    (hv : validBand num den)
    (hq : quantizeStopFloor num den = some n)
    (hpick : stopPickRatio n = some (r, d))
    (_hrows : rows.length = u)
    (hqq : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2 * K + 1)
    (hok : ∀ p < u,
      stopOKG ((r : ℤ) - (d : ℤ)) (r : ℤ) (d : ℤ) q (rowAt rows p) = true)
    (hreq : 2 * Real.pi * ((num : ℝ) / (den : ℝ)) ≤ |ω|)
    (hpi : |ω| ≤ Real.pi) :
    ∀ p < u, ∀ a : ℝ, ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1 / (q : ℝ) := by
  have hqiff := (quantizeStopFloor_eq_some_iff hv).mp hq
  have hn0 : 0 < n := by omega
  have hnlt : n < bandHalfNat := hqiff.2.2
  have hn2 : 2 * n < bandScaleNat := by
    dsimp [bandHalfNat, bandScaleNat] at hnlt ⊢
    omega
  have hle := quantizeStopFloor_sound hv hq
  have hdenpos : 0 < den := hv.1
  have hsRpos : (0 : ℝ) < (bandScaleNat : ℝ) := by
    dsimp [bandScaleNat]; norm_num
  have hratio : (n : ℝ) / (bandScaleNat : ℝ) ≤ (num : ℝ) / (den : ℝ) := by
    rw [div_le_div_iff₀ hsRpos (by exact_mod_cast hdenpos)]
    have hleR : (n : ℝ) * (den : ℝ) ≤ (num : ℝ) * (bandScaleNat : ℝ) := by
      exact_mod_cast hle
    nlinarith
  have hband : 2 * Real.pi * ((n : ℝ) / (bandScaleNat : ℝ)) ≤
      2 * Real.pi * ((num : ℝ) / (den : ℝ)) := by
    have hpi : 0 ≤ Real.pi := Real.pi_pos.le
    nlinarith
  intro p hp a
  exact certificate_stop_rows_ratio (u := u) (K := K) (n := n) (r := r) (d := d)
    (q := q) (rows := rows) (B := 2 * Real.pi * ((num : ℝ) / (den : ℝ)))
    hn0 hn2 hpick _hrows hqq hlen hok hband hreq hpi p hp a

end Fir
