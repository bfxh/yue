module

public import Fir.RatioQuantize

@[expose] public section

noncomputable section

namespace Fir

/-- `2π` rational upper-bound numerator in `cert.rs` (`710/113`). -/
def twoPiNumNat : ℕ := 710

/-- `2π` rational upper-bound denominator in `cert.rs`. -/
def twoPiDenNat : ℕ := 113

/-- Error-bound rational scale `10^9` in `cert.rs`. -/
def errorScaleNat : ℕ := 1_000_000_000

/-- Natural-number ceiling division `ceil(a / b)`, used only with `0 < b`. -/
def ceilDiv (a b : ℕ) : ℕ := (a + b - 1) / b

/-- Basic characterization of ceiling division: `ceil(a/b) ≤ c ↔ a ≤ c*b`. -/
theorem ceilDiv_le_iff {a b c : ℕ} (hb : 0 < b) :
    ceilDiv a b ≤ c ↔ a ≤ c * b := by
  unfold ceilDiv
  rw [Nat.div_le_iff_le_mul hb]
  omega

private theorem ceilDiv_pos {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    0 < ceilDiv a b := by
  unfold ceilDiv
  exact Nat.div_pos (by omega) hb

/-- Integer model of `error_bound_num(pass_n, slope)`. -/
def errorBoundNum (passN slope : ℕ) : Option ℕ :=
  if slope = 0 then none
  else
    let a := twoPiNumNat * passN * errorScaleNat
    let b := twoPiDenNat * bandScaleNat * slope
    let err := ceilDiv a b
    if err = 0 ∨ errorScaleNat ≤ err then none else some err

/-- `minimum_slope` error-bound branch `from_err`. -/
def fromErrNum (passN : ℕ) : ℕ :=
  ceilDiv (twoPiNumNat * passN * errorScaleNat)
    (twoPiDenNat * bandScaleNat * (errorScaleNat - 1))

/-- `minimum_slope` angle branch `from_pi`. -/
def fromPiNum (passN : ℕ) : ℕ :=
  (twoPiNumNat * passN) / (twoPiDenNat * bandScaleNat) + 1

/-- Integer model of `minimum_slope`: max of `from_err`, `from_pi`, and `1`. -/
def minimumSlope (passN : ℕ) : ℕ :=
  Nat.max (Nat.max (fromErrNum passN) (fromPiNum passN)) 1

/-- Exact characterization of `errorBoundNum` on positive `slope`. -/
theorem errorBoundNum_eq_some_iff {passN slope e : ℕ} (hs : 0 < slope) :
    errorBoundNum passN slope = some e ↔
      e = ceilDiv (twoPiNumNat * passN * errorScaleNat)
            (twoPiDenNat * bandScaleNat * slope) ∧
      0 < e ∧ e < errorScaleNat := by
  unfold errorBoundNum
  have hsne : slope ≠ 0 := by omega
  simp only [hsne, ↓reduceIte]
  by_cases hbad : ceilDiv (twoPiNumNat * passN * errorScaleNat)
      (twoPiDenNat * bandScaleNat * slope) = 0 ∨
      errorScaleNat ≤ ceilDiv (twoPiNumNat * passN * errorScaleNat)
        (twoPiDenNat * bandScaleNat * slope)
  · simp only [hbad, ↓reduceIte, reduceCtorEq, false_iff]
    intro h
    cases hbad with
    | inl h0 => omega
    | inr hle => omega
  · have hgood : 0 < ceilDiv (twoPiNumNat * passN * errorScaleNat)
        (twoPiDenNat * bandScaleNat * slope) ∧
        ceilDiv (twoPiNumNat * passN * errorScaleNat)
          (twoPiDenNat * bandScaleNat * slope) < errorScaleNat := by
      constructor <;> omega
    simp only [hbad, ↓reduceIte]
    constructor
    · intro heq
      injection heq with he
      subst he
      exact ⟨rfl, hgood⟩
    · intro h
      rw [h.1]

/-- For positive `pass_n`, `error_bound_num` returns `some` iff
    `slope ≥ from_err`. -/
theorem errorBoundNum_some_iff_fromErr_le {passN slope : ℕ} (hn : 0 < passN) :
    (∃ e, errorBoundNum passN slope = some e) ↔ fromErrNum passN ≤ slope := by
  by_cases hs : slope = 0
  · subst hs
    simp only [errorBoundNum, ite_true]
    constructor
    · intro h
      obtain ⟨e, he⟩ := h
      contradiction
    · intro h
      have hpos : 0 < fromErrNum passN := by
        unfold fromErrNum ceilDiv
        apply Nat.div_pos
        · unfold twoPiNumNat errorScaleNat
          omega
        · unfold twoPiDenNat bandScaleNat errorScaleNat
          omega
      omega
  · have hspos : 0 < slope := by omega
    have hnum : 0 < twoPiNumNat * passN * errorScaleNat := by
      unfold twoPiNumNat errorScaleNat
      omega
    have hden : 0 < twoPiDenNat * bandScaleNat * slope := by
      unfold twoPiDenNat bandScaleNat
      omega
    have hden2 : 0 < twoPiDenNat * bandScaleNat * (errorScaleNat - 1) := by
      unfold twoPiDenNat bandScaleNat errorScaleNat
      omega
    have herrpos : 0 < ceilDiv (twoPiNumNat * passN * errorScaleNat)
        (twoPiDenNat * bandScaleNat * slope) := ceilDiv_pos hnum hden
    constructor
    · intro h
      obtain ⟨e, he⟩ := h
      have heq := (errorBoundNum_eq_some_iff hspos).mp he
      have hle : ceilDiv (twoPiNumNat * passN * errorScaleNat)
          (twoPiDenNat * bandScaleNat * slope) ≤ errorScaleNat - 1 := by
        have hlt := heq.2.2
        have hval := heq.1
        rw [← hval]
        unfold errorScaleNat at hlt ⊢
        omega
      have hbound : twoPiNumNat * passN * errorScaleNat ≤
          (errorScaleNat - 1) * (twoPiDenNat * bandScaleNat * slope) :=
        (ceilDiv_le_iff hden).mp hle
      unfold fromErrNum
      rw [ceilDiv_le_iff hden2]
      calc
        twoPiNumNat * passN * errorScaleNat
            ≤ (errorScaleNat - 1) * (twoPiDenNat * bandScaleNat * slope) := hbound
        _ = slope * (twoPiDenNat * bandScaleNat * (errorScaleNat - 1)) := by
          ac_rfl
    · intro hF
      have hle : ceilDiv (twoPiNumNat * passN * errorScaleNat)
          (twoPiDenNat * bandScaleNat * slope) ≤ errorScaleNat - 1 := by
        unfold fromErrNum at hF
        rw [ceilDiv_le_iff hden2] at hF
        rw [ceilDiv_le_iff hden]
        calc
          twoPiNumNat * passN * errorScaleNat
              ≤ slope * (twoPiDenNat * bandScaleNat * (errorScaleNat - 1)) := hF
          _ = (errorScaleNat - 1) * (twoPiDenNat * bandScaleNat * slope) := by
            ac_rfl
      have hlt : ceilDiv (twoPiNumNat * passN * errorScaleNat)
          (twoPiDenNat * bandScaleNat * slope) < errorScaleNat := by
        unfold errorScaleNat at hle ⊢
        omega
      refine ⟨_, (errorBoundNum_eq_some_iff hspos).mpr ⟨rfl, herrpos, hlt⟩⟩

private theorem fromPiNum_le_fromErrNum {passN : ℕ} (hn : 0 < passN) :
    fromPiNum passN ≤ fromErrNum passN := by
  unfold fromPiNum fromErrNum
  let q := twoPiNumNat * passN
  let C := twoPiDenNat * bandScaleNat
  let S := errorScaleNat
  change q / C + 1 ≤ ceilDiv (q * S) (C * (S - 1))
  have hCpos : 0 < C := by
    dsimp only [C]
    unfold twoPiDenNat bandScaleNat
    omega
  have hSpos : 0 < S := by
    dsimp only [S]
    unfold errorScaleNat
    omega
  have hS1 : 0 < S - 1 := by
    dsimp only [S]
    unfold errorScaleNat
    omega
  have hden : 0 < C * (S - 1) := Nat.mul_pos hCpos hS1
  have hqpos : 0 < q := by
    dsimp only [q]
    unfold twoPiNumNat
    omega
  by_cases h : q / C + 1 ≤ ceilDiv (q * S) (C * (S - 1))
  · exact h
  · exfalso
    have hle : ceilDiv (q * S) (C * (S - 1)) ≤ q / C := by omega
    have hle' : q * S ≤ (q / C) * (C * (S - 1)) :=
      (ceilDiv_le_iff hden).mp hle
    have hdiv : q / C * C ≤ q := Nat.div_mul_le_self q C
    have hmul : (q / C) * (C * (S - 1)) = (q / C * C) * (S - 1) := by
      ac_rfl
    have h1 : (q / C) * (C * (S - 1)) ≤ q * (S - 1) := by
      rw [hmul]
      exact Nat.mul_le_mul_right (S - 1) hdiv
    have h2 : q * (S - 1) < q * S := by
      have hSlt : S - 1 < S := by
        dsimp only [S]
        unfold errorScaleNat
        omega
      exact Nat.mul_lt_mul_of_pos_left hSlt hqpos
    omega

/-- For positive `pass_n`, `minimum_slope` simplifies to `from_err`. -/
theorem minimumSlope_eq_fromErrNum {passN : ℕ} (hn : 0 < passN) :
    minimumSlope passN = fromErrNum passN := by
  unfold minimumSlope
  have hpi := fromPiNum_le_fromErrNum hn
  have herr : 1 ≤ fromErrNum passN := by
    unfold fromErrNum
    have h := ceilDiv_pos (a := twoPiNumNat * passN * errorScaleNat)
      (b := twoPiDenNat * bandScaleNat * (errorScaleNat - 1))
      (by unfold twoPiNumNat errorScaleNat; omega)
      (by unfold twoPiDenNat bandScaleNat errorScaleNat; omega)
    omega
  have hmax1 : Nat.max (fromErrNum passN) (fromPiNum passN) = fromErrNum passN :=
    Nat.max_eq_left hpi
  rw [hmax1]
  exact Nat.max_eq_left herr

/-- For positive `pass_n`, `slope ≥ minimum_slope` iff `errorBoundNum` succeeds. -/
theorem errorBoundNum_some_iff_minimumSlope_le {passN slope : ℕ} (hn : 0 < passN) :
    (∃ e, errorBoundNum passN slope = some e) ↔ minimumSlope passN ≤ slope := by
  rw [minimumSlope_eq_fromErrNum hn]
  exact errorBoundNum_some_iff_fromErr_le hn


private theorem errorBoundNum_slope_pos {passN slope e : ℕ}
    (h : errorBoundNum passN slope = some e) : 0 < slope := by
  by_contra h0
  have hz : slope = 0 := by omega
  subst hz
  simp [errorBoundNum] at h

/-- Real slope/error relation derived from the exact integer error bound:
    `2π pass_n/4096 ≤ slope * (e / 10^9)`. -/
theorem errorBoundNum_sound {passN slope e : ℕ}
    (h : errorBoundNum passN slope = some e) :
    2 * Real.pi * ((passN : ℝ) / (bandScaleNat : ℝ)) ≤
      (slope : ℝ) * ((e : ℝ) / (errorScaleNat : ℝ)) := by
  have hspos := errorBoundNum_slope_pos h
  have he := (errorBoundNum_eq_some_iff hspos).mp h
  have hdenpos : 0 < twoPiDenNat * bandScaleNat * slope := by
    apply Nat.mul_pos
    · apply Nat.mul_pos
      · norm_num [twoPiDenNat]
      · norm_num [bandScaleNat]
    · exact hspos
  have hceil_le : ceilDiv (twoPiNumNat * passN * errorScaleNat)
      (twoPiDenNat * bandScaleNat * slope) ≤ e := by
    rw [he.1]
  have hprod := (ceilDiv_le_iff hdenpos).mp hceil_le
  have hprodR : (twoPiNumNat : ℝ) * (passN : ℝ) * (errorScaleNat : ℝ) ≤
      (e : ℝ) * ((twoPiDenNat : ℝ) * (bandScaleNat : ℝ) * (slope : ℝ)) := by
    exact_mod_cast hprod
  have hpi2 : 2 * Real.pi ≤ (710 / 113 : ℝ) := by
    nlinarith [Real.pi_lt_d20]
  have h1 : 2 * Real.pi * ((passN : ℝ) / (bandScaleNat : ℝ)) ≤
      (710 / 113 : ℝ) * ((passN : ℝ) / (bandScaleNat : ℝ)) :=
    mul_le_mul_of_nonneg_right hpi2 (by positivity)
  have h2 : (710 / 113 : ℝ) * ((passN : ℝ) / (bandScaleNat : ℝ)) ≤
      (slope : ℝ) * ((e : ℝ) / (errorScaleNat : ℝ)) := by
    have hS : (bandScaleNat : ℝ) = 4096 := by norm_num [bandScaleNat]
    have hSpos : (0 : ℝ) < (bandScaleNat : ℝ) := by rw [hS]; norm_num
    have hEpos : (0 : ℝ) < (errorScaleNat : ℝ) := by
      norm_num [errorScaleNat]
    have hleft : (710 / 113 : ℝ) * ((passN : ℝ) / (bandScaleNat : ℝ)) =
        (710 * (passN : ℝ)) / (113 * (bandScaleNat : ℝ)) := by
      field_simp
    have hright : (slope : ℝ) * ((e : ℝ) / (errorScaleNat : ℝ)) =
        ((slope : ℝ) * (e : ℝ)) / (errorScaleNat : ℝ) := by
      field_simp
    rw [hleft, hright, div_le_div_iff₀
      (by positivity : (0 : ℝ) < 113 * (bandScaleNat : ℝ)) hEpos]
    have htmp := hprodR
    rw [show (twoPiNumNat : ℝ) = 710 by norm_num [twoPiNumNat],
        show (twoPiDenNat : ℝ) = 113 by norm_num [twoPiDenNat]] at htmp
    nlinarith [htmp]
  exact h1.trans h2

/-- End-to-end passband certificate using the exact Rust-style integer error
    bound: no separate slope/error relation is assumed; `errorBoundNum`
    supplies both `slope > 0`, `err < 1`, and `2πn/S ≤ slope·err`. -/
theorem certificate_pass_rows_at_rated_band_error_bound
    {u K num den n r d ripple slope e : ℕ}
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
    (herror : errorBoundNum n slope = some e) :
    ∀ p < u, ∀ ω : ℝ,
      |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope
        ((e : ℝ) / (errorScaleNat : ℝ)) := by
  have hsposNat := errorBoundNum_slope_pos herror
  have hs : 0 < (slope : ℝ) := by exact_mod_cast hsposNat
  have heq := (errorBoundNum_eq_some_iff hsposNat).mp herror
  have herr_lt : (e : ℝ) / (errorScaleNat : ℝ) < 1 := by
    have hltNat : e < errorScaleNat := heq.2.2
    have hltR : (e : ℝ) < (errorScaleNat : ℝ) := by exact_mod_cast hltNat
    have hEpos : (0 : ℝ) < (errorScaleNat : ℝ) := by norm_num [errorScaleNat]
    rw [div_lt_one hEpos]
    exact hltR
  have hA := errorBoundNum_sound herror
  exact certificate_pass_rows_at_rated_band (u := u) (K := K) (num := num)
    (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (rows := rows) (δ := δ)
    (err := (e : ℝ) / (errorScaleNat : ℝ))
    hu hv hq hpick hr hs hδ ht _hrows hok hA herr_lt

/-- Same end-to-end passband certificate starting only from the
    `minimumSlope` bound used by Rust: `minimumSlope n ≤ slope` guarantees an
    error numerator `e`, and the resulting rational error bound is supplied
    existentially. -/
theorem certificate_pass_rows_at_rated_band_minimum_slope
    {u K num den n r d ripple slope : ℕ}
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
    (hmin : minimumSlope n ≤ slope) :
    ∃ e, errorBoundNum n slope = some e ∧
      ∀ p < u, ∀ ω : ℝ,
        |ω| ≤ 2 * Real.pi * ((num : ℝ) / (den : ℝ)) →
        WithinPass K (frac u p) (rowAt rows p) ω δ slope
          ((e : ℝ) / (errorScaleNat : ℝ)) := by
  have hn0 : 0 < n := ((quantizePassCeil_eq_some_iff hv).mp hq).2.1
  obtain ⟨e, he⟩ := (errorBoundNum_some_iff_minimumSlope_le hn0).mpr hmin
  exact ⟨e, he, certificate_pass_rows_at_rated_band_error_bound (u := u) (K := K)
    (num := num) (den := den) (n := n) (r := r) (d := d) (ripple := ripple)
    (slope := slope) (e := e) (rows := rows) (δ := δ)
    hu hv hq hpick hr hδ ht _hrows hok he⟩

/-- For every quantized passband index (`pass_n < 2048`), `minimum_slope` is at
    most `4`. -/
theorem minimumSlope_le_four {passN : ℕ} (hpass : passN < bandHalfNat) :
    minimumSlope passN ≤ 4 := by
  have hpass' : passN < 2048 := by
    unfold bandHalfNat at hpass
    omega
  have h1 : fromErrNum passN ≤ 4 := by
    unfold fromErrNum
    rw [ceilDiv_le_iff (by unfold twoPiDenNat bandScaleNat errorScaleNat; norm_num)]
    unfold twoPiNumNat twoPiDenNat bandScaleNat errorScaleNat
    omega
  have h2 : fromPiNum passN ≤ 4 := by
    unfold fromPiNum
    have hdiv : (twoPiNumNat * passN) / (twoPiDenNat * bandScaleNat) ≤ 3 := by
      rw [Nat.div_le_iff_le_mul (by unfold twoPiDenNat bandScaleNat; norm_num)]
      unfold twoPiNumNat twoPiDenNat bandScaleNat
      omega
    omega
  unfold minimumSlope
  exact Nat.max_le.mpr ⟨Nat.max_le.mpr ⟨h1, h2⟩, by norm_num⟩

end Fir
