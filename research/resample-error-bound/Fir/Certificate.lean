module

public import Fir.Bands
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Pow

@[expose] public section

noncomputable section
open Real Finset
open scoped ComplexConjugate
namespace Fir

/-- A row is symmetric about its integer centre `K`: coefficients at opposite
    taps around `K` agree. Used to replace the complex-error bound by the ripple
    bound for `up = 1` halfband rows. -/
def SymmetricRow (K : ℕ) (xs : List ℤ) : Prop :=
  ∀ j ≤ 2*K, coeff xs j = coeff xs (2*K - j)

/-- Generalized passband integer test: `d*cos x = b + r*cos θ` with arbitrary
    integers `b,r,d`, plus the exact integer DC anchor. Mirrors
    `crates/yue-resample/src/cert.rs::pass_ok_g`. -/
def passOKG (u K : ℕ) (b r d : ℤ) (ripple slope : ℕ) (p : ℕ)
    (xs : List ℤ) : Bool :=
  let h : ℤ := 1073741824
  decide (xs.length = 2*K+1 ∧ xs.sum = h) &&
    powerOK b r d (h*h) (h*h) ripple xs &&
    powerOK b r d 0 ((u*h)*(u*h)) ((slope:ℤ)*slope)
      (weighted u (-((u:ℤ)*K)-p) xs)

/-- Generalized stopband integer test: after `d*cos x = b + r*cos θ`,
    `q^2 |series|^2 ≤ h^2` gives continuous amplitude bound `1/q`. -/
def stopOKG (b r d : ℤ) (q : ℕ) (xs : List ℤ) : Bool :=
  let h : ℤ := 1073741824
  powerOK b r d 0 (h*h) ((q:ℤ)*q) xs

private theorem ripple_square_g {x δ r : ℝ} (hx : 0 ≤ x) (hδ : 0 ≤ δ)
    (hr : 0 < r) (ht : 1 ≤ r * (2*δ-δ^2)) (he : r * |x^2-1| ≤ 1) :
    |x-1| ≤ δ := by
  have h := abs_le.mp (le_of_mul_le_mul_left (he.trans ht) hr)
  rw [abs_le]
  constructor
  · by_contra! hlt
    have ht0 : 0 < 1-δ-x := by linarith
    have ht1 : 0 < 1-δ+x := by linarith
    nlinarith [mul_pos ht0 ht1, h.1]
  · have hs : x ≤ 1+δ := le_of_sq_le_sq (by nlinarith [h.2]) (by positivity)
    linarith

/-- Validity of `passOKG` on the whole cosine interval
    `d*cos x = b + r*cos θ`, `θ ∈ ℝ`. -/
theorem pass_power_general {u K : ℕ} {b r d : ℤ} {ripple slope p : ℕ}
    {xs : List ℤ} (hu : 0 < u)
    (hc : passOKG u K b r d ripple slope p xs = true) {ω θ : ℝ}
    (hh : (d:ℝ) * Real.cos ω = (b:ℝ) + (r:ℝ) * Real.cos θ) :
    (ripple:ℝ)*|‖H K (frac u p) (coeff xs) ω‖^2 - 1| ≤ 1 ∧
    (slope:ℝ)*‖D K (frac u p) (coeff xs) ω‖ ≤ 1 := by
  unfold passOKG at hc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hc
  obtain ⟨⟨⟨hl,_⟩,hx⟩,hy⟩ := hc
  have x := power_sound hx hh
  have y := power_sound hy hh
  rw [row_norm hl, row_derivative hl hu]
  push_cast at x y
  constructor
  · rw [div_pow, div_sub_one (by norm_num : (1073741824:ℝ)^2 ≠ 0), abs_div,
      abs_of_pos (by norm_num : (0:ℝ) < 1073741824^2), ← mul_div_assoc,
      div_le_iff₀ (by norm_num : (0:ℝ) < 1073741824^2)]
    norm_num at x ⊢; exact x
  · rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < (u:ℝ)*1073741824), one_mul]
    rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at y
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    nlinarith only [y]

/-- Continuous passband certificate for one generalized row. -/
theorem row_pass_general {u K : ℕ} {b r d : ℤ} {ripple slope p : ℕ}
    {xs : List ℤ} {ω A δ err : ℝ}
    (hu : 0 < u) (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (hc : passOKG u K b r d ripple slope p xs = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ)
    (hw : |ω| ≤ A) : WithinPass K (frac u p) xs ω δ slope err := by
  let f := H K (frac u p) (coeff xs)
  let g := D K (frac u p) (coeff xs)
  let I := Set.Icc (-A) A
  have hwin : ω ∈ I := abs_le.mp hw
  have hzero : (0:ℝ) ∈ I := abs_le.mp (by rw [abs_zero]; exact (abs_nonneg _).trans hw)
  have hg (x : ℝ) (hx : x ∈ I) : ‖g x‖ ≤ 1/(slope:ℝ) := by
    obtain ⟨θ, hθ⟩ := cover x (abs_le.mpr hx)
    rw [le_div_iff₀ hs, mul_comm]
    exact (pass_power_general hu hc hθ).2
  have hf (x : ℝ) (_ : x ∈ I) : HasDerivWithinAt f (g x) I x :=
    (response_deriv _ _ _ _).hasDerivWithinAt
  have diff := (convex_Icc (-A) A).norm_image_sub_le_of_norm_hasDerivWithin_le hf hg hzero hwin
  have facts := hc
  unfold passOKG at facts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at facts
  have dc : f 0 = 1 := row_dc facts.1.1.1 facts.1.1.2 _
  rw [dc, sub_zero, Real.norm_eq_abs] at diff
  have gap : ‖f ω - 1‖ ≤ err := by
    apply diff.trans
    rw [one_div, inv_mul_le_iff₀ hs]
    exact hw.trans hA
  obtain ⟨θ, hθ⟩ := cover ω hw
  have mag := ripple_square_g (norm_nonneg _) hδ hr ht (pass_power_general hu hc hθ).1
  have hlog := phase_slope gap he
  exact ⟨gap, mag, hg _ hwin, hlog.1, hlog.2.trans
    (div_le_div_of_nonneg_right (hg _ hwin) (sub_pos.mpr he).le)⟩

private theorem conj_cis (t : ℝ) : conj (cis t) = cis (-t) := by
  unfold cis
  rw [← Complex.exp_conj]
  congr 1
  rw [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

/-- A row symmetric about its centre has a purely real centred frequency
    response. This is the analytic bridge from `passOKG` ripple bounds to the
    complex error bound `‖H - 1‖ ≤ δ`. -/
theorem row_symmetric_real {K : ℕ} {xs : List ℤ}
    (hsym : SymmetricRow K xs) (ω : ℝ) :
    H K 0 (coeff xs) ω = ((H K 0 (coeff xs) ω).re : ℂ) := by
  have hterm : ∀ j ≤ 2*K,
      conj (term K 0 (coeff xs) ω j) =
        term K 0 (coeff xs) ω (2*K - j) := by
    intro j hj
    unfold term
    rw [map_mul, Complex.conj_ofReal, hsym j hj]
    rw [conj_cis]
    have hoff : ω * offset K 0 (2*K - j) = -(ω * offset K 0 j) := by
      unfold offset
      have hjcast : ((2*K - j : ℕ) : ℝ) = 2*(K:ℝ) - (j:ℝ) := by
        rw [Nat.cast_sub hj]
        push_cast
        ring
      rw [hjcast]
      ring
    rw [hoff]
  have hconj : conj (H K 0 (coeff xs) ω) = H K 0 (coeff xs) ω := by
    unfold H
    rw [map_sum]
    calc
      (∑ j ∈ taps K, conj (term K 0 (coeff xs) ω j))
          = ∑ j ∈ taps K, term K 0 (coeff xs) ω (2*K - j) := by
            apply Finset.sum_congr rfl
            intro j hj
            exact hterm j (by have := Finset.mem_range.mp hj; omega)
      _ = ∑ j ∈ taps K, term K 0 (coeff xs) ω j := by
            change ∑ j ∈ range (2*K+1), term K 0 (coeff xs) ω (2*K - j) =
              ∑ j ∈ range (2*K+1), term K 0 (coeff xs) ω j
            have hrefl := Finset.sum_range_reflect
              (fun j => term K 0 (coeff xs) ω j) (2*K+1)
            have hsub : 2*K+1-1 = 2*K := by omega
            rwa [hsub] at hrefl
  have him : (H K 0 (coeff xs) ω).im = 0 := Complex.conj_eq_iff_im.mp hconj
  apply Complex.ext
  · simp
  · simp [him]

/-- For a symmetric row, positivity from the DC-anchored complex gap upgrades
    the norm-ripple bound `|‖H‖ - 1| ≤ δ` to the full complex bound `‖H - 1‖ ≤ δ`. -/
theorem symmetric_complex_bound {K : ℕ} {xs : List ℤ} {δ slope err ω : ℝ}
    (hsym : SymmetricRow K xs)
    (hpass : WithinPass K 0 xs ω δ slope err) (he : err < 1) :
    ‖H K 0 (coeff xs) ω - 1‖ ≤ δ := by
  let z := H K 0 (coeff xs) ω
  have hw : ‖z - 1‖ ≤ err ∧ |‖z‖ - 1| ≤ δ := by
    unfold WithinPass at hpass
    simp only at hpass
    exact ⟨hpass.1, hpass.2.1⟩
  have hreal : z = (z.re : ℂ) := row_symmetric_real hsym ω
  have h1 : ‖z - 1‖ = |z.re - 1| := by
    have hz : z - 1 = ((z.re - 1 : ℝ) : ℂ) := by
      conv_lhs => rw [hreal]
      simp
    rw [hz, Complex.norm_real, Real.norm_eq_abs]
  have herr_abs : |z.re - 1| ≤ err := by
    rw [← h1]
    exact hw.1
  have hpos : 0 < z.re := by
    have := abs_le.mp herr_abs
    linarith
  have hnorm : ‖z‖ = z.re := by
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hpos]
    simp
  calc
    ‖z - 1‖ = |z.re - 1| := h1
    _ = |‖z‖ - 1| := by rw [hnorm]
    _ ≤ δ := hw.2

private theorem ripple_gap_of_power {K : ℕ} {xs : List ℤ}
    {b r d : ℤ} {ripple : ℕ}
    (hlen : xs.length = 2*K+1)
    (hripple : powerOK b r d
      ((1073741824:ℤ)*(1073741824:ℤ)) ((1073741824:ℤ)*(1073741824:ℤ))
      (ripple:ℤ) xs = true)
    {ω θ : ℝ}
    (hh : (d:ℝ)*Real.cos ω = (b:ℝ) + (r:ℝ)*Real.cos θ) :
    (ripple:ℝ) * |‖H K 0 (coeff xs) ω‖^2 - 1| ≤ 1 := by
  have hp := power_sound
    (targetP := (1073741824:ℤ)*(1073741824:ℤ))
    (tol := (1073741824:ℤ)*(1073741824:ℤ))
    (den := (ripple:ℤ)) hripple hh
  rw [row_norm hlen]
  push_cast at hp
  have hS2 : (0:ℝ) < (1073741824:ℝ)^2 := by norm_num
  have heq : (‖series ω xs‖ / (1073741824:ℝ))^2 - 1 =
      (‖series ω xs‖^2 - (1073741824:ℝ)^2) / (1073741824:ℝ)^2 := by
    field_simp
  rw [heq, abs_div, abs_of_pos hS2, ← mul_div_assoc, div_le_iff₀ hS2]
  norm_num at hp ⊢
  exact hp

private theorem pos_of_continuous_sq_pos {f : ℝ → ℝ} {A ω : ℝ}
    (hf : Continuous f) (hzero : f 0 = 1) (hw : |ω| ≤ A)
    (hsq : ∀ x, |x| ≤ A → 0 < f x ^ 2) : 0 < f ω := by
  have hne : f ω ≠ 0 := by
    intro h
    have hpos := hsq ω hw
    rw [h] at hpos
    norm_num at hpos
  rcases lt_trichotomy (f ω) 0 with hneg | hmid | hpos
  · rcases le_total 0 ω with hω0 | hω0
    · have hmem : (0:ℝ) ∈ Set.Icc (f ω) (f 0) := ⟨le_of_lt hneg, by rw [hzero]; norm_num⟩
      have himg := intermediate_value_Icc' hω0 hf.continuousOn hmem
      rcases himg with ⟨x, hx, hfx⟩
      have hxabs : |x| ≤ A := by
        rw [abs_of_nonneg hx.1]
        exact hx.2.trans (by simpa [abs_of_nonneg hω0] using hw)
      have hxpos := hsq x hxabs
      rw [hfx] at hxpos
      norm_num at hxpos
    · have hmem : (0:ℝ) ∈ Set.Icc (f ω) (f 0) := ⟨le_of_lt hneg, by rw [hzero]; norm_num⟩
      have himg := intermediate_value_Icc hω0 hf.continuousOn hmem
      rcases himg with ⟨x, hx, hfx⟩
      have hxabs : |x| ≤ A := by
        rw [abs_of_nonpos (hx.2)]
        have h1 : -x ≤ -ω := by linarith [hx.1]
        have h2 : |ω| = -ω := abs_of_nonpos hω0
        linarith
      have hxpos := hsq x hxabs
      rw [hfx] at hxpos
      norm_num at hxpos
  · exact (hne hmid).elim
  · exact hpos

/-- Symmetric-row complex error from the ripple power test alone, with no
    derivative/slope certificate: once the real response is proved positive on
    the covered interval (via continuity from `H(0)=1` and the strict lower
    bound `1 - 1/ripple > 0`), the norm ripple bound upgrades to the full
    complex bound `‖H-1‖ ≤ δ`. -/
theorem symmetric_complex_bound_of_ripple {K : ℕ} {xs : List ℤ}
    {b r d : ℤ} {ripple : ℕ} {A δ : ℝ}
    (hsym : SymmetricRow K xs)
    (hlen : xs.length = 2*K+1) (hdc : xs.sum = 1073741824)
    (hr : 1 < (ripple : ℝ)) (hδ : 0 ≤ δ)
    (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (hripple : powerOK b r d
      ((1073741824:ℤ)*(1073741824:ℤ)) ((1073741824:ℤ)*(1073741824:ℤ))
      (ripple:ℤ) xs = true)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ)
    {ω : ℝ} (hw : |ω| ≤ A) :
    ‖H K 0 (coeff xs) ω - 1‖ ≤ δ := by
  let f : ℝ → ℝ := fun x => (H K 0 (coeff xs) x).re
  have hcontH : Continuous (fun x => H K 0 (coeff xs) x) := by
    have hdiff : Differentiable ℝ (fun x => H K 0 (coeff xs) x) := by
      intro x
      exact (response_deriv K 0 (coeff xs) x).differentiableAt
    exact hdiff.continuous
  have hcont : Continuous f := Complex.continuous_re.comp hcontH
  have hf0 : f 0 = 1 := by
    unfold f
    rw [row_dc hlen hdc 0]
    norm_num
  have hsq : ∀ x, |x| ≤ A → 0 < f x ^ 2 := by
    intro x hx
    obtain ⟨θ, hθ⟩ := cover x hx
    have hgap := ripple_gap_of_power (K := K) (xs := xs) (b := b) (r := r)
      (d := d) (ripple := ripple) hlen hripple hθ
    have hrpos : (0:ℝ) < (ripple:ℝ) := by linarith
    have habs : |‖H K 0 (coeff xs) x‖^2 - 1| ≤ 1/(ripple:ℝ) := by
      rw [le_div_iff₀ hrpos, mul_comm]
      exact hgap
    have hlow := (abs_le.mp habs).1
    have hreal := row_symmetric_real hsym x
    have hnorm : ‖H K 0 (coeff xs) x‖^2 = f x ^ 2 := by
      unfold f
      rw [hreal]
      simp [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    have hone : (0:ℝ) < 1 - 1/(ripple:ℝ) := by
      have hrlt : 1/(ripple:ℝ) < 1 := by
        rw [div_lt_one hrpos]
        exact hr
      linarith
    rw [hnorm] at hlow
    linarith
  have hfω : 0 < f ω := pos_of_continuous_sq_pos hcont hf0 hw hsq
  have hrealω := row_symmetric_real hsym ω
  have hnormω : ‖H K 0 (coeff xs) ω‖ = f ω := by
    rw [hrealω, Complex.norm_real, Real.norm_eq_abs]
    change |(H K 0 (coeff xs) ω).re| = (H K 0 (coeff xs) ω).re
    exact abs_of_pos hfω
  obtain ⟨θ, hθ⟩ := cover ω hw
  have hgapω := ripple_gap_of_power (K := K) (xs := xs) (b := b) (r := r)
    (d := d) (ripple := ripple) hlen hripple hθ
  have hmag := ripple_square_g (x := ‖H K 0 (coeff xs) ω‖)
    (δ := δ) (r := (ripple:ℝ)) (norm_nonneg _) hδ (by linarith) ht hgapω
  have hsub : H K 0 (coeff xs) ω - 1 = ((f ω - 1 : ℝ) : ℂ) := by
    unfold f
    conv_lhs => rw [hrealω]
    push_cast
    ring
  calc
    ‖H K 0 (coeff xs) ω - 1‖ = |f ω - 1| := by
      rw [hsub, Complex.norm_real, Real.norm_eq_abs]
    _ = |‖H K 0 (coeff xs) ω‖ - 1| := by rw [hnormω]
    _ ≤ δ := hmag

/-- Continuous passband certificate for a symmetric `up = 1` row: both the
    `WithinPass` record and the stronger real complex-error bound `‖H - 1‖ ≤ δ`
    follow from the same integer predicate `passOKG 1 K ... 0`. -/
theorem row_pass_symmetric {K : ℕ} {xs : List ℤ} {b r d : ℤ}
    {ripple slope : ℕ} {ω A δ err : ℝ}
    (hsym : SymmetricRow K xs)
    (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (hc : passOKG 1 K b r d ripple slope 0 xs = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ)
    (hw : |ω| ≤ A) :
    WithinPass K (frac 1 0) xs ω δ slope err ∧
      ‖H K (frac 1 0) (coeff xs) ω - 1‖ ≤ δ := by
  have hpass := row_pass_general (u := 1) (K := K) (b := b) (r := r) (d := d)
    (ripple := ripple) (slope := slope) (p := 0) (xs := xs)
    (hu := by norm_num) (hr := hr) (hs := hs) (hδ := hδ) (ht := ht)
    (hc := hc) (hA := hA) (he := he) (cover := cover) (hw := hw)
  have hfrac : frac 1 0 = 0 := by unfold frac; norm_num
  have hpass0 : WithinPass K 0 xs ω δ slope err := by simpa [hfrac] using hpass
  refine ⟨hpass, ?_⟩
  have hsym0 : H K (frac 1 0) (coeff xs) ω = H K 0 (coeff xs) ω := by rw [hfrac]
  rw [hsym0]
  exact symmetric_complex_bound hsym hpass0 he

/-- All rows of a symmetric `up = 1` bank get the real complex-error bound
    `‖H - 1‖ ≤ δ` from the same `passOKG` predicate as the ripple certificate. -/
theorem certificate_pass_rows_symmetric {u K : ℕ} {b r d : ℤ}
    {ripple slope : ℕ} {rows : List (List ℤ)} {A δ err : ℝ}
    (hu : u = 1) (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (_hrows : rows.length = u)
    (hsym : SymmetricRow K (rowAt rows 0))
    (hok : ∀ p < u, passOKG u K b r d ripple slope p (rowAt rows p) = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ) :
    ∀ p < u, ∀ ω : ℝ, |ω| ≤ A →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope err ∧
      ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤ δ := by
  subst hu
  intro p hp ω hw
  have hp0 : p = 0 := by omega
  subst hp0
  exact row_pass_symmetric (K := K) (xs := rowAt rows 0) (b := b) (r := r) (d := d)
    (ripple := ripple) (slope := slope) (A := A) (δ := δ) (err := err)
    hsym hr hs hδ ht (hok 0 hp) hA he cover hw

/-- Continuous stopband certificate for one generalized row. -/
theorem row_stop_general {K : ℕ} {b r d : ℤ} {q : ℕ} {xs : List ℤ}
    {ω θ : ℝ} (hlen : xs.length = 2*K+1) (hq : 0 < q)
    (hc : stopOKG b r d q xs = true)
    (hh : (d:ℝ)*Real.cos ω = (b:ℝ) + (r:ℝ)*Real.cos θ) :
    ∀ a : ℝ, ‖H K a (coeff xs) ω‖ ≤ 1/(q:ℝ) := by
  intro a
  unfold stopOKG at hc
  have hp := power_sound (targetP := 0) (tol := (1073741824:ℤ)*(1073741824:ℤ))
    (den := (q:ℤ)*(q:ℤ)) hc hh
  push_cast at hp
  rw [sub_zero, abs_of_nonneg (sq_nonneg _)] at hp
  have hqpos : (0:ℝ) < (q:ℝ) := by exact_mod_cast hq
  rw [row_norm hlen a ω]
  apply le_of_sq_le_sq _ (by positivity : (0:ℝ) ≤ 1/(q:ℝ))
  rw [div_pow]
  have hpow : (1/(q:ℝ))^2 = 1/(q:ℝ)^2 := by ring
  rw [hpow]
  rw [div_le_div_iff₀ (by norm_num : (0:ℝ) < 1073741824^2) (by positivity : (0:ℝ) < (q:ℝ)^2)]
  norm_num at hp ⊢
  linarith [hp]

/-- Passband certificate over all `u` polyphase rows of one bank. -/
theorem certificate_pass_rows {u K : ℕ} {b r d : ℤ} {ripple slope : ℕ}
    {rows : List (List ℤ)} {A δ err : ℝ}
    (hu : 0 < u) (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u, passOKG u K b r d ripple slope p (rowAt rows p) = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ) :
    ∀ p < u, ∀ ω : ℝ, |ω| ≤ A →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope err := by
  intro p hp ω hw
  exact row_pass_general (hu := hu) (hr := hr) (hs := hs) (hδ := hδ) (ht := ht)
    (hc := hok p hp) (hA := hA) (he := he) (cover := cover) (hw := hw)

/-- Stopband certificate over all `u` polyphase rows of one bank. -/
theorem certificate_stop_rows {u K : ℕ} {b r d : ℤ} {q : ℕ}
    {rows : List (List ℤ)} {ω B : ℝ}
    (_hrows : rows.length = u)
    (hq : 0 < q)
    (hlen : ∀ p < u, (rowAt rows p).length = 2*K+1)
    (hok : ∀ p < u, stopOKG b r d q (rowAt rows p) = true)
    (cover : ∀ x : ℝ, B ≤ |x| → |x| ≤ π →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ)
    (hB : B ≤ |ω|) (hpi : |ω| ≤ π) :
    ∀ p < u, ∀ a : ℝ, ‖H K a (coeff (rowAt rows p)) ω‖ ≤ 1/(q:ℝ) := by
  intro p hp a
  obtain ⟨θ, hθ⟩ := cover ω hB hpi
  exact row_stop_general (hlen := hlen p hp) (hq := hq) (hc := hok p hp) hθ a

private theorem abs_cos_arg_g (x : ℝ) : Real.cos |x| = Real.cos x := by
  rcases le_total 0 x with hp|hn
  · rw [abs_of_nonneg hp]
  · rw [abs_of_nonpos hn, Real.cos_neg]

private theorem cos_box_g {x : ℝ} (lo : -1 ≤ x) (hi : x ≤ 1) :
    ∃ θ, Real.cos θ = x := by
  have h : x ∈ Set.range Real.cos := by rw [Real.range_cos]; exact ⟨lo,hi⟩
  exact h

/-- Cosine interval inclusion for generalized passband covering:
    if `1 - 2r/d ≤ c ≤ cos A`, then every `|x| ≤ A` has a real `θ` with
    `d cos x = (d-r) + r cos θ`. -/
theorem pass_cover_from_ratio {b r d : ℤ} {A c : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hb : b = d - r)
    (_hA0 : 0 ≤ A) (Api : A ≤ π)
    (hc : 1 - (2*(r:ℝ))/(d:ℝ) ≤ c) (hcos : c ≤ Real.cos A) :
    ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ := by
  intro x hx
  have hcosx : c ≤ Real.cos x := by
    have h1 : Real.cos A ≤ Real.cos |x| :=
      Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg x) Api hx
    rw [abs_cos_arg_g] at h1
    linarith
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have hbval : (b:ℝ) = (d:ℝ) - (r:ℝ) := by
    rw [hb]; push_cast; ring
  have hdx : (d:ℝ) - 2*(r:ℝ) ≤ (d:ℝ)*Real.cos x := by
    have hm := mul_le_mul_of_nonneg_left (hc.trans hcosx) hd0.le
    have he : (d:ℝ) * (1 - (2*(r:ℝ))/(d:ℝ)) = (d:ℝ) - 2*(r:ℝ) := by
      field_simp
    linarith
  have hlow : -1 ≤ ((d:ℝ)*Real.cos x - (b:ℝ))/(r:ℝ) := by
    rw [le_div_iff₀ hr0, hbval]
    linarith
  have hhi : ((d:ℝ)*Real.cos x - (b:ℝ))/(r:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hr0, hbval]
    have hcosle := Real.cos_le_one x
    have hm := mul_le_mul_of_nonneg_left hcosle hd0.le
    nlinarith
  obtain ⟨θ, hθ⟩ := cos_box_g hlow hhi
  have hmul : (r:ℝ) * Real.cos θ = (d:ℝ)*Real.cos x - (b:ℝ) := by
    rw [hθ]; field_simp [hr0.ne']
  exact ⟨θ, by linarith⟩

/-- Cosine interval inclusion for generalized stopband covering:
    if `cos B ≤ c ≤ 2r/d - 1`, then every `B ≤ |x| ≤ π` has a real `θ` with
    `d cos x = (r-d) + r cos θ`. -/
theorem stop_cover_from_ratio {b r d : ℤ} {B c : ℝ}
    (hd : 0 < d) (hr : 0 < r) (hb : b = r - d)
    (hB0 : 0 ≤ B) (_hBpi : B ≤ π)
    (hc : c ≤ (2*(r:ℝ))/(d:ℝ) - 1) (hcosB : Real.cos B ≤ c) :
    ∀ x : ℝ, B ≤ |x| → |x| ≤ π →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ := by
  intro x hxB hxpi
  have hcosx : Real.cos x ≤ Real.cos B := by
    have h1 : Real.cos |x| ≤ Real.cos B :=
      Real.cos_le_cos_of_nonneg_of_le_pi hB0 hxpi hxB
    rwa [abs_cos_arg_g] at h1
  have hd0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd
  have hr0 : (0:ℝ) < (r:ℝ) := by exact_mod_cast hr
  have hbval : (b:ℝ) = (r:ℝ) - (d:ℝ) := by
    rw [hb]; push_cast; ring
  have hcx : Real.cos x ≤ (2*(r:ℝ))/(d:ℝ) - 1 := hcosx.trans (hcosB.trans hc)
  have hlow : -1 ≤ ((d:ℝ)*Real.cos x - (b:ℝ))/(r:ℝ) := by
    rw [le_div_iff₀ hr0, hbval]
    have h := Real.neg_one_le_cos x
    nlinarith
  have hhi : ((d:ℝ)*Real.cos x - (b:ℝ))/(r:ℝ) ≤ 1 := by
    rw [div_le_iff₀ hr0, hbval]
    have hm := mul_le_mul_of_nonneg_left hcx hd0.le
    have he : (d:ℝ) * ((2*(r:ℝ))/(d:ℝ) - 1) = 2*(r:ℝ) - (d:ℝ) := by
      field_simp
    linarith
  obtain ⟨θ, hθ⟩ := cos_box_g hlow hhi
  have hmul : (r:ℝ) * Real.cos θ = (d:ℝ)*Real.cos x - (b:ℝ) := by
    rw [hθ]; field_simp [hr0.ne']
  exact ⟨θ, by linarith⟩

private theorem cos_le_one_sub_sq_add_fourth {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  let h : ℝ → ℝ := fun t => 1 - t^2/2 + t^4/24 - Real.cos t
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => 1 - s^2/2 + s^4/24) (-t + t^3/6) t := by
    intro t
    have h2 : HasDerivAt (fun s : ℝ => s^2) (2*t) t := by
      simpa using (hasDerivAt_pow 2 t)
    have h4 : HasDerivAt (fun s : ℝ => s^4) (4*t^3) t := by
      simpa using (hasDerivAt_pow 4 t)
    have hc : HasDerivAt (fun _ : ℝ => (1:ℝ)) 0 t := hasDerivAt_const t 1
    have h := (hc.sub (h2.div_const 2)).add (h4.div_const 24)
    convert h using 1
    ring
  have hderiv : ∀ t : ℝ, deriv h t = -t + t^3/6 + Real.sin t := by
    intro t
    have hcos : HasDerivAt Real.cos (-Real.sin t) t := Real.hasDerivAt_cos t
    have hh := (hpoly t).sub hcos
    have hd : HasDerivAt h (-t + t^3/6 + Real.sin t) t := by
      convert hh using 1
      ring
    exact hd.deriv
  have hmono : MonotoneOn h (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous h).continuousOn
    · intro t _
      exact (by fun_prop : DifferentiableAt ℝ h t).differentiableWithinAt
    · intro t ht
      have ht0 : 0 ≤ t := by
        have : t ∈ Set.Ici (0:ℝ) := interior_subset ht
        exact this
      rw [hderiv t]
      have hs := Real.sin_ge_sub_cube ht0
      linarith
  have h0 : h 0 = 0 := by simp [h]
  have hxmem : x ∈ Set.Ici (0:ℝ) := hx
  have h0mem : (0:ℝ) ∈ Set.Ici (0:ℝ) := le_refl 0
  have hle := hmono h0mem hxmem hx
  simp only [h0, h] at hle
  norm_num at hle ⊢
  linarith

private theorem sin_le_fifth {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  let g : ℝ → ℝ := fun t => t - t^3/6 + t^5/120 - Real.sin t
  have hpoly : ∀ t : ℝ,
      HasDerivAt (fun s : ℝ => s - s^3/6 + s^5/120) (1 - t^2/2 + t^4/24) t := by
    intro t
    have h1 : HasDerivAt (fun s : ℝ => s) 1 t := hasDerivAt_id t
    have h3 : HasDerivAt (fun s : ℝ => s^3) (3*t^2) t := by
      simpa using (hasDerivAt_pow 3 t)
    have h5 : HasDerivAt (fun s : ℝ => s^5) (5*t^4) t := by
      simpa using (hasDerivAt_pow 5 t)
    have h := (h1.sub (h3.div_const 6)).add (h5.div_const 120)
    convert h using 1
    ring
  have hderiv : ∀ t : ℝ, deriv g t = 1 - t^2/2 + t^4/24 - Real.cos t := by
    intro t
    have hsin : HasDerivAt Real.sin (Real.cos t) t := Real.hasDerivAt_sin t
    have hh := (hpoly t).sub hsin
    have hd : HasDerivAt g (1 - t^2/2 + t^4/24 - Real.cos t) t := hh
    exact hd.deriv
  have hmono : MonotoneOn g (Set.Ici (0:ℝ)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
    · exact (by fun_prop : Continuous g).continuousOn
    · intro t _
      exact (by fun_prop : DifferentiableAt ℝ g t).differentiableWithinAt
    · intro t ht
      have ht0 : t ∈ Set.Ici (0:ℝ) := interior_subset ht
      rw [hderiv t]
      have hc := cos_le_one_sub_sq_add_fourth ht0
      linarith
  have h0 : g 0 = 0 := by simp [g]
  have hxmem : x ∈ Set.Ici (0:ℝ) := hx
  have h0mem : (0:ℝ) ∈ Set.Ici (0:ℝ) := le_refl 0
  have hle := hmono h0mem hxmem hx
  simp only [h0, g] at hle
  linarith

private theorem mul_one_sub_sq_div_seven_mono {x y : ℝ} (hx0 : 0 ≤ x)
    (hxy : x ≤ y) (hy1 : y ≤ 1) :
    x * (1 - x^2/7) ≤ y * (1 - y^2/7) := by
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hy2 : y^2 ≤ 1 := by nlinarith
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hxy_le : x*y ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hy1 hx0
    nlinarith
  have hsum : y^2 + y*x + x^2 ≤ 3 := by nlinarith
  have hdiff : y * (1 - y^2/7) - x * (1 - x^2/7) =
      (y - x) * (1 - (y^2 + y*x + x^2)/7) := by ring
  have hnonneg : 0 ≤ (y - x) * (1 - (y^2 + y*x + x^2)/7) := by
    apply mul_nonneg (by linarith)
    nlinarith
  linarith

/-- Tight passband cosine lower bound for `0 ≤ f ≤ 1/4`:
    `cos(2πf) ≥ 1 - 2u(1-u/7)²`, `u = (355/113)² f²`.
    Uses the fifth-order upper bound `sin x ≤ x - x³/6 + x⁵/120` and
    `π < 355/113` (from `Real.pi_lt_d20`). Mirrors `cert.rs::pass_cover`. -/
theorem cos_lower_le_quarter_tight {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1/4) :
    1 - 2 * (((355/113 : ℝ)^2 * f^2) * (1 - ((355/113 : ℝ)^2 * f^2)/7)^2) ≤
      Real.cos (2*π*f) := by
  set c : ℝ := (355/113 : ℝ) with hc_def
  have hc0 : 0 ≤ c := by rw [hc_def]; positivity
  have hpi : π ≤ c := by
    rw [hc_def]
    have h := Real.pi_lt_d20
    norm_num at h ⊢
    linarith
  set x : ℝ := π*f with hx_def
  set y : ℝ := c*f with hy_def
  have hx0 : 0 ≤ x := by rw [hx_def]; positivity
  have hxy : x ≤ y := by
    rw [hx_def, hy_def]
    exact mul_le_mul_of_nonneg_right hpi h0
  have hy0 : 0 ≤ y := by rw [hy_def]; positivity
  have hy1 : y ≤ 1 := by
    rw [hy_def, hc_def]
    have hc : (355/113 : ℝ) ≤ 4 := by norm_num
    calc (355/113 : ℝ) * f ≤ 4 * (1/4) :=
          mul_le_mul hc h1 h0 (by norm_num)
      _ = 1 := by norm_num
  have hx1 : x ≤ 1 := hxy.trans hy1
  have hx2 : x^2 ≤ 1 := by nlinarith
  have hsin_x : Real.sin x ≤ x * (1 - x^2/7) := by
    have h5 := sin_le_fifth hx0
    have hdiff : x * (1 - x^2/7) - (x - x^3/6 + x^5/120) =
        x^3 * (1/42 - x^2/120) := by ring
    have hnonneg : 0 ≤ x^3 * (1/42 - x^2/120) := by
      apply mul_nonneg (pow_nonneg hx0 3)
      nlinarith
    linarith
  have hmono := mul_one_sub_sq_div_seven_mono hx0 hxy hy1
  have hy_factor_nonneg : 0 ≤ y * (1 - y^2/7) := by
    apply mul_nonneg hy0
    nlinarith
  have hsin_y : Real.sin x ≤ y * (1 - y^2/7) := hsin_x.trans hmono
  have hsin_nonneg : 0 ≤ Real.sin x := by
    apply Real.sin_nonneg_of_nonneg_of_le_pi hx0
    linarith [Real.pi_gt_three]
  have hsq : (Real.sin x)^2 ≤ (y * (1 - y^2/7))^2 :=
    pow_le_pow_left₀ hsin_nonneg hsin_y 2
  have hcos : Real.cos (2*π*f) = 1 - 2*(Real.sin x)^2 := by
    have h := Real.cos_two_mul_eq_one_sub (x := x)
    have harg : 2*x = 2*π*f := by rw [hx_def]; ring
    rw [harg] at h
    exact h
  have hleft : (((355/113 : ℝ)^2 * f^2) *
      (1 - ((355/113 : ℝ)^2 * f^2)/7)^2) = (y * (1 - y^2/7))^2 := by
    rw [hy_def, hc_def]
    ring
  rw [hcos, hleft]
  linarith

/-- For `0 ≤ f ≤ 1/4`, `cos(2πf) ≥ 1 - (3969/200) f²` (using `π < 63/20`). -/
theorem cos_lower_le_quarter {f : ℝ} (_h0 : 0 ≤ f) (_h1 : f ≤ 1/4) :
    1 - (3969/200) * f^2 ≤ Real.cos (2*π*f) := by
  have hpi := Real.pi_lt_d2
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi2 : 2 * π^2 ≤ 3969/200 := by nlinarith
  have hc := Real.one_sub_sq_div_two_le_cos (x := 2*π*f)
  have hf2 : 0 ≤ f^2 := sq_nonneg f
  have hcoef : 2 * π^2 * f^2 ≤ (3969/200) * f^2 :=
    mul_le_mul_of_nonneg_right hpi2 hf2
  nlinarith [hc, hcoef]

/-- For `1/4 ≤ f ≤ 1/2`, with `d = 1 - 2f`,
    `cos(2πf) ≥ -1 + (9/2) d² (1 - 1323 d² / 3200)²`. -/
theorem cos_lower_ge_quarter {f : ℝ} (h0 : 1/4 ≤ f) (h1 : f ≤ 1/2) :
    -1 + (9/2) * (1 - 2*f)^2 *
      (1 - (1323/3200)*(1 - 2*f)^2)^2 ≤ Real.cos (2*π*f) := by
  set d := 1 - 2*f with hd
  have hd0 : 0 ≤ d := by rw [hd]; linarith
  have hd1 : d ≤ 1/2 := by rw [hd]; linarith
  set x := π*d/2 with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hcube := Real.sin_ge_sub_cube hx0
  have hxlo : 3*d/2 ≤ x := by
    rw [hx]; nlinarith [Real.pi_gt_three, hd0]
  have hxhi : x ≤ (63/40)*d := by
    rw [hx]; nlinarith [Real.pi_lt_d2, hd0]
  have hx2 : x^2 ≤ (3969/1600)*d^2 := by
    calc x^2 ≤ ((63/40)*d)^2 := pow_le_pow_left₀ hx0 hxhi 2
      _ = (3969/1600)*d^2 := by ring
  have hfac : x^2/6 ≤ (1323/3200 : ℝ)*d^2 := by
    have hle : x^2/6 ≤ (1323/3200 : ℝ)*d^2 := by
      calc x^2/6 = (1/6) * x^2 := by ring
        _ ≤ (1/6) * ((3969/1600)*d^2) :=
          mul_le_mul_of_nonneg_left hx2 (by norm_num)
        _ = (1323/3200)*d^2 := by ring
    exact hle
  have htarget_nonneg : 0 ≤ 1 - (1323/3200 : ℝ)*d^2 := by
    have hd2 : d^2 ≤ 1/4 := by nlinarith [hd0, hd1]
    nlinarith
  have hfactor_ge : 1 - (1323/3200 : ℝ)*d^2 ≤ 1 - x^2/6 := by linarith
  have hmul1 : x * (1 - (1323/3200)*d^2) ≤ x * (1 - x^2/6) :=
    mul_le_mul_of_nonneg_left hfactor_ge hx0
  have hmul2 : (3*d/2) * (1 - (1323/3200)*d^2) ≤
      x * (1 - (1323/3200)*d^2) :=
    mul_le_mul_of_nonneg_right hxlo htarget_nonneg
  have hsin : (3*d/2) * (1 - (1323/3200)*d^2) ≤ Real.sin x := by
    have hcube' : x - x^3/6 ≤ Real.sin x := hcube
    have heq : x * (1 - x^2/6) = x - x^3/6 := by ring
    linarith
  have hsin_nonneg : 0 ≤ (3*d/2) * (1 - (1323/3200 : ℝ)*d^2) :=
    mul_nonneg (by positivity) htarget_nonneg
  have hsq : ((3*d/2) * (1 - (1323/3200)*d^2))^2 ≤ (Real.sin x)^2 :=
    pow_le_pow_left₀ hsin_nonneg hsin 2
  have hcosd : Real.cos (π*d) = 1 - 2*(Real.sin x)^2 := by
    have h := Real.cos_two_mul_eq_one_sub (x := x)
    have harg : 2*x = π*d := by rw [hx]; ring
    rw [harg] at h
    exact h
  have harg : 2*π*f = π - π*d := by rw [hd]; ring
  rw [harg, Real.cos_pi_sub, hcosd]
  nlinarith [hsq]

/-- For `0 ≤ f ≤ 1/4`, `cos(2πf) ≤ 1 - 18 f² (1 - 1323 f² / 800)²`. -/
theorem cos_upper_le_quarter {f : ℝ} (h0 : 0 ≤ f) (h1 : f ≤ 1/4) :
    Real.cos (2*π*f) ≤ 1 - 18 * f^2 * (1 - (1323/800)*f^2)^2 := by
  set x := π*f with hx
  have hx0 : 0 ≤ x := by rw [hx]; positivity
  have hcube := Real.sin_ge_sub_cube hx0
  have hxlo : 3*f ≤ x := by rw [hx]; nlinarith [Real.pi_gt_three, h0]
  have hxhi : x ≤ (63/20)*f := by rw [hx]; nlinarith [Real.pi_lt_d2, h0]
  have hx2 : x^2 ≤ (3969/400)*f^2 := by
    calc x^2 ≤ ((63/20)*f)^2 := pow_le_pow_left₀ hx0 hxhi 2
      _ = (3969/400)*f^2 := by ring
  have hfac : x^2/6 ≤ (1323/800 : ℝ)*f^2 := by
    have hle : x^2/6 ≤ (1323/800 : ℝ)*f^2 := by
      calc x^2/6 = (1/6) * x^2 := by ring
        _ ≤ (1/6) * ((3969/400)*f^2) :=
          mul_le_mul_of_nonneg_left hx2 (by norm_num)
        _ = (1323/800)*f^2 := by ring
    exact hle
  have htarget_nonneg : 0 ≤ 1 - (1323/800 : ℝ)*f^2 := by
    have hf2 : f^2 ≤ 1/16 := by nlinarith [h0, h1]
    nlinarith
  have hfactor_ge : 1 - (1323/800 : ℝ)*f^2 ≤ 1 - x^2/6 := by linarith
  have hmul1 : x * (1 - (1323/800)*f^2) ≤ x * (1 - x^2/6) :=
    mul_le_mul_of_nonneg_left hfactor_ge hx0
  have hmul2 : (3*f) * (1 - (1323/800)*f^2) ≤
      x * (1 - (1323/800)*f^2) :=
    mul_le_mul_of_nonneg_right hxlo htarget_nonneg
  have hsin : 3*f * (1 - (1323/800)*f^2) ≤ Real.sin x := by
    have hcube' : x - x^3/6 ≤ Real.sin x := hcube
    have heq : x * (1 - x^2/6) = x - x^3/6 := by ring
    linarith
  have hsin_nonneg : 0 ≤ 3*f * (1 - (1323/800 : ℝ)*f^2) :=
    mul_nonneg (by positivity) htarget_nonneg
  have hsq : (3*f * (1 - (1323/800)*f^2))^2 ≤ (Real.sin x)^2 :=
    pow_le_pow_left₀ hsin_nonneg hsin 2
  have hcos : Real.cos (2*π*f) = 1 - 2*(Real.sin x)^2 := by
    have h := Real.cos_two_mul_eq_one_sub (x := x)
    have harg : 2*x = 2*π*f := by rw [hx]; ring
    rw [harg] at h
    exact h
  rw [hcos]
  nlinarith [hsq]

/-- For `1/4 ≤ f ≤ 1/2`, with `d = 1 - 2f`,
    `cos(2πf) ≤ -1 + (3969/800) d²`. -/
theorem cos_upper_ge_quarter {f : ℝ} (_h0 : 1/4 ≤ f) (_h1 : f ≤ 1/2) :
    Real.cos (2*π*f) ≤ -1 + (3969/800)*(1 - 2*f)^2 := by
  set d := 1 - 2*f with hd
  have harg : 2*π*f = π - π*d := by rw [hd]; ring
  rw [harg, Real.cos_pi_sub]
  have hc := Real.one_sub_sq_div_two_le_cos (x := π*d)
  have hpi := Real.pi_lt_d2
  have hpi_pos : 0 < π := Real.pi_pos
  have hpi2 : π^2/2 ≤ 3969/800 := by nlinarith
  have hd2 : 0 ≤ d^2 := sq_nonneg d
  have hcoef : π^2/2 * d^2 ≤ (3969/800)*d^2 :=
    mul_le_mul_of_nonneg_right hpi2 hd2
  nlinarith [hc, hcoef]

end Fir