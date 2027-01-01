module

public import Fir.Certificate
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

private theorem norm_sub_one_sq_le_of_norm_arg {z : ℂ} {δ φ : ℝ}
    (hδ : 0 ≤ δ) (hnorm : |‖z‖ - 1| ≤ δ)
    (harg : |Complex.arg z| ≤ φ) :
    ‖z - 1‖ ^ 2 ≤ δ ^ 2 + (1 + δ) * φ ^ 2 := by
  let r : ℝ := ‖z‖
  let θ : ℝ := Complex.arg z
  have hr0 : 0 ≤ r := norm_nonneg z
  have hφ0 : 0 ≤ φ := le_trans (abs_nonneg θ) harg
  have hre : r * Real.cos θ = z.re := Complex.norm_mul_cos_arg z
  have him : r * Real.sin θ = z.im := Complex.norm_mul_sin_arg z
  have hnorm_sq : ‖z - 1‖ ^ 2 = (r * Real.cos θ - 1) ^ 2 + (r * Real.sin θ) ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im,
      sub_zero]
    rw [← hre, ← him]
    ring
  have hcos : 1 - θ ^ 2 / 2 ≤ Real.cos θ := Real.one_sub_sq_div_two_le_cos
  have hθ2 : θ ^ 2 ≤ φ ^ 2 := by
    have h := abs_le.mp harg
    nlinarith [h.1, h.2, hφ0, sq_nonneg (θ - φ), sq_nonneg (θ + φ)]
  have hr_le : r ≤ 1 + δ := by
    have h := (abs_le.mp hnorm).2
    linarith
  have hr_sub : (r - 1) ^ 2 ≤ δ ^ 2 := by
    have h : |r - 1| ≤ δ := by simpa [r] using hnorm
    simpa [sq_abs] using pow_le_pow_left₀ (abs_nonneg (r - 1)) h 2
  have hmain : (r * Real.cos θ - 1) ^ 2 + (r * Real.sin θ) ^ 2 =
      (r - 1) ^ 2 + 2 * r * (1 - Real.cos θ) := by
    have hs : Real.sin θ ^ 2 + Real.cos θ ^ 2 = 1 := Real.sin_sq_add_cos_sq θ
    nlinarith
  have hphase : 2 * r * (1 - Real.cos θ) ≤ (1 + δ) * φ ^ 2 := by
    have hc : 1 - Real.cos θ ≤ θ ^ 2 / 2 := by linarith
    have hstep : 2 * r * (1 - Real.cos θ) ≤ r * θ ^ 2 := by
      nlinarith [hr0, hc]
    have hθnn : 0 ≤ θ ^ 2 := sq_nonneg θ
    nlinarith [hstep, hr_le, hθ2, hθnn, hr0]
  linarith

/-- For a complex value, combining the magnitude ripple bound `δ` with a phase
    bound `φ = arg z` gives the sharper (phase-separated) gap bound
    `‖z-1‖ ≤ sqrt(δ² + (1+δ)φ²)`. -/
theorem norm_sub_one_le_of_norm_arg {z : ℂ} {δ φ : ℝ}
    (hδ : 0 ≤ δ) (hnorm : |‖z‖ - 1| ≤ δ)
    (harg : |Complex.arg z| ≤ φ) :
    ‖z - 1‖ ≤ Real.sqrt (δ ^ 2 + (1 + δ) * φ ^ 2) := by
  exact Real.le_sqrt_of_sq_le (norm_sub_one_sq_le_of_norm_arg hδ hnorm harg)

/-- One generalized passband row gets two complex-error bounds at once: the
    usual integrated-derivative bound `err`, and the phase-separated bound
    obtained by bounding `arg H` through the logarithmic phase slope
    `(1/slope)/(1-err)` on the covered interval. Works for every `u > 0`,
    including all `u > 1` asymmetric polyphase rows. -/
theorem row_pass_complex_tight {u K : ℕ} {b r d : ℤ} {ripple slope p : ℕ}
    {xs : List ℤ} {ω A δ err : ℝ}
    (hu : 0 < u) (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (hc : passOKG u K b r d ripple slope p xs = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ)
    (hw : |ω| ≤ A) :
    ‖H K (frac u p) (coeff xs) ω - 1‖ ≤
      min err (Real.sqrt (δ ^ 2 + (1 + δ) *
        (((1/(slope:ℝ))/(1-err)) * A) ^ 2)) := by
  have hpassAll : ∀ x : ℝ, |x| ≤ A →
      WithinPass K (frac u p) xs x δ slope err := fun x hx =>
    row_pass_general hu hr hs hδ ht hc hA he cover hx
  have facts := hc
  unfold passOKG at facts
  simp only [Bool.and_eq_true, decide_eq_true_eq] at facts
  have hdc : H K (frac u p) (coeff xs) 0 = 1 :=
    row_dc facts.1.1.1 facts.1.1.2 _
  let M : ℝ := (1/(slope:ℝ))/(1-err)
  have hMpos : 0 < M := by
    have hden : 0 < 1 - err := by linarith
    have hinv : 0 < 1/(slope:ℝ) := by positivity
    exact div_pos hinv hden
  let φfun : ℝ → ℝ := fun t =>
    (Complex.log (H K (frac u p) (coeff xs) t)).im
  let der : ℝ → ℝ := fun t =>
    (D K (frac u p) (coeff xs) t / H K (frac u p) (coeff xs) t).im
  have hmvt : ∀ {a b : ℝ}, a ≤ b → (∀ t ∈ Set.Icc a b, |t| ≤ A) →
      ‖φfun b - φfun a‖ ≤ M * (b - a) := by
    intro a b hab hsub
    have hf : ∀ t ∈ Set.Icc a b,
        HasDerivWithinAt φfun (der t) (Set.Icc a b) t := by
      intro t ht
      have hp_t := hpassAll t (hsub t ht)
      have hrepos : 0 < (H K (frac u p) (coeff xs) t).re := by
        have hle := Complex.abs_re_le_norm
          (H K (frac u p) (coeff xs) t - 1)
        have hre : (H K (frac u p) (coeff xs) t - 1).re =
            (H K (frac u p) (coeff xs) t).re - 1 := by simp
        have hlow := (abs_le.mp hle).1
        have hgap := hp_t.1
        linarith
      have hmem : H K (frac u p) (coeff xs) t ∈ Complex.slitPlane :=
        Complex.mem_slitPlane_iff.mpr (Or.inl hrepos)
      have hlog := (response_deriv K (frac u p) (coeff xs) t).clog_real hmem
      have him := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
      simpa [φfun, der, Function.comp_def, Complex.imCLM_apply] using
        him.hasDerivWithinAt
    have hbound : ∀ t ∈ Set.Icc a b, ‖der t‖ ≤ M := by
      intro t ht
      have hp_t := hpassAll t (hsub t ht)
      unfold WithinPass at hp_t
      simp only at hp_t
      have hbd : |der t| ≤ M := by
        simpa [der, M] using hp_t.2.2.2.2
      simpa [Real.norm_eq_abs] using hbd
    have h := (convex_Icc a b).norm_image_sub_le_of_norm_hasDerivWithin_le
      hf hbound ⟨le_rfl, hab⟩ ⟨hab, le_rfl⟩
    simpa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hab)] using h
  have hphi0 : φfun 0 = 0 := by
    simp [φfun, hdc, Complex.log_one]
  have hphiω : φfun ω = Complex.arg (H K (frac u p) (coeff xs) ω) := by
    simp [φfun, Complex.log_im]
  have harg : |Complex.arg (H K (frac u p) (coeff xs) ω)| ≤ M * A := by
    rcases le_total 0 ω with hω0 | hω0
    · have hωA : ω ≤ A := by simpa [abs_of_nonneg hω0] using hw
      have hsub : ∀ t ∈ Set.Icc (0:ℝ) ω, |t| ≤ A := by
        intro t ht
        rw [abs_of_nonneg ht.1]
        exact ht.2.trans hωA
      have hm := hmvt (a := 0) (b := ω) hω0 hsub
      have hM0 : 0 ≤ M := le_of_lt hMpos
      calc
        |Complex.arg (H K (frac u p) (coeff xs) ω)|
            = ‖φfun ω - φfun 0‖ := by
              rw [hphiω, hphi0]
              simp [Real.norm_eq_abs]
        _ ≤ M * ω := by simpa using hm
        _ ≤ M * A := mul_le_mul_of_nonneg_left hωA hM0
    · have hωA : -ω ≤ A := by
        have hωabs : |ω| = -ω := abs_of_nonpos hω0
        simpa [hωabs] using hw
      have hsub : ∀ t ∈ Set.Icc ω (0:ℝ), |t| ≤ A := by
        intro t ht
        rw [abs_of_nonpos ht.2]
        have h1 : -t ≤ -ω := by linarith [ht.1]
        linarith
      have hm := hmvt (a := ω) (b := 0) hω0 hsub
      have hM0 : 0 ≤ M := le_of_lt hMpos
      calc
        |Complex.arg (H K (frac u p) (coeff xs) ω)|
            = ‖φfun 0 - φfun ω‖ := by
              rw [hphiω, hphi0]
              rw [Real.norm_eq_abs]
              simp [abs_neg]
        _ ≤ M * (0 - ω) := hm
        _ = M * (-ω) := by ring
        _ ≤ M * A := mul_le_mul_of_nonneg_left hωA hM0
  have hφnonneg : 0 ≤ M * A :=
    mul_nonneg (le_of_lt hMpos) (le_trans (abs_nonneg ω) hw)
  have hgeo := norm_sub_one_le_of_norm_arg
    (z := H K (frac u p) (coeff xs) ω) (δ := δ) (φ := M * A)
    hδ (hpassAll ω hw).2.1 harg
  exact le_min (hpassAll ω hw).1 hgeo

/-- Whole passband certificate, including all `u` polyphase rows (`u > 0`,
    asymmetric allowed), with the phase-separated complex bound in addition to
    the existing `WithinPass` bound. -/
theorem certificate_pass_rows_tight {u K : ℕ} {b r d : ℤ} {ripple slope : ℕ}
    {rows : List (List ℤ)} {A δ err : ℝ}
    (hu : 0 < u) (hr : 0 < (ripple : ℝ)) (hs : 0 < (slope : ℝ))
    (hδ : 0 ≤ δ) (ht : 1 ≤ (ripple : ℝ)*(2*δ-δ^2))
    (_hrows : rows.length = u)
    (hok : ∀ p < u, passOKG u K b r d ripple slope p (rowAt rows p) = true)
    (hA : A ≤ (slope:ℝ)*err) (he : err < 1)
    (cover : ∀ x : ℝ, |x| ≤ A →
      ∃ θ, (d:ℝ)*Real.cos x = (b:ℝ) + (r:ℝ)*Real.cos θ) :
    ∀ p < u, ∀ ω : ℝ, |ω| ≤ A →
      WithinPass K (frac u p) (rowAt rows p) ω δ slope err ∧
        ‖H K (frac u p) (coeff (rowAt rows p)) ω - 1‖ ≤
          min err (Real.sqrt (δ ^ 2 + (1 + δ) *
            (((1/(slope:ℝ))/(1-err)) * A) ^ 2)) := by
  intro p hp ω hw
  refine ⟨certificate_pass_rows hu hr hs hδ ht _hrows hok hA he cover p hp ω hw, ?_⟩
  exact row_pass_complex_tight hu hr hs hδ ht (hok p hp) hA he cover hw

end Fir
