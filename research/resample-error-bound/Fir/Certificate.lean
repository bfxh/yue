module

public import Fir.Bands
public import Mathlib.Analysis.Real.Pi.Bounds

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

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