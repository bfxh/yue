module

public import Fir.WindowError

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Computed twice-cutoff from the two Rust branches. -/
def betaF (fl : ℝ → ℝ) (u d : ℕ) : ℝ :=
  fl (2 * (if u ≥ d then 1/2 else fl (fl (1/2 * u) / d)))

private theorem beta_round {fl : ℝ → ℝ} (hf : Arithmetic fl) {u d : ℕ}
    (hu : u ≤ 2048) (hd : 0 < d) : |betaF fl u d - beta u d| ≤ 3*fpE := by
  have e : fpE = 1/17592186044416 := rfl
  have dd : 0 < (d:ℝ) := by positivity
  unfold betaF beta
  split
  · rename_i h
    rw [min_eq_left ((one_le_div dd).mpr (by exact_mod_cast h)), show (2:ℝ)*(1/2)=1 by norm_num]
    linarith [hf.rounded 1 (by norm_num)]
  · rename_i h
    have h1 : (u:ℝ)/d ≤ 1 := (div_le_one dd).mpr (by exact_mod_cast (le_of_not_ge h))
    have h2 : fl (1/2*u) = 1/2*u := by
      have hh := hf.halves u (by simpa using hu)
      rw [show (1:ℝ)/2*u = u/2 by ring]; simpa using hh
    rw [h2, min_eq_right h1, show (1:ℝ)/2*u/d = (u/d : ℝ)/2 by ring]
    have h0 : 0 ≤ (u:ℝ)/d := by positivity
    have h3 := hf.rounded ((u:ℝ)/d/2) (abs_le.mpr ⟨by linarith, by linarith⟩)
    have h4 := hf.rounded (2*fl ((u:ℝ)/d/2)) (by
      rw [abs_le] at h3 ⊢; constructor <;> linarith)
    rw [abs_le] at h3 h4 ⊢; constructor <;> linarith

/-- A noncentral argument is separated from zero by a rational lattice step.
    This uses both the u32 denominator and the 2048-phase limit. -/
theorem argument_gap {K u d p j : ℕ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hne : offset K (frac u p) j ≠ 0) :
    let z := beta u d * offset K (frac u p) j
    1/4294967295 ≤ |z| ∧ beta u d ≤ 2048 * |z| := by
  have hu0 : 0 < u := Nat.zero_lt_of_lt hp
  have hu1 : (u:ℝ) ≤ 2048 := by exact_mod_cast hu
  have hu2 : 0 < (u:ℝ) := by positivity
  have hd1 : (d:ℝ) ≤ 4294967295 := by exact_mod_cast hdx
  let x := offset K (frac u p) j
  let m := ((j:ℤ)-K)*u-p
  have hm : x*u = (m:ℝ) := by unfold x offset frac m; push_cast; field_simp
  have hm0 : m ≠ 0 := by
    intro h; have hz : x * u ≠ 0 := mul_ne_zero hne hu2.ne'
    exact hz (by rw [hm,h,Int.cast_zero])
  have hmx : 1 ≤ |x| * (u:ℝ) := by
    rw [← abs_of_pos hu2, ← abs_mul, hm]
    have hpz : 0 < |m| := abs_pos.mpr hm0
    exact_mod_cast (show 1 ≤ |m| by omega)
  have hx : 1 ≤ 2048*|x| := by nlinarith [abs_nonneg x]
  have hb := (beta_mem u d).1
  change 1/4294967295 ≤ |beta u d*x| ∧ beta u d ≤ 2048 * |beta u d*x|
  rw [abs_mul, abs_of_nonneg hb]
  refine ⟨?_, by nlinarith [mul_le_mul_of_nonneg_left hx hb]⟩
  unfold beta
  rcases le_total 1 ((u:ℝ)/d) with h|h
  · rw [min_eq_left h]; linarith
  · rw [min_eq_right h, div_mul_eq_mul_div, le_div_iff₀ (by positivity : 0 < (d:ℝ))]
    linarith

private theorem argument_zero {fl : ℝ → ℝ} (hf : Arithmetic fl) {K u p j : ℕ}
    (hp : p < u) (hx : offset K (frac u p) j = 0) : xF fl K u p j = 0 := by
  have he : (j:ℝ)-K = frac u p := sub_eq_zero.mp hx
  have h0 := (frac_mem hp).1
  have h1 := (frac_mem hp).2
  have h2 : K ≤ j := by exact_mod_cast (show (K:ℝ) ≤ j by linarith)
  have h3 : j < K+1 := by exact_mod_cast (show (j:ℝ) < K+1 by linarith)
  have hK : j = K := by omega
  have ha : (p:ℝ)/u = 0 := by rw [← show (j:ℝ)-K = p/u from he, hK, sub_self]
  rw [xF, ha, fl_zero hf, hK, sub_self, sub_zero, fl_zero hf]

private theorem sinc_quotient {fl : ℝ → ℝ} (hf : Arithmetic fl) {z y : ℝ}
    (hgap : 1/4294967295 ≤ |z|) (hy : |y| ≤ 130) (he : |y-z| ≤ 393*fpE) :
    |sincF fl y| ≤ 3 ∧ |sincF fl y - Real.sinc (π*z)| ≤ fpE + 3400*fpE/|z| := by
  have e : fpE = 1/17592186044416 := rfl
  have h0 : 0 < |z| := by linarith
  have hne := abs_pos.mp h0
  have hπ := hf.rounded π (by rw [abs_of_pos Real.pi_pos]; linarith [pi_coarse])
  have hp : |fl π| ≤ 18/5 := by
    linarith [abs_sub_abs_le_abs_sub (fl π) π, abs_of_pos Real.pi_pos, pi_coarse]
  let D := fl (fl π * y)
  have hd : |D-fl π*y| ≤ fpE := hf.rounded _ (by
    rw [abs_mul]; linarith [mul_le_mul hp hy (abs_nonneg _) (by norm_num)])
  have harg : |π*y-π*z| ≤ 1376*fpE := by
    rw [← mul_sub, abs_mul, abs_of_pos Real.pi_pos]
    linarith [mul_le_mul pi_coarse he (abs_nonneg _) (by norm_num)]
  have hpz : |fl π*y - π*y| ≤ fpE*130 := by
    rw [← sub_mul, abs_mul]; exact mul_le_mul hπ hy (abs_nonneg _) (by rw [e]; norm_num)
  have hd1 : |D-π*z| ≤ 1507*fpE := by
    linarith [abs_sub_le D (fl π*y) (π*z), abs_sub_le (fl π*y) (π*y) (π*z)]
  have hdz : |z| ≤ |D| := by
    have hs := abs_sub_abs_le_abs_sub (π*z) D
    rw [abs_mul, abs_of_pos Real.pi_pos, abs_sub_comm (π*z)] at hs
    linarith [mul_le_mul_of_nonneg_right Real.two_le_pi h0.le]
  have hd0 := lt_of_lt_of_le h0 hdz
  have hn : |sinPiF fl y - Real.sin (π*z)| ≤ 1466*fpE := by
    exact (abs_sub_le _ (Real.sin (π*y)) _).trans ((add_le_add
      (sinPiF_error hf (by linarith)) ((Real.abs_sin_sub_sin_le _ _).trans harg)).trans (by linarith))
  let a := Real.sinc (π*z)
  have ha : |a| ≤ 1 := Real.abs_sinc_le_one _
  have has : a*(π*z) = Real.sin (π*z) := by
    have h := mul_ne_zero Real.pi_ne_zero hne
    unfold a; rw [Real.sinc_of_ne_zero h, div_mul_cancel₀ _ h]
  let b := sinPiF fl y / D
  have hb : |b - a| ≤ 3400*fpE/|z| := by
    have hq : |(b-a)*D| ≤ 3400*fpE := by
      have h2 : |a*(π*z-D)| ≤ 1507*fpE := by
        rw [abs_mul, abs_sub_comm (π*z)]
        exact (mul_le_of_le_one_left (abs_nonneg _) ha).trans hd1
      rw [show (b-a)*D = sinPiF fl y - Real.sin (π*z) + a*(π*z-D) by
        unfold b; rw [sub_mul, div_mul_cancel₀ _ (abs_pos.mp hd0), mul_sub, has]; ring]
      exact (abs_add_le _ _).trans (by linarith)
    rw [abs_mul] at hq
    rw [le_div_iff₀ h0]
    exact (mul_le_mul_of_nonneg_left hdz (abs_nonneg _)).trans hq
  have hh : 3400*fpE/|z| ≤ 1 := (div_le_iff₀ h0).mpr (by linarith)
  have hbb : |b| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub b a]
  have hf1 := hf.rounded b (by linarith)
  have hskip : ¬ |y| < fl (1/10^15) := by
    have hy0 := abs_sub_abs_le_abs_sub z y
    rw [abs_sub_comm] at hy0
    linarith [hf.tiny.2]
  rw [sincF, ite_eq_right hskip]
  exact ⟨by change |fl b| ≤ 3; linarith [abs_sub_abs_le_abs_sub (fl b) b],
    (abs_sub_le _ b _).trans (add_le_add hf1 hb)⟩

/-- Prototype budget from a bounded-operation hypothesis, not an assumed sinc
    evaluation error. The large constant allows all supported u32 decimations. -/
theorem prototype_budget {fl : ℝ → ℝ} (hf : Arithmetic fl) {u d p K j : ℕ}
    (hp : p < u) (hu : u ≤ 2048) (hd : 0 < d) (hdx : d ≤ 4294967295)
    (hk : K ≤ 128) (hj : j ∈ taps K) :
    |pF fl K u d p j - rect K (frac u p) (beta u d) j| ≤ 7000000*fpE := by
  have e : fpE = 1/17592186044416 := rfl
  have e0 : 0 ≤ fpE := by rw [e]; norm_num
  let B := betaF fl u d
  let β := beta u d
  let x := offset K (frac u p) j
  let X := xF fl K u p j
  let z := β*x
  let y := fl (B*X)
  have hb : |B-β| ≤ 3*fpE := beta_round hf hu hd
  have hb1 : |β| ≤ 1 := by rw [abs_of_nonneg (beta_mem u d).1]; exact (beta_mem u d).2
  have hB : |B| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub B β]
  change |fl (B*sincF fl y) - β * Real.sinc (π*β*x)| ≤ _
  rw [mul_assoc π β x]
  by_cases hne : x = 0
  · have hX : X = 0 := argument_zero hf hp hne
    have hy : y = 0 := by unfold y; rw [hX, mul_zero, fl_zero hf]
    rw [hy, sincF, abs_zero, ite_eq_left hf.tiny.1, mul_one, hne, mul_zero, mul_zero,
      Real.sinc_zero, mul_one]
    linarith [hf.rounded B (by linarith), abs_sub_le (fl B) B β]
  obtain ⟨hgap,hrat⟩ := argument_gap (d := d) hp hu hd hdx hne
  change 1/4294967295 ≤ |z| at hgap
  change β ≤ 2048*|z| at hrat
  have hx : |X-x| ≤ 2*fpE := (position_error hf hp hk hj).1
  have hX : |X| ≤ 130 := (position_error hf hp hk hj).2
  have h1 : |(B-β)*X| ≤ (3*fpE)*130 := by
    rw [abs_mul]; exact mul_le_mul hb hX (abs_nonneg _) (by positivity)
  have h2 : |β*(X-x)| ≤ 2*fpE := by
    rw [abs_mul]; exact (mul_le_of_le_one_left (abs_nonneg _) hb1).trans hx
  have hy0 : |y-B*X| ≤ fpE := hf.rounded _ (by
    rw [abs_mul]; linarith [mul_le_mul hB hX (abs_nonneg _) (by norm_num)])
  have hy : |y-z| ≤ 393*fpE := by
    rw [show y-z = y-B*X + ((B-β)*X + β*(X-x)) by unfold z; ring]
    exact (abs_add_le _ _).trans ((add_le_add hy0 ((abs_add_le _ _).trans
      (add_le_add h1 h2))).trans (by linarith))
  have hz : |z| ≤ 129 := by
    unfold z; rw [abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) hb1).trans ?_
    have hr : (K:ℝ) ≤ 128 := by exact_mod_cast hk
    exact (offset_lt (frac_mem hp) hj).le.trans (by linarith)
  have hy1 : |y| ≤ 130 := by linarith [abs_sub_abs_le_abs_sub y z]
  obtain ⟨hs,hdif⟩ := sinc_quotient hf hgap hy1 hy
  have hb2 : |β*(sincF fl y - Real.sinc (π*z))| ≤ (1+3400*2048)*fpE := by
    rw [abs_mul, abs_of_nonneg (show 0 ≤ β from (beta_mem u d).1)]
    apply (mul_le_mul_of_nonneg_left hdif (show 0 ≤ β from (beta_mem u d).1)).trans
    rw [mul_add, ← mul_div_assoc]
    have hh : β*(3400*fpE)/|z| ≤ 3400*2048*fpE := by
      rw [div_le_iff₀ (by linarith : 0 < |z|)]
      linarith [mul_le_mul_of_nonneg_right hrat e0]
    linarith [mul_le_mul_of_nonneg_right (show β ≤ 1 from (beta_mem u d).2) e0]
  have h3 : |(B-β)*sincF fl y| ≤ (3*fpE)*3 := by
    rw [abs_mul]; exact mul_le_mul hb hs (abs_nonneg _) (by positivity)
  have hm := hf.rounded (B*sincF fl y) (by
    rw [abs_mul]; linarith [mul_le_mul hB hs (abs_nonneg _) (by norm_num)])
  refine (abs_sub_le _ (B*sincF fl y) _).trans ((add_le_add hm ?_).trans
    (show fpE + (3*fpE*3+(1+3400*2048)*fpE) ≤ 7000000*fpE by linarith))
  rw [show B*sincF fl y - β*Real.sinc (π*(β*x)) =
      (B-β)*sincF fl y + β*(sincF fl y - Real.sinc (π*z)) by unfold z; ring]
  exact (abs_add_le _ _).trans (add_le_add h3 hb2)

/-- Discharges all three LocalErrors fields for legal Rust-sized parameters.
    Sinc, window and product need no separate accuracy assumptions. -/
theorem concrete_errors {fl : ℝ → ℝ} (hf : Arithmetic fl) {u d p K : ℕ}
    (hp : p < u) (hu : u ≤ 2048) (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128) :
    LocalErrors fl K u d p (7000000*fpE) (100*fpE) fpE := by
  refine ⟨fun _ hj => prototype_budget hf hp hu hd hdx hk hj,
    fun _ hj => window_budget hf hp hk hj, ?_⟩
  intro j hj
  have e : fpE = 1/17592186044416 := rfl
  have h1 := prototype_budget hf hp hu hd hdx hk hj
  have h2 := window_budget hf hp hk hj
  have hb : |rect K (frac u p) (beta u d) j| ≤ 1 := proto_bound (beta_mem u d) _
  have hP : |pF fl K u d p j| ≤ 2 := by
    linarith [abs_sub_abs_le_abs_sub (pF fl K u d p j) (rect K (frac u p) (beta u d) j)]
  let t := offset K (frac u p) j / (K+1:ℝ)
  have hW : |wF fl K u p j| ≤ 2 := by
    change |wF fl K u p j - window t| ≤ 100*fpE at h2
    linarith [abs_sub_abs_le_abs_sub (wF fl K u p j) (window t), window_abs t]
  apply hf.rounded (pF fl K u d p j * wF fl K u p j)
  rw [abs_mul]; linarith [mul_le_mul hP hW (abs_nonneg _) (by norm_num)]

/-- Uniform absolute pre-quantization error ≤ 4×10⁻⁷ for legal table entries.
    No additional per-tap accuracy premise beyond Arithmetic. -/
theorem concrete_raw {fl : ℝ → ℝ} (hf : Arithmetic fl) {u d p K : ℕ}
    (hp : p < u) (hu : u ≤ 2048) (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128) :
    ∀ j ∈ taps K, |productF fl K u d p j - kernel K u d p j| ≤ 1/2500000 := by
  intro j hj
  exact (generator_error (concrete_errors hf hp hu hd hdx hk) j hj).trans
    (by norm_num [fpBudget, fpE])

/-- Full legal input windows, including padding. Absolute error vs the clipped
    uncorrected real Blackman dot product: DC bias + i32 loss + 1/4800. The
    last constant alone covers the generator, initial quantization and final shift. -/
theorem concrete_output {fl : ℝ → ℝ} (hf : Arithmetic fl) {u d p K : ℕ} {s : ℕ → ℤ}
    (hp : p < u) (hu : u ≤ 2048) (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128)
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824) :
    |decode (output K s (table K (productF fl K u d p))) - clip (dot K s (kernel K u d p))| ≤
      dcErr K (kernel K u d p) + loss K (productF fl K u d p) + 1/4800 := by
  apply (output_error hs (fun j _ => black_abs (beta_mem u d) K (frac u p) j)
    (concrete_raw hf hp hu hd hdx hk)).trans
  have hK : (K:ℝ) ≤ 128 := by exact_mod_cast hk
  unfold budget unitErr scale kernel
  linarith

end Fir
