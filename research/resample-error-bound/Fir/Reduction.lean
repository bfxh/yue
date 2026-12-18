module

public import Fir.Roundoff
public import Fir.M4

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A deliberately conservative absolute error unit on [-512,512]: 2⁻⁴⁴. -/
def fpE : ℝ := 1/17592186044416

/-- Three elementary hypotheses, with no trigonometric or coefficient-level premise.
    Values outside the specified domains are not constrained. -/
structure Arithmetic (fl : ℝ → ℝ) : Prop where
  rounded : RoundOn fl 512 fpE
  halves : ∀ n : ℤ, |n| ≤ 2048 → fl (n/2) = n/2
  tiny : 0 < fl (1/10^15) ∧ fl (1/10^15) ≤ 1/10^14

theorem pi_coarse : π ≤ 7/2 := by
  have ht := Real.cos_le_sinc (x := π/6) (by rw [abs_of_pos (by positivity)]; linarith [Real.pi_pos])
  rw [Real.sinc_of_ne_zero (by positivity), Real.sin_pi_div_six, Real.cos_pi_div_six,
    le_div_iff₀ (by positivity)] at ht
  have h3 : 12/7 ≤ Real.sqrt 3 := by
    nlinarith [Real.sqrt_nonneg 3, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  nlinarith [mul_le_mul_of_nonneg_right h3 Real.pi_pos.le]

theorem fl_zero {fl : ℝ → ℝ} (hf : Arithmetic fl) : fl 0 = 0 := by
  simpa using hf.halves 0 (by norm_num)

private def polarity (fl : ℝ → ℝ) (n : ℤ) : ℝ :=
  let a := fl (n * (1/2))
  if fl (a - ⌊a⌋) = 0 then 1 else -1

private theorem polarity_sin {fl : ℝ → ℝ} (hf : Arithmetic fl) (n : ℤ) (hn : |n| ≤ 2048)
    (r : ℝ) : polarity fl n * Real.sin (π*r) = Real.sin (π*(r+n)) := by
  let m := n/2
  have half := hf.halves n hn
  unfold polarity
  rw [show (n:ℝ)*(1/2) = n/2 by ring, half]
  rcases (show n = 2*m ∨ n = 2*m+1 by unfold m; omega) with he|ho
  · have h : (n:ℝ) = 2*m := by exact_mod_cast he
    simp only [show (n:ℝ)/2 = m by linarith, Int.floor_intCast, sub_self, fl_zero hf,
      ite_true, one_mul]
    rw [show π*(r+n) = π*r + m*(2*π) by rw [h]; ring, Real.sin_add_int_mul_two_pi]
  · have h : (n:ℝ) = 2*m+1 := by exact_mod_cast ho
    have h1 : fl (1/2) = 1/2 := by simpa using hf.halves 1 (by norm_num)
    have hm : ⌊(n:ℝ)/2⌋ = m := Int.floor_eq_iff.mpr ⟨by linarith, by linarith⟩
    simp only [hm, show (n:ℝ)/2 - m = 1/2 by linarith, h1,
      ite_eq_right (by norm_num : (1:ℝ)/2 ≠ 0), neg_one_mul]
    rw [show π*(r+n) = π*r+π + m*(2*π) by rw [h]; ring, Real.sin_add_int_mul_two_pi,
      Real.sin_add_pi]

private theorem folded {fl : ℝ → ℝ} (hf : Arithmetic fl) {r : ℝ} (hr : r ∈ Set.Ico (0:ℝ) 1) :
    let y := fl r
    let a := if y > 1/2 then fl (1-y) else y
    ∃ b : ℝ, |a| ≤ 51/100 ∧ |a-b| ≤ 2*fpE ∧ Real.sin (π*b) = Real.sin (π*r) := by
  have e : fpE = 1/17592186044416 := rfl
  have h := hf.rounded r (abs_le.mpr ⟨by linarith [hr.1], by linarith [hr.2]⟩)
  obtain ⟨hl, hu⟩ := abs_le.mp h
  dsimp only
  split
  · rename_i hy
    have g := hf.rounded (1-fl r) (abs_le.mpr ⟨by linarith [hr.2], by linarith⟩)
    obtain ⟨gl, gu⟩ := abs_le.mp g
    refine ⟨1-r, abs_le.mpr ⟨by linarith [hr.2], by linarith⟩,
      abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    rw [show π*(1-r) = π-π*r by ring, Real.sin_pi_sub]
  · rename_i hy
    exact ⟨r, abs_le.mpr ⟨by linarith [hr.1], by linarith⟩, by linarith, rfl⟩

private theorem trig_loop {fl : ℝ → ℝ} (hf : Arithmetic fl) {a b : ℝ}
    (ha : |a| ≤ 51/100) (he : |a-b| ≤ 2*fpE) :
    let z := fl (fl π * a)
    |(sinLoop fl z (fl (z*z)) 11).2 - Real.sin (π*b)| ≤ 90*fpE := by
  have e : fpE = 1/17592186044416 := rfl
  have hπ := hf.rounded π (by rw [abs_of_pos Real.pi_pos]; linarith [pi_coarse])
  have hπf : |fl π| ≤ 18/5 := by
    linarith [abs_sub_abs_le_abs_sub (fl π) π, abs_of_pos Real.pi_pos, pi_coarse]
  have hm : |fl π * a| ≤ 19/10 := by
    rw [abs_mul]; linarith [mul_le_mul hπf ha (abs_nonneg _) (by norm_num)]
  let z := fl (fl π * a)
  have hfl : |z-fl π*a| ≤ fpE := hf.rounded _ (by linarith)
  have hz : |z| ≤ 2 := by linarith [abs_sub_abs_le_abs_sub z (fl π*a)]
  have hza : |z-π*b| ≤ 9*fpE := by
    have h1 : |(fl π-π)*a| ≤ fpE*(51/100) := by
      rw [abs_mul]; exact mul_le_mul hπ ha (abs_nonneg _) (by rw [e]; norm_num)
    have h2 : |π*(a-b)| ≤ 7/2*(2*fpE) := by
      rw [abs_mul, abs_of_pos Real.pi_pos]; exact mul_le_mul pi_coarse he (abs_nonneg _) (by norm_num)
    rw [show z-π*b = z-fl π*a + ((fl π-π)*a + π*(a-b)) by ring]
    exact (abs_add_le _ _).trans ((add_le_add hfl ((abs_add_le _ _).trans
      (add_le_add h1 h2))).trans (by linarith))
  have htr : |z|^25 / (Nat.factorial 25:ℝ) * 2 ≤ fpE := by
    calc
      _ ≤ (2:ℝ)^25 / (Nat.factorial 25:ℝ) * 2 := by gcongr
      _ ≤ _ := by norm_num [Nat.factorial, fpE]
  have hn := rounded_sine (fl := fl) hz (by norm_num [Set.mem_Icc, fpE])
    (fun x hx => hf.rounded x (by linarith))
  exact (abs_sub_le _ (Real.sin z) _).trans ((add_le_add hn
    ((Real.abs_sin_sub_sin_le _ _).trans hza)).trans (by linarith))

/-- Full range reduction, even/odd sign including negative floors, angle formation,
    Taylor truncation and loop rounding. Folds on either side of 1/2 are valid. -/
theorem sinPiF_error {fl : ℝ → ℝ} (hf : Arithmetic fl) {x : ℝ} (hx : |x| ≤ 150) :
    |sinPiF fl x - Real.sin (π*x)| ≤ 90*fpE := by
  let n : ℤ := ⌊x⌋
  let r := x - n
  have hn : |n| ≤ 2048 := by
    have h : |(n:ℝ)| ≤ 2048 := by
      have hu := Int.floor_le x
      have hl := Int.lt_floor_add_one x
      unfold n; rw [abs_le] at hx ⊢; constructor <;> linarith
    exact_mod_cast h
  have hr : r ∈ Set.Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Int.floor_le _),
    by unfold r n; linarith [Int.lt_floor_add_one x]⟩
  obtain ⟨b,ha,he,hs⟩ := folded hf hr
  have hh := trig_loop hf ha he
  have hp : polarity fl n * Real.sin (π*b) = Real.sin (π*x) := by
    rw [hs, polarity_sin hf n hn, show r+(n:ℝ) = x by unfold r; ring]
  have hp1 : |polarity fl n| = 1 := by unfold polarity; dsimp only; split <;> norm_num
  rw [← hp]
  let a := if fl r > 1/2 then fl (1-fl r) else fl r
  let z := fl (fl π*a)
  change |polarity fl n * (sinLoop fl z (fl (z*z)) 11).2 - polarity fl n * Real.sin (π*b)| ≤ _
  rw [← mul_sub, abs_mul, hp1, one_mul]
  exact hh

end Fir
