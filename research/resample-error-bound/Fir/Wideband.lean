module

public import Fir.Scheduled
public import Fir.Downsample

/-!
# Finite spectra through the scheduled, frozen integer table

Input x(l) = Σᵢ Aᵢ cis(ωᵢ l), l ∈ ℤ. Different indices may have identical
frequencies. Convolve at signed q+j−K with the row for (nd mod u); compare with
Σᵢ Aᵢ cis(n Ωᵢ) bᵢ, Ωᵢ = ωᵢ d/u − 2πkᵢ. The linear error is their complex
difference, **before** any shift or clipping. Goals: derive it by exchanging
finite sums, bound its norm by B = Σᵢ ‖Aᵢ‖ εᵢ given the individual RateBound
certificates, and its energy on any output set W by |W| B². With bᵢ = 0 this
is folded stopband energy; mixing pass and stop gives total tracking error.

The exact Gram sum retains interference. In blocks of u outputs component i
advances by zᵢ = cis(ωᵢ d). Over N blocks with common zᵢ^N, distinct steps
are orthogonal. Equal steps, including equal folded carriers, must be added
as complex amplitudes before squaring, not as independent powers. Distinct
input frequencies alone do not imply cancellation on a finite window.

Separately compare the integer output to the clipped real part of the ideal
sum. Charge the input residual at each tap, including the full missing sample
at a zero-padded edge, and one final half LSB. No transition-band extension,
stationary noise hypothesis, infinite spectrum, machine refinement or linear
spectral interpretation of the clipped signal is asserted.
-/

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A complex amplitude, input angular frequency, desired gain, certified
    error radius and choice of output-frequency representative. -/
structure WideTone where
  A : ℂ
  ω : ℝ
  b : ℂ
  ε : ℝ
  k : ℤ

variable {ι : Type*} {rows : List (List ℤ)} {K u d : ℕ}
  {I : Finset ι} {t : ι → WideTone}

/-- Signed sample coordinate; subtraction does not truncate at the left edge. -/
def wideIndex (K u d n j : ℕ) : ℤ := (center u d n : ℤ) + j - K

def wideRow (rows : List (List ℤ)) (u d n j : ℕ) : ℤ :=
  (rowAt rows (phase u d n))[j]?.getD 0

def wideInput (I : Finset ι) (t : ι → WideTone) (l : ℤ) : ℂ :=
  ∑ i ∈ I, (t i).A * cis ((t i).ω * l)

/-- Actual signed-index linear convolution, defined even on non-spectral inputs. -/
def wideConv (rows : List (List ℤ)) (K u d n : ℕ) (x : ℤ → ℂ) : ℂ :=
  ∑ j ∈ taps K, (decode (wideRow rows u d n j) : ℂ) * x (wideIndex K u d n j)

def wideIdeal (u d n : ℕ) (I : Finset ι) (t : ι → WideTone) : ℂ :=
  ∑ i ∈ I, (t i).A * (cis (n * fold u d (t i).ω (t i).k) * (t i).b)

def wideError (rows : List (List ℤ)) (K u d n : ℕ) (I : Finset ι) (t : ι → WideTone) : ℂ :=
  wideConv rows K u d n (wideInput I t) - wideIdeal u d n I t

def wideTerm (rows : List (List ℤ)) (K u d n : ℕ) (a : WideTone) : ℂ :=
  a.A * (toneAt rows K u d n a.ω - cis (n * fold u d a.ω a.k) * a.b)

def wideBudget (I : Finset ι) (t : ι → WideTone) : ℝ :=
  ∑ i ∈ I, ‖(t i).A‖ * (t i).ε

/-- Only single-frequency certificates for this very table, no joint assumption. -/
def WideCertified (rows : List (List ℤ)) (K u d : ℕ) (I : Finset ι) (t : ι → WideTone) : Prop :=
  ∀ i ∈ I, RateBound rows K u d (t i).ω (t i).b (t i).ε

/-- For arbitrary rows and finite spectra, convolution at q+j−K equals the
    complex amplitude sum of the scheduled tones, with no scale factor. -/
theorem wide_convolution (rows : List (List ℤ)) (K u d n : ℕ) (I : Finset ι)
    (t : ι → WideTone) :
    wideConv rows K u d n (wideInput I t) =
      ∑ i ∈ I, (t i).A * toneAt rows K u d n (t i).ω := by
  unfold wideConv wideInput toneAt
  simp only [mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  unfold wideIndex coeff wideRow
  push_cast
  ring

/-- Exact superposition for arbitrary pairs of folded targets and input
    frequencies. No assumption of distinct tones or statistical independence. -/
theorem wide_linear (rows : List (List ℤ)) (K u d n : ℕ) (I : Finset ι) (t : ι → WideTone) :
    wideError rows K u d n I t = ∑ i ∈ I, wideTerm rows K u d n (t i) := by
  simp only [wideError, wide_convolution, wideIdeal, wideTerm, mul_sub, sum_sub_distrib]

private theorem term_bound {a : WideTone} (h : RateBound rows K u d a.ω a.b a.ε) (n : ℕ) :
    ‖wideTerm rows K u d n a‖ ≤ ‖a.A‖ * a.ε := by
  rw [wideTerm, norm_mul]
  exact mul_le_mul_of_nonneg_left (h.timeError n a.k) (norm_nonneg _)

/-- Given one RateBound per index, the absolute error at any time is at
    most Σ ‖Aᵢ‖ εᵢ. This is not a bound relative to the input peak. -/
theorem wide_pointwise (h : WideCertified rows K u d I t) (n : ℕ) :
    ‖wideError rows K u d n I t‖ ≤ wideBudget I t := by
  rw [wide_linear]
  exact (norm_sum_le _ _).trans (sum_le_sum fun i hi => term_bound (a := t i) (h i hi) n)

/-- On any finite set W, the same certificates bound total error energy
    by |W| (Σ ‖Aᵢ‖ εᵢ)². Empty windows and coherent aliases are included. -/
theorem wide_energy (h : WideCertified rows K u d I t) (W : Finset ℕ) :
    (∑ n ∈ W, ‖wideError rows K u d n I t‖^2) ≤ (W.card : ℝ) * wideBudget I t ^ 2 := by
  calc
    _ ≤ ∑ _n ∈ W, wideBudget I t ^ 2 :=
      sum_le_sum fun n _ => pow_le_pow_left₀ (norm_nonneg _) (wide_pointwise h n) 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

/-- On nonempty W, the mean squared tracking error under the individual
    certificates is at most (Σ ‖Aᵢ‖ εᵢ)², with no phase-count multiplier. -/
theorem wide_mean_square (h : WideCertified rows K u d I t) {W : Finset ℕ} (hw : W.Nonempty) :
    (∑ n ∈ W, ‖wideError rows K u d n I t‖^2) / (W.card : ℝ) ≤ wideBudget I t ^ 2 := by
  have hp : 0 < (W.card : ℝ) := by exact_mod_cast card_pos.mpr hw
  rw [div_le_iff₀ hp, mul_comm]
  exact wide_energy h W

/-- Frozen 48→44.1 kHz: with *all* |ωᵢ| in [63π/64,π] (23.625–24 kHz),
    every finite window has folded output energy ≤ |W| (Σ ‖Aᵢ‖ / 100)².
    No condition on relative phases; no coverage down to 22.05 kHz. -/
theorem wide_down_alias (W : Finset ℕ) (I : Finset ι) (A : ι → ℂ) (ω : ι → ℝ)
    (band : ∀ i ∈ I, 63*π/64 ≤ |ω i| ∧ |ω i| ≤ π) :
    (∑ n ∈ W, ‖wideConv downBank 32 147 160 n
      (fun l => ∑ i ∈ I, A i * cis (ω i * l))‖^2) ≤
      (W.card : ℝ) * ((∑ i ∈ I, ‖A i‖) / 100)^2 := by
  let a : ι → WideTone := fun i => ⟨A i, ω i, 0, 1/100, 0⟩
  have h : WideCertified downBank 32 147 160 I a :=
    fun i hi => (down_folded_stop (band i hi).1 (band i hi).2).2
  have hb : wideBudget I a = (∑ i ∈ I, ‖A i‖) / 100 := by
    simp only [wideBudget, a, ← sum_mul, div_eq_mul_inv, one_mul]
  have he := wide_energy h W
  rw [hb] at he
  simp only [wideError, wideIdeal, a, mul_zero, sum_const_zero, sub_zero] at he
  exact he

open scoped ComplexConjugate Classical

private theorem gram_expand (W : Finset ℕ) (J : Finset ι) (f : ι → ℕ → ℂ) :
    (∑ n ∈ W, ‖∑ i ∈ J, f i n‖^2) =
      ∑ i ∈ J, ∑ j ∈ J, (∑ n ∈ W, f i n * conj (f j n)).re := by
  have hs (z : ℂ) : ‖z‖^2 = (z * conj z).re := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  simp only [hs, map_sum, sum_mul]
  simp only [mul_sum, Complex.re_sum]
  rw [sum_comm (s := W)]
  exact sum_congr rfl fun _ _ => sum_comm

/-- For every finite W, the exact energy is the real Gram sum with ordered
    pairs (so both cross terms occur). No rate or separation hypothesis. -/
theorem wide_gram (rows : List (List ℤ)) (K u d : ℕ) (W : Finset ℕ) (I : Finset ι)
    (t : ι → WideTone) :
    (∑ n ∈ W, ‖wideError rows K u d n I t‖^2) =
      ∑ i ∈ I, ∑ j ∈ I, (∑ n ∈ W,
        wideTerm rows K u d n (t i) * conj (wideTerm rows K u d n (t j))).re := by
  simp only [wide_linear]
  exact gram_expand W I (fun i n => wideTerm rows K u d n (t i))

/-- Rotation in one complete schedule period, independent of the fold integer. -/
def wideStep (d : ℕ) (a : WideTone) : ℂ := cis (a.ω * d)

/-- For u > 0 the u-sample rotation of the folded carrier is cis(ω d).
    In particular, equal folded carriers have the same block rotation. -/
theorem wide_step (hu : 0 < u) (d : ℕ) (a : WideTone) :
    cis (u * fold u d a.ω a.k) = wideStep d a := by
  have ht (k : ℤ) : cis (2*π*k) = 1 := by
    unfold cis; push_cast
    rw [show 2 * (π:ℂ) * k * Complex.I = (k:ℂ) * (2 * π * Complex.I) by ring]
    exact Complex.exp_int_mul_two_pi_mul_I k
  have hu0 : (u:ℝ) ≠ 0 := by positivity
  have he : (u:ℝ) * fold u d a.ω a.k = a.ω * d + 2*π*((-((u:ℤ)*a.k) : ℤ) : ℝ) := by
    unfold fold; push_cast; field_simp; ring
  rw [he, cis_add, ht, mul_one, wideStep]

private theorem step_once (hu : 0 < u) (rows : List (List ℤ)) (K d n : ℕ) (a : WideTone) :
    wideTerm rows K u d (n+u) a = wideTerm rows K u d n a * wideStep d a := by
  have hp : phase u d (n+u) = phase u d n := by
    unfold phase; rw [Nat.add_mul, Nat.add_mul_mod_self_left]
  have hq : center u d (n+u) = center u d n + d := by
    unfold center; rw [Nat.add_mul, Nat.add_mul_div_left _ _ hu]
  have ht : toneAt rows K u d (n+u) a.ω = toneAt rows K u d n a.ω * wideStep d a := by
    unfold toneAt wideStep
    rw [hp, hq, sum_mul]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_assoc, ← cis_add, Nat.cast_add]
    congr 2; ring
  unfold wideTerm
  rw [ht, Nat.cast_add, add_mul, cis_add, wide_step hu]
  ring

/-- For u > 0 and any start n, shifting by m whole schedules multiplies
    the full complex error component by cis(ω d)^m, of unit modulus. -/
theorem wide_advance (hu : 0 < u) (rows : List (List ℤ)) (K d n m : ℕ) (a : WideTone) :
    wideTerm rows K u d (n+m*u) a = wideTerm rows K u d n a * wideStep d a ^ m := by
  induction m with
  | zero => simp
  | succ m ih => rw [Nat.succ_mul, ← Nat.add_assoc, step_once hu, ih, pow_succ, mul_assoc]

private theorem orthogonal_steps (N : ℕ) (Z : Finset ℂ) (c : ℂ → ℂ)
    (hu : ∀ z ∈ Z, ‖z‖ = 1) (ha : ∀ z ∈ Z, ∀ w ∈ Z, z^N = w^N) :
    (∑ m ∈ range N, ‖∑ z ∈ Z, c z * z^m‖^2) = (N:ℝ) * ∑ z ∈ Z, ‖c z‖^2 := by
  rw [gram_expand (range N) Z (fun z m => c z * z^m), mul_sum]
  refine sum_congr rfl fun z hz => ?_
  rw [sum_eq_single_of_mem z hz]
  · rw [Complex.re_sum]
    simp only [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq,
      norm_mul, norm_pow, hu z hz, one_pow, mul_one, sum_const, card_range, nsmul_eq_mul]
  · intro w hw hwz
    have hne : z * conj w ≠ 1 := by
      intro he
      apply hwz
      calc
        w = z * conj w * w := by rw [he, one_mul]
        _ = z := by rw [mul_assoc, mul_comm (conj w), Complex.mul_conj,
          Complex.normSq_eq_norm_sq, hu w hw, one_pow, Complex.ofReal_one, mul_one]
    have hp : (z * conj w)^N = 1 := by
      rw [mul_pow, ← map_pow, ha z hz w hw, Complex.mul_conj, Complex.normSq_eq_norm_sq,
        norm_pow, hu w hw, one_pow, one_pow, Complex.ofReal_one]
    have hg : (∑ m ∈ range N, (z * conj w)^m) = 0 := by
      apply (mul_eq_zero.mp (show (∑ m ∈ range N, (z * conj w)^m) * (z * conj w - 1) = 0 by
        rw [geom_sum_mul, hp, sub_self])).resolve_right
      exact sub_ne_zero.mpr hne
    have hf (m : ℕ) : c z * z^m * conj (c w * w^m) =
        c z * conj (c w) * (z * conj w)^m := by
      rw [map_mul, map_pow, mul_pow]; ring
    simp only [hf, ← mul_sum, hg, mul_zero, Complex.zero_re]

private theorem split_blocks (N u n : ℕ) (f : ℕ → ℝ) :
    (∑ l ∈ range (N*u), f (n+l)) = ∑ r ∈ range u, ∑ m ∈ range N, f (n+r+m*u) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Nat.succ_mul, sum_range_add, ih]
    simp only [sum_range_succ, sum_add_distrib]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    congr 1; omega

variable {N : ℕ}

/-- Bin condition: all ratios of block steps are N-th roots of unity.
    This is solely a frequency test, not a condition on measured errors. -/
def WideAligned (d N : ℕ) (I : Finset ι) (t : ι → WideTone) : Prop :=
  ∀ i ∈ I, ∀ j ∈ I, wideStep d (t i) ^ N = wideStep d (t j) ^ N

def wideSteps (d : ℕ) (I : Finset ι) (t : ι → WideTone) : Finset ℂ :=
  I.image (fun i => wideStep d (t i))

def wideGroup (d : ℕ) (I : Finset ι) (t : ι → WideTone) (z : ℂ) : Finset ι :=
  I.filter (fun i => wideStep d (t i) = z)

private theorem group_expansion (hu : 0 < u) (rows : List (List ℤ)) (K d n m : ℕ)
    (I : Finset ι) (t : ι → WideTone) :
    wideError rows K u d (n+m*u) I t = ∑ z ∈ wideSteps d I t,
      (∑ i ∈ wideGroup d I t z, wideTerm rows K u d n (t i)) * z^m := by
  rw [wide_linear]
  calc
    _ = ∑ z ∈ wideSteps d I t, ∑ i ∈ wideGroup d I t z, wideTerm rows K u d (n+m*u) (t i) :=
      (sum_fiberwise_of_maps_to (g := fun i => wideStep d (t i))
        (t := wideSteps d I t) (s := I) (fun i hi => mem_image_of_mem _ hi) _).symm
    _ = _ := by
      refine sum_congr rfl fun z _ => ?_
      rw [sum_mul]
      refine sum_congr rfl fun i hi => ?_
      rw [wide_advance hu, (mem_filter.mp hi).2]

/-- Any start n, u > 0 and aligned N-block rotations give this exact energy
    identity on Nu consecutive outputs: add complex errors within each step
    class, square, sum over distinct steps and u offsets, then multiply by N. -/
theorem wide_grouped_energy (hu : 0 < u) (ha : WideAligned d N I t)
    (rows : List (List ℤ)) (K n : ℕ) :
    (∑ l ∈ range (N*u), ‖wideError rows K u d (n+l) I t‖^2) =
      (N:ℝ) * ∑ r ∈ range u, ∑ z ∈ wideSteps d I t,
        ‖∑ i ∈ wideGroup d I t z, wideTerm rows K u d (n+r) (t i)‖^2 := by
  rw [split_blocks N u n (fun l => ‖wideError rows K u d l I t‖^2), mul_sum]
  refine sum_congr rfl fun r _ => ?_
  simp only [group_expansion hu]
  apply orthogonal_steps N (wideSteps d I t)
    (fun z => ∑ i ∈ wideGroup d I t z, wideTerm rows K u d (n+r) (t i))
  · intro z hz
    obtain ⟨i, _, rfl⟩ := mem_image.mp hz
    exact norm_cis _
  · intro z hz w hw
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hz
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hw
    exact ha i hi j hj

/-- For u > 0, single-tone certificates and common N-th powers of block
    rotations, the Nu-output energy bound is Nu times the sum of squared
    class budgets. Within a class the budget is still Σ ‖Aᵢ‖ εᵢ. -/
theorem wide_grouped_bound (hu : 0 < u) (ha : WideAligned d N I t)
    (h : WideCertified rows K u d I t) (n : ℕ) :
    (∑ l ∈ range (N*u), ‖wideError rows K u d (n+l) I t‖^2) ≤
      (N:ℝ) * u * ∑ z ∈ wideSteps d I t, wideBudget (wideGroup d I t z) t ^ 2 := by
  rw [wide_grouped_energy hu ha rows K n, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg N)
  calc
    _ ≤ ∑ _r ∈ range u, ∑ z ∈ wideSteps d I t, wideBudget (wideGroup d I t z) t ^ 2 := by
      refine sum_le_sum fun r _ => sum_le_sum fun z _ => ?_
      rw [← wide_linear]
      have hc : WideCertified rows K u d (wideGroup d I t z) t :=
        fun i hi => h i (mem_filter.mp hi).1
      exact pow_le_pow_left₀ (norm_nonneg _) (wide_pointwise hc (n+r)) 2
    _ = _ := by rw [sum_const, card_range, nsmul_eq_mul]

/-- Under the same u > 0, N-block alignment and individual certificates,
    injectivity of cis(ωᵢ d) recovers Nu Σ (‖Aᵢ‖ εᵢ)². Merely distinct
    input angles would not exclude resonant polyphase images. -/
theorem wide_orthogonal (hu : 0 < u) (ha : WideAligned d N I t)
    (hs : Set.InjOn (fun i => wideStep d (t i)) (↑I : Set ι))
    (h : WideCertified rows K u d I t) (n : ℕ) :
    (∑ l ∈ range (N*u), ‖wideError rows K u d (n+l) I t‖^2) ≤
      (N:ℝ) * u * ∑ i ∈ I, (‖(t i).A‖ * (t i).ε)^2 := by
  refine (wide_grouped_bound hu ha h n).trans_eq ?_
  rw [wideSteps, sum_image hs]
  congr 1
  refine sum_congr rfl fun i hi => ?_
  have eq : wideGroup d I t (wideStep d (t i)) = {i} := by
    ext j
    rw [wideGroup, mem_filter, mem_singleton]
    exact ⟨fun hji => hs hji.1 hi hji.2, fun e => e.symm ▸ ⟨hi, rfl⟩⟩
  rw [eq, wideBudget, sum_singleton]

/-- Actual integer dot product, signed shift and clamp, sampling a supplied
    integer stream at the same signed indices as the complex convolution. -/
def wideOutput (rows : List (List ℤ)) (K u d n : ℕ) (s : ℤ → ℤ) : ℤ :=
  output K (s ∘ wideIndex K u d n) (wideRow rows u d n)

/-- A different input allowance at each signed sample. For constant η this
    is η times the current row mass; no maximum over unrelated rows is needed. -/
def wideCharge (rows : List (List ℤ)) (K u d n : ℕ) (η : ℤ → ℝ) : ℝ :=
  ∑ j ∈ taps K, η (wideIndex K u d n j) * |decode (wideRow rows u d n j)|

/-- Under single-tone certificates and per-tap input errors η, final decoded
    error versus the similarly clipped ideal real output is bounded by B plus
    the weighted input allowance plus one half output LSB. This holds for all
    mathematical integers, hence also for every legal Q31 stream. -/
theorem wide_output (h : WideCertified rows K u d I t) (n : ℕ) (s : ℤ → ℤ) (η : ℤ → ℝ)
    (hi : ∀ j ∈ taps K,
      let l := wideIndex K u d n j
      |decode (s l) - (wideInput I t l).re| ≤ η l) :
    |decode (wideOutput rows K u d n s) - clip (wideIdeal u d n I t).re| ≤
      wideBudget I t + wideCharge rows K u d n η + unitErr := by
  let q := wideRow rows u d n
  let p := s ∘ wideIndex K u d n
  have hd : |dot K p (decode ∘ q) - (wideConv rows K u d n (wideInput I t)).re| ≤
      wideCharge rows K u d n η := by
    unfold dot wideConv wideCharge
    rw [Complex.re_sum, ← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    let l := wideIndex K u d n j
    change |decode (s l) * decode (q j) - ((decode (q j) : ℂ) * wideInput I t l).re| ≤ _
    rw [Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re, zero_mul, sub_zero,
      mul_comm (decode (q j)), ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j hj) (abs_nonneg _)
  have ht : |(wideConv rows K u d n (wideInput I t)).re - (wideIdeal u d n I t).re| ≤
      wideBudget I t := by
    rw [← Complex.sub_re]
    exact (Complex.abs_re_le_norm _).trans (wide_pointwise h n)
  have hr := shift_error (acc K p q)
  rw [acc_exact] at hr
  rw [wideOutput, output, decode_clip]
  apply (clip_lip _ _).trans
  apply (abs_sub_le _ (dot K p (decode ∘ q)) _).trans
  exact (add_le_add hr ((abs_sub_le _ _ _).trans (add_le_add hd ht))).trans (by linarith)

/-- Quantize the real part on support D; zero elsewhere, even for negative l. -/
def wideRounded (D : Finset ℤ) (x : ℤ → ℂ) (l : ℤ) : ℤ :=
  if l ∈ D then quant (x l).re else 0

def wideResidual (D : Finset ℤ) (x : ℤ → ℂ) (l : ℤ) : ℝ :=
  if l ∈ D then unitErr else |(x l).re|

/-- For a finite support D with |Re x| ≤ 1 there, quantizing the real part
    gives legal integers. Under the single-tone certificates, shift and clamp
    cost at most B + Σ |qⱼ/S| ηⱼ + 1/(2S), with ηⱼ = 1/(2S) on D and
    ηⱼ = |Re x| off D. This includes left and right zero-padded transients. -/
theorem wide_rounded_output (h : WideCertified rows K u d I t) (n : ℕ) (D : Finset ℤ)
    (hx : ∀ l ∈ D, |(wideInput I t l).re| ≤ 1) :
    (∀ l, |wideRounded D (wideInput I t) l| ≤ 1073741824) ∧
    |decode (wideOutput rows K u d n (wideRounded D (wideInput I t))) -
      clip (wideIdeal u d n I t).re| ≤
      wideBudget I t + wideCharge rows K u d n (wideResidual D (wideInput I t)) + unitErr := by
  constructor
  · intro l
    unfold wideRounded quant clampQ
    rw [abs_le]
    split <;> omega
  · apply wide_output h
    intro j _
    let l := wideIndex K u d n j
    change |decode (wideRounded D (wideInput I t) l) - (wideInput I t l).re| ≤
      wideResidual D (wideInput I t) l
    by_cases hl : l ∈ D
    · rw [wideRounded, ite_eq_left hl, wideResidual, ite_eq_left hl]
      have he := quant_error (x := (wideInput I t l).re) (e := 0) (hx l hl) (by simp)
      rwa [zero_add] at he
    · simp [wideRounded, wideResidual, hl, decode]

end Fir
