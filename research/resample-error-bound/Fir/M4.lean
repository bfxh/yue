module

public import Fir.M3
public import Fir.Table
public import Fir.Generator

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

def acc (K : ℕ) (s q : ℕ → ℤ) : ℤ := ∑ j ∈ taps K, s j * q j
def output (K : ℕ) (s q : ℕ → ℤ) := clampQ (shifted (acc K s q))
def dot (K : ℕ) (s : ℕ → ℤ) (h : ℕ → ℝ) := ∑ j ∈ taps K, decode (s j) * h j

/-- No floating accumulator error: the model sums products as mathematical integers. -/
theorem acc_exact (K : ℕ) (s q : ℕ → ℤ) :
    (acc K s q:ℝ) / scale^2 = dot K s (decode ∘ q) := by
  unfold acc dot
  simp only [Int.cast_sum, Int.cast_mul, Function.comp_apply, decode, div_eq_mul_inv, sum_mul]
  apply sum_congr rfl
  intro j _
  rw [← inv_pow]; ring

theorem dot_l1 {K : ℕ} {s : ℕ → ℤ} (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824)
    (f g : ℕ → ℝ) : |dot K s f - dot K s g| ≤ l1 K f g := by
  unfold dot l1
  rw [← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
  have hu : |decode (s j)| ≤ 1 := by
    have h : |(s j:ℝ)| ≤ 1073741824 := by exact_mod_cast hs j hj
    rw [decode, abs_div, scale, abs_of_pos (by norm_num : (0:ℝ) < 1073741824)]
    exact (div_le_one (by norm_num)).mpr h
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hu

/-- Pointwise end-to-end error for *any* valid input window, including padding.
    The reference clips too. A comparison with an unclipped reference must also
    pay for its overdrive. F is the maximum pre-quantization absolute error. -/
theorem output_error {K : ℕ} {s : ℕ → ℤ} {ρ h : ℕ → ℝ} {F : ℝ}
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824)
    (hy : ∀ j ∈ taps K, |h j| ≤ 1) (hf : ∀ j ∈ taps K, |ρ j - h j| ≤ F) :
    |decode (output K s (table K ρ)) - clip (dot K s h)| ≤ budget K ρ h F + unitErr := by
  rw [output, decode_clip]
  apply (clip_lip _ _).trans
  have hr := shift_error (acc K s (table K ρ))
  rw [acc_exact] at hr
  rw [add_comm]
  exact (abs_sub_le _ _ _).trans
    (add_le_add hr ((dot_l1 hs _ _).trans (table_error hy hf)))

def xF (fl : ℝ → ℝ) (K u p j : ℕ) := fl (((j:ℝ)-K) - fl ((p:ℝ)/u))
def pF (fl : ℝ → ℝ) (K u d p j : ℕ) := protoF fl u d (xF fl K u p j)
def wF (fl : ℝ → ℝ) (K u p j : ℕ) := windowF fl (fl (xF fl K u p j / (K+1:ℝ)))

/-- Three local errors are sufficient. The first two include errors of the
    *arguments*; bounds for a polynomial at ideal arguments alone do not suffice. -/
structure LocalErrors (fl : ℝ → ℝ) (K u d p : ℕ) (ep ew em : ℝ) : Prop where
  prototype : ∀ j ∈ taps K, |pF fl K u d p j - rect K (frac u p) (beta u d) j| ≤ ep
  windowTap : ∀ j ∈ taps K,
    |wF fl K u p j - window (offset K (frac u p) j / (K+1:ℝ))| ≤ ew
  multiply : ∀ j ∈ taps K,
    |productF fl K u d p j - pF fl K u d p j * wF fl K u p j| ≤ em

theorem beta_mem (u d : ℕ) : beta u d ∈ Set.Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩

theorem generator_error {fl : ℝ → ℝ} {K u d p : ℕ} {ep ew em : ℝ}
    (he : LocalErrors fl K u d p ep ew em) :
    ∀ j ∈ taps K, |productF fl K u d p j - kernel K u d p j| ≤ fpBudget ep ew em := by
  intro j hj
  exact raw_error (proto_bound (beta_mem u d) _) (window_abs _)
    (he.prototype j hj) (he.windowTap j hj) (he.multiply j hj)

/-- One complete phase from rounding-model generator through centre correction,
    integer convolution and saturated output. No hypothesis on centre headroom. -/
theorem generated_output {fl : ℝ → ℝ} {K u d p : ℕ} {ep ew em : ℝ} {s : ℕ → ℤ}
    (he : LocalErrors fl K u d p ep ew em) (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824) :
    |decode (output K s (table K (productF fl K u d p))) - clip (dot K s (kernel K u d p))| ≤
      budget K (productF fl K u d p) (kernel K u d p) (fpBudget ep ew em) + unitErr :=
  output_error hs (fun j _ => black_abs (beta_mem u d) K (frac u p) j) (generator_error he)

/-- Uniform linear response at the scheduled phase, including all table costs.
    The nonlinear shift/clip step is instead covered by generated_output. -/
theorem scheduled_band {fl : ℝ → ℝ} {K u d : ℕ} {ep ew em v r ω : ℝ} (hu : 0 < u)
    (n : ℕ) (b : ℂ) (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r)
    (he : ∀ p < u, LocalErrors fl K u d p ep ew em) :
    let q := fun p => table K (productF fl K u d p)
    let t := fun p => budget K (productF fl K u d p) (kernel K u d p) (fpBudget ep ew em)
    ‖H K (frac u (phase u d n)) (decode ∘ q (phase u d n)) ω - b‖ ≤
      (range u).sup' ⟨0, mem_range.mpr hu⟩ t + peak K u d hu b v r := by
  have hp : phase u d n < u := Nat.mod_lt _ hu
  refine (quantized_band b (frac_mem hp) (beta_mem u d) hr hw
    (generator_error (he _ hp))).trans (add_le_add ?_ ?_)
  · exact le_sup' (fun p => budget K (productF fl K u d p) (kernel K u d p)
      (fpBudget ep ew em)) (mem_range.mpr hp)
  · exact le_sup' (fun p => E K (frac u p) (kernel K u d p) b v r) (mem_range.mpr hp)

/-- Propagate input error, table error, shift and clipping all the way to the
    ideal folded tone. η includes any input quantization or boundary mismatch.
    Use b=1 (pass) or b=0 (stop), A complex amplitude including initial phase. -/
theorem tone_output_error {K u d : ℕ} {s : ℕ → ℤ} {ω v r η F : ℝ} {ρ : ℕ → ℝ}
    (hu : 0 < u) (hd : 0 < d) (n : ℕ) (A b : ℂ) (k : ℤ)
    (hr : r * (K + 1 : ℝ) ≤ 1) (hw : |ω-v| ≤ r)
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824)
    (hi : ∀ j ∈ taps K, |decode (s j) - (A * cis (ω*((center u d n:ℝ)+j-K))).re| ≤ η)
    (hf : ∀ j ∈ taps K, |ρ j - kernel K u d (phase u d n) j| ≤ F) :
    let h := kernel K u d (phase u d n)
    |decode (output K s (table K ρ)) - clip (A * (cis (n * fold u d ω k) * b)).re| ≤
      budget K ρ h F + unitErr + (η * (∑ j ∈ taps K, |h j|) + ‖A‖ * peak K u d hu b v r) := by
  let h := kernel K u d (phase u d n)
  have hdif : |dot K s h - (A * tone K u d n ω).re| ≤ η * (∑ j ∈ taps K, |h j|) := by
    unfold dot tone
    rw [mul_sum, Complex.re_sum, ← sum_sub_distrib, mul_sum]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j hj => ?_)
    let z := cis (ω*((center u d n:ℝ)+j-K))
    change |decode (s j) * h j - (A * ((h j:ℂ)*z)).re| ≤ _
    rw [show A * ((h j:ℂ)*z) = (A*z)*↑(h j) by ring, Complex.mul_re, Complex.ofReal_im,
      mul_zero, sub_zero, Complex.ofReal_re, ← sub_mul, abs_mul]
    exact mul_le_mul_of_nonneg_right (hi j hj) (abs_nonneg _)
  have hreal : |(A * tone K u d n ω).re - (A * (cis (n * fold u d ω k) * b)).re| ≤
      ‖A‖ * peak K u d hu b v r := by
    rw [← Complex.sub_re, ← mul_sub]
    apply (Complex.abs_re_le_norm _).trans
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (tone_bound hu hd n b k hr hw) (norm_nonneg _)
  have hy : ∀ j ∈ taps K, |h j| ≤ 1 := fun j _ => black_abs (beta_mem u d) K _ j
  exact (abs_sub_le _ (clip (dot K s h)) _).trans (add_le_add (output_error hs hy hf)
    ((clip_lip _ _).trans ((abs_sub_le _ _ _).trans (add_le_add hdif hreal))))

end Fir
