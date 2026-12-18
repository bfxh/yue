module

public import Fir.PrototypeError

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Set of finite binary64 real values: significand in ±(2^53−1), exponent
    −1074..971. Allows redundant encodings. Both signed zeros map to zero. -/
def binary64Values : Set ℝ :=
  (fun p : ℤ × ℤ => (p.1:ℝ) * 2 ^ p.2) ''
    ((Set.Icc (-9007199254740991 : ℤ) 9007199254740991) ×ˢ Set.Icc (-1074 : ℤ) 971)

theorem finite_binary64 : binary64Values.Finite :=
  ((Set.finite_Icc _ _).prod (Set.finite_Icc _ _)).image _

theorem mem_binary64 {m k : ℤ} (hm : |m| ≤ 9007199254740991)
    (hk : -1074 ≤ k ∧ k ≤ 971) : (m:ℝ) * 2 ^ k ∈ binary64Values := by
  exact ⟨(m,k), ⟨abs_le.mp hm, hk⟩, rfl⟩

/-- The accuracy proof works for either tie, including ties-to-even. This
    projection only specifies in-range real operations, not exceptional IEEE semantics. -/
def Nearest64 (fl : ℝ → ℝ) : Prop :=
  ∀ x : ℝ, |x| ≤ 1024 → fl x ∈ binary64Values ∧
    ∀ y ∈ binary64Values, |fl x - x| ≤ |y - x|

theorem nearest_exists (x : ℝ) :
    ∃ y ∈ binary64Values, ∀ z ∈ binary64Values, |y - x| ≤ |z - x| := by
  have ne : binary64Values.Nonempty :=
    ⟨_, mem_binary64 (m := 0) (k := 0) (by norm_num) (by norm_num)⟩
  exact Set.exists_min_image binary64Values (fun y => |y-x|) finite_binary64 ne

/-- One (non-executable) finite nearest projection. Its choice on ties is irrelevant. -/
def project64 (x : ℝ) := Classical.choose (nearest_exists x)

theorem project64_nearest : Nearest64 project64 :=
  fun x _ => Classical.choose_spec (nearest_exists x)

/-- A fixed 2^-43 grid suffices for |x| ≤ 512. This is a witness, not a
    restriction that the nearest projection use a fixed grid. -/
theorem nearest64_error {fl : ℝ → ℝ} (hn : Nearest64 fl) : RoundOn fl 512 fpE := by
  intro x hx
  let m := away (x * 8796093022208)
  have hm : |(m:ℝ) - x * 8796093022208| ≤ 1/2 := away_half _
  have hm0 : |m| ≤ 9007199254740991 := by
    have hmr : |(m:ℝ)| ≤ 9007199254740991 := by
      rw [abs_le] at hx hm ⊢; constructor <;> linarith
    exact_mod_cast hmr
  apply ((hn x (by linarith)).2 _ (mem_binary64 (k := -43) hm0 (by norm_num))).trans
  rw [abs_le] at hm ⊢
  norm_num [fpE, zpow_neg]
  constructor <;> linarith

/-- Exact representation of all the required half-integers. For the small
    literal use a finer positive witness; the uniform absolute bound alone would
    permit a zero threshold and would not justify the sinc zero branch. -/
theorem nearest64_arithmetic {fl : ℝ → ℝ} (hn : Nearest64 fl) : Arithmetic fl := by
  refine ⟨nearest64_error hn, ?_, ?_⟩
  · intro n hn0
    have hl : |(n:ℝ)| ≤ 2048 := by exact_mod_cast hn0
    have hx : |(n:ℝ)/2| ≤ 1024 := by rw [abs_le] at hl ⊢; constructor <;> linarith
    have hy : (n:ℝ)/2 ∈ binary64Values := by
      have h := mem_binary64 (m := n) (k := -1) (by linarith) (by norm_num)
      simpa [div_eq_mul_inv] using h
    have he := (hn _ hx).2 _ hy
    rw [sub_self, abs_zero] at he
    exact sub_eq_zero.mp (abs_nonpos_iff.mp he)
  · have he := (hn (1/10^15) (by norm_num)).2 _
      (mem_binary64 (m := 1) (k := -50) (by norm_num) (by norm_num))
    norm_num [zpow_neg] at he ⊢
    rw [abs_le] at he
    constructor <;> linarith

/-- No accuracy premise remains for this mathematical projection. -/
theorem projected64_raw {u d p K : ℕ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128) :
    ∀ j ∈ taps K, |productF project64 K u d p j - kernel K u d p j| ≤ 1/2500000 :=
  concrete_raw (nearest64_arithmetic project64_nearest) hp hu hd hdx hk

/-- Includes Q31 construction, normalization, the actual tie conventions and
    clipping; the uncompensated DC discrepancy and centre clamp remain explicit. -/
theorem projected64_output {u d p K : ℕ} {s : ℕ → ℤ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128)
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824) :
    |decode (output K s (table K (productF project64 K u d p))) - clip (dot K s (kernel K u d p))| ≤
      dcErr K (kernel K u d p) + loss K (productF project64 K u d p) + 1/4800 :=
  concrete_output (nearest64_arithmetic project64_nearest) hp hu hd hdx hk hs

end Fir
