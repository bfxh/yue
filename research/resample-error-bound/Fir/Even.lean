module

public import Fir.Binary64

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- The parity of the finest admissible significand: an even representation
    exists exactly when tie preference can select this real value. -/
def Even64 (x : ℝ) : Prop := ∃ m k : ℤ, |m| ≤ 9007199254740991 ∧
  (-1074 ≤ k ∧ k ≤ 971) ∧ m % 2 = 0 ∧ x = (m:ℝ)*2^k

def Closest64 (x y : ℝ) : Prop := y ∈ binary64Values ∧
  ∀ z ∈ binary64Values, |y-x| ≤ |z-x|

def Prefer64 (x y : ℝ) : Prop := Closest64 x y ∧
  ∀ z, Closest64 x z → y ≠ z → Even64 y

private theorem parts {y : ℝ} (h : y ∈ binary64Values) :
    ∃ m k : ℤ, |m| ≤ 9007199254740991 ∧ (-1074 ≤ k ∧ k ≤ 971) ∧ y = (m:ℝ)*2^k := by
  obtain ⟨⟨m,k⟩,⟨hm,hk⟩,rfl⟩ := h
  exact ⟨m,k,abs_le.mpr hm,hk,rfl⟩

/-- At a binade boundary ±2^53 carries into the next exponent. -/
private theorem extended_even {j k : ℤ} (hj : -9007199254740992 ≤ j ∧ j ≤ 9007199254740992)
    (hmax : k = 971 → -9007199254740991 ≤ j ∧ j ≤ 9007199254740991)
    (hk : -1074 ≤ k ∧ k ≤ 971) (he : j % 2 = 0) : Even64 ((j:ℝ)*2^k) := by
  by_cases h : -9007199254740991 ≤ j ∧ j ≤ 9007199254740991
  · exact ⟨j,k,abs_le.mpr h,hk,he,rfl⟩
  have h1 : k < 971 := by omega
  rcases (show j = 9007199254740992 ∨ j = -9007199254740992 by omega) with hj|hj
  · refine ⟨4503599627370496,k+1,by norm_num, by omega, by norm_num, ?_⟩
    rw [hj, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    push_cast; rw [zpow_one]; ring
  · refine ⟨-4503599627370496,k+1,by norm_num, by omega, by norm_num, ?_⟩
    rw [hj, zpow_add₀ (by norm_num : (2:ℝ) ≠ 0)]
    push_cast; rw [zpow_one]; ring

private theorem extended_mem {j k : ℤ} (hj : -9007199254740992 ≤ j ∧ j ≤ 9007199254740992)
    (hmax : k = 971 → -9007199254740991 ≤ j ∧ j ≤ 9007199254740991)
    (hk : -1074 ≤ k ∧ k ≤ 971) : (j:ℝ)*2^k ∈ binary64Values := by
  by_cases h : -9007199254740991 ≤ j ∧ j ≤ 9007199254740991
  · exact mem_binary64 (abs_le.mpr h) hk
  obtain ⟨m,l,hm,hl,_,eq⟩ := extended_even hj hmax hk (by omega)
  rw [eq]; exact mem_binary64 hm hl

private theorem no_between {x y z w : ℝ} (hy : Closest64 x y) (hz : Closest64 x z)
    (hw : w ∈ binary64Values) (a : y < w) (b : w < z) : False := by
  rcases le_total w x with h|h
  · have he := hy.2 _ hw
    rw [abs_of_nonpos (by linarith : y-x ≤ 0), abs_of_nonpos (by linarith : w-x ≤ 0)] at he
    linarith
  · have he := hz.2 _ hw
    rw [abs_of_nonneg (by linarith : 0 ≤ z-x), abs_of_nonneg (by linarith : 0 ≤ w-x)] at he
    linarith

private theorem tied_grid {x y z : ℝ} {m n k l : ℤ} (hy : Closest64 x y) (hz : Closest64 x z)
    (hne : y ≠ z) (hm : |m| ≤ 9007199254740991) (hk : -1074 ≤ k ∧ k ≤ 971)
    (ey : y = (m:ℝ)*2^k) (hn : |n| ≤ 9007199254740991) (hl : -1074 ≤ l ∧ l ≤ 971)
    (ez : z = (n:ℝ)*2^l) (hkl : k ≤ l) :
    (Even64 y ∨ Even64 z) ∧ ¬(m % 2 = 0 ∧ n % 2 = 0) := by
  let j := n * 2^(l-k).toNat
  have ej : z = (j:ℝ)*2^k := by
    have he : l = ((l-k).toNat:ℤ)+k := by omega
    rw [ez, show (2:ℝ)^l = 2^((l-k).toNat) * 2^k by
      simpa only [zpow_natCast] using (show (2:ℝ)^l = 2^((l-k).toNat:ℤ) * 2^k by
        rw [← zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← he])]
    unfold j; push_cast; ring
  have hm0 := abs_le.mp hm
  have hj0 : k = 971 → -9007199254740991 ≤ j ∧ j ≤ 9007199254740991 := by
    intro he
    have h1 : l = k := by omega
    simpa [j,h1] using abs_le.mp hn
  have hne' : j ≠ m := by intro he; rw [he] at ej; exact hne (ey.trans ej.symm)
  have hgap : j = m+1 ∨ j = m-1 := by
    have hpos : 0 < (2:ℝ)^k := by positivity
    by_contra h
    rcases (show m+1 < j ∨ j < m-1 by omega) with h1|h1
    · have hw := extended_mem (j := m+1) (by omega) (fun e => by have := hj0 e; omega) hk
      apply no_between hy hz hw
      · rw [ey]; apply mul_lt_mul_of_pos_right _ hpos; exact_mod_cast (by omega : m < m+1)
      · rw [ej]; apply mul_lt_mul_of_pos_right _ hpos; exact_mod_cast h1
    · have hw := extended_mem (j := m-1) (by omega) (fun e => by have := hj0 e; omega) hk
      apply no_between hz hy hw
      · rw [ej]; apply mul_lt_mul_of_pos_right _ hpos; exact_mod_cast h1
      · rw [ey]; apply mul_lt_mul_of_pos_right _ hpos; exact_mod_cast (by omega : m-1 < m)
  constructor
  · by_cases he : m%2 = 0
    · exact Or.inl ⟨m,k,hm,hk,he,ey⟩
    · right; rw [ej]; exact extended_even (by omega) hj0 hk (by omega)
  · rintro ⟨h1,h2⟩
    have hj2 : j % 2 = 0 := by
      have h3 : j = 2 * (n/2 * 2^(l-k).toNat) := by
        unfold j; rw [← mul_assoc, show 2*(n/2) = n by omega]
      omega
    omega

/-- For two distinct nearest finite values exactly one has an even significand.
    Holds across changes of exponent, including the smallest subnormal spacing. -/
theorem tie_parity {x y z : ℝ} (hy : Closest64 x y) (hz : Closest64 x z) (hne : y ≠ z) :
    (Even64 y ∨ Even64 z) ∧ ¬(Even64 y ∧ Even64 z) := by
  constructor
  · obtain ⟨m,k,hm,hk,ey⟩ := parts hy.1
    obtain ⟨n,l,hn,hl,ez⟩ := parts hz.1
    rcases le_total k l with h|h
    · exact (tied_grid hy hz hne hm hk ey hn hl ez h).1
    · exact (tied_grid hz hy hne.symm hn hl ez hm hk ey h).1.symm
  · rintro ⟨⟨m,k,hm,hk,em,ey⟩,⟨n,l,hn,hl,en,ez⟩⟩
    rcases le_total k l with h|h
    · exact (tied_grid hy hz hne hm hk ey hn hl ez h).2 ⟨em,en⟩
    · exact (tied_grid hz hy hne.symm hn hl ez hm hk ey h).2 ⟨en,em⟩

/-- Real-valued nearest projection with the even tie rule is unambiguous. -/
theorem preferred_unique (x : ℝ) : ∃! y, Prefer64 x y := by
  have existsP : ∃ y, Prefer64 x y := by
    obtain ⟨y,hm,hmin⟩ := nearest_exists x
    have hy : Closest64 x y := ⟨hm,hmin⟩
    by_cases e : Even64 y
    · exact ⟨y,hy,fun _ _ _ => e⟩
    by_cases h : ∃ z, Closest64 x z ∧ y ≠ z
    · obtain ⟨z,hz,hne⟩ := h
      exact ⟨z,hz,fun _ _ _ => (tie_parity hy hz hne).1.resolve_left e⟩
    · exact ⟨y,hy,fun z hz hne => (h ⟨z,hz,hne⟩).elim⟩
  obtain ⟨y,hy⟩ := existsP
  refine ⟨y,hy,?_⟩
  intro z hz
  by_contra h
  exact (tie_parity hz.1 hy.1 h).2 ⟨hz.2 _ hy.1 h, hy.2 _ hz.1 (Ne.symm h)⟩

/-- Rounded finite real operations. No statement about overflow to infinity,
    NaN propagation, exception flags or the sign bit of zero. -/
def roundEven64 (x : ℝ) : ℝ := Classical.choose (preferred_unique x).exists

theorem roundEven64_spec (x : ℝ) : Prefer64 x (roundEven64 x) :=
  Classical.choose_spec (preferred_unique x).exists

theorem even_arithmetic : Arithmetic roundEven64 :=
  nearest64_arithmetic (fun x _ => (roundEven64_spec x).1)

/-- In this model, for every legal row, the computed unquantized tap differs
    from the real Blackman design by at most 4 × 10⁻⁷, without an accuracy premise. -/
theorem even_raw {u d p K : ℕ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128) :
    ∀ j ∈ taps K, |productF roundEven64 K u d p j - kernel K u d p j| ≤ 1/2500000 :=
  concrete_raw even_arithmetic hp hu hd hdx hk

/-- Integer sample output in the nearest-even finite real model. The 1/4800
    term excludes the real DC bias and the possible centre clamp loss. -/
theorem even_output {u d p K : ℕ} {s : ℕ → ℤ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128)
    (hs : ∀ j ∈ taps K, |s j| ≤ 1073741824) :
    |decode (output K s (table K (productF roundEven64 K u d p))) - clip (dot K s (kernel K u d p))| ≤
      dcErr K (kernel K u d p) + loss K (productF roundEven64 K u d p) + 1/4800 :=
  concrete_output even_arithmetic hp hu hd hdx hk hs

end Fir
