module

public import Fir.M4

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Exact integer change of variable for halfband certificates. Coefficient lists
    are in the cosine basis, from the constant term upwards. No sampled frequencies. -/

def waves (θ : ℝ) : ℕ → List ℤ → ℝ
  | _, [] => 0
  | n, a :: as => a * Real.cos (n * θ) + waves θ (n+1) as

def mass : List ℤ → ℤ
  | [] => 0
  | a :: as => |a| + mass as

def combine : List ℤ → List ℤ → List ℤ
  | [], bs => bs
  | a :: as, [] => a :: as
  | a :: as, b :: bs => (a+b) :: combine as bs

def times (k : ℤ) : List ℤ → List ℤ
  | [] => []
  | a :: as => k*a :: times k as

/-- Multiply by 2 cos θ. The reflected term at index −1 equals the one at +1. -/
def adjacent : List ℤ → List ℤ
  | [] => []
  | a :: as => combine (0 :: a :: as) (combine [0, a] as)

/-- Under 16 cos ω = σ(11 + 5 cos θ), multiply by 32 cos ω. -/
def warp (σ : ℤ) (p : List ℤ) := combine (times (22*σ) p) (times (5*σ) (adjacent p))

/-- Scaled Clenshaw pair: consuming one coefficient multiplies the scale by 16. -/
def clenshaw (σ : ℤ) : List ℤ → ℤ × List ℤ × List ℤ
  | [] => (1, [], [])
  | a :: as =>
    let (s, p, q) := clenshaw σ as
    (16*s, combine [16*s*a] (combine (warp σ p) (times (-16) q)), times 16 p)

/-- Result is (positive scale, integer coefficients of scaled response minus target). -/
def residual (σ b c : ℤ) (xs : List ℤ) : ℤ × List ℤ :=
  let (s, p, q) := clenshaw σ xs
  (16*s*1073741824, combine [16*s*(c-b*1073741824)] (combine (warp σ p) (times (-32) q)))

def checks (σ b c : ℤ) (xs : List ℤ) : Bool :=
  let (den, weights) := residual σ b c xs
  decide (0 < den ∧ 3000 * mass weights ≤ den)

private theorem waves_combine (θ : ℝ) (n : ℕ) (p q : List ℤ) :
    waves θ n (combine p q) = waves θ n p + waves θ n q := by
  induction p generalizing n q with
  | nil => simp [combine, waves]
  | cons a as ih =>
    cases q with
    | nil => simp [combine, waves]
    | cons b bs =>
      rw [combine, waves, waves, waves, ih, Int.cast_add]; ring

private theorem waves_times (θ : ℝ) (n : ℕ) (k : ℤ) (p : List ℤ) :
    waves θ n (times k p) = k * waves θ n p := by
  induction p generalizing n with
  | nil => simp [times, waves]
  | cons a as ih => rw [times, waves, waves, ih, Int.cast_mul]; ring

private theorem two_cos (θ : ℝ) (n : ℕ) :
    2 * Real.cos θ * Real.cos (((n+1:ℕ):ℝ)*θ) =
      Real.cos (((n+2:ℕ):ℝ)*θ) + Real.cos ((n:ℝ)*θ) := by
  rw [show ((n+2:ℕ):ℝ)*θ = ((n+1:ℕ):ℝ)*θ + θ by push_cast; ring,
    show (n:ℝ)*θ = ((n+1:ℕ):ℝ)*θ - θ by push_cast; ring, Real.cos_add, Real.cos_sub]
  ring

private theorem waves_pair (θ : ℝ) (n : ℕ) (p : List ℤ) :
    waves θ (n+2) p + waves θ n p = 2 * Real.cos θ * waves θ (n+1) p := by
  induction p generalizing n with
  | nil => simp [waves]
  | cons a as ih =>
    rw [waves, waves, waves]
    have h := ih (n+1)
    linear_combination h - (a:ℝ) * two_cos θ n

private theorem waves_adjacent (θ : ℝ) (p : List ℤ) :
    waves θ 0 (adjacent p) = 2 * Real.cos θ * waves θ 0 p := by
  cases p with
  | nil => simp [adjacent, waves]
  | cons a as =>
    rw [adjacent, waves_combine, waves_combine]
    simp only [waves, Int.cast_zero, Nat.cast_zero, Nat.cast_one, zero_mul, one_mul,
      Real.cos_zero, mul_one, zero_add, add_zero]
    linarith [waves_pair θ 0 as]

private theorem waves_warp {σ : ℤ} {ω θ : ℝ}
    (h : 16*Real.cos ω = σ*(11+5*Real.cos θ)) (p : List ℤ) :
    waves θ 0 (warp σ p) = 32 * Real.cos ω * waves θ 0 p := by
  rw [warp, waves_combine, waves_times, waves_times, waves_adjacent]
  push_cast
  linear_combination -2 * waves θ 0 p * h

theorem waves_bound (θ : ℝ) (p : List ℤ) (n : ℕ) : |waves θ n p| ≤ (mass p : ℝ) := by
  induction p generalizing n with
  | nil => simp [waves, mass]
  | cons a as ih =>
    rw [waves, mass, Int.cast_add, Int.cast_abs]
    apply (abs_add_le _ _).trans
    rw [abs_mul]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _)) (ih _)

private theorem clenshaw_correct {σ : ℤ} {ω θ : ℝ}
    (h : 16*Real.cos ω = σ*(11+5*Real.cos θ)) (xs : List ℤ) (n : ℕ) :
    let r := clenshaw σ xs
    r.1 * waves ω (n+1) xs = Real.cos (((n+1:ℕ):ℝ)*ω) * waves θ 0 r.2.1 -
      Real.cos ((n:ℝ)*ω) * waves θ 0 r.2.2 := by
  induction xs generalizing n with
  | nil => simp [clenshaw, waves]
  | cons a as ih =>
    have hi := ih (n+1)
    obtain ⟨s, p, q, he⟩ : ∃ s p q, clenshaw σ as = (s,p,q) := by
      obtain ⟨s,p,q⟩ := clenshaw σ as; exact ⟨_,_,_,rfl⟩
    simp only [clenshaw, he, waves_combine, waves_times, waves_warp h, waves,
      Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, add_zero]
    simp only [he] at hi
    push_cast at hi ⊢
    have ht := two_cos ω n
    push_cast at ht
    rw [show (n:ℝ)+1+1 = n+2 by ring] at hi
    linear_combination 16 * hi - 16 * waves θ 0 p * ht

/-- The residual polynomial is exactly the initial response error multiplied
    by an integer scale. No floating computation enters the identity. -/
theorem residual_identity {σ : ℤ} {ω θ : ℝ}
    (h : 16*Real.cos ω = σ*(11+5*Real.cos θ)) (xs : List ℤ) (b c : ℤ) :
    let r := residual σ b c xs
    r.1 * (((c:ℝ) + 2 * waves ω 1 xs) / scale - b) = waves θ 0 r.2 := by
  have hi := clenshaw_correct h xs 0
  simp only [Nat.zero_add, Nat.cast_zero, Nat.cast_one, one_mul, zero_mul, Real.cos_zero] at hi
  simp only [residual, waves_combine, waves_times, waves_warp h, waves,
    Nat.cast_zero, zero_mul, Real.cos_zero, mul_one, add_zero, scale]
  push_cast
  linear_combination 32 * hi

/-- A successful closed integer check certifies every angle admitting the
    change of variable. All amplitudes are normalized by S = 2^30. -/
theorem checks_sound {σ b c : ℤ} {xs : List ℤ} {ω θ : ℝ}
    (hc : checks σ b c xs = true) (h : 16*Real.cos ω = σ*(11+5*Real.cos θ)) :
    |((c:ℝ) + 2 * waves ω 1 xs) / scale - b| ≤ 1/3000 := by
  let r := residual σ b c xs
  have hi : 0 < r.1 ∧ 3000 * mass r.2 ≤ r.1 := of_decide_eq_true hc
  have h0 : 0 < (r.1:ℝ) := by exact_mod_cast hi.1
  have hu : 3000 * (mass r.2:ℝ) ≤ r.1 := by exact_mod_cast hi.2
  apply le_of_mul_le_mul_left _ h0
  rw [← abs_of_pos h0, ← abs_mul, residual_identity h, abs_of_pos h0]
  linarith [waves_bound θ r.2 0]

end Fir
