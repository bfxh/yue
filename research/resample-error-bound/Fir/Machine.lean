module

public import Fir.Even
public import Fir.M4

/-!
## Fixed-width arithmetic of one FIR row and one output window

Let S = 2^30, N = 2K+1. From real raw taps ρ, first round Sρ away at ties,
branch at ±S, add the i64 results to a running sum and store them as i32.
Replace just tap K by clamp_i32(q[K] + (S − sum)), in that order. For any
two i32 rows s,q, sign-extend to 128 bits before multiplying and accumulate
in ascending tap order. Add 2^29, shift arithmetically by 30 and saturate at ±S.

Targets: exact signed interpretations `table`, `acc`, `output` for K ≤ 128.
For every prefix n ≤ 257 prove |sum| ≤ n S and |acc| ≤ n 2^62; rule out
signed overflow in each addition, subtraction and product, including the bias.
The stronger arithmetic results need no sample or centre headroom. Only the
analytic corollary needs legal Q31 samples and the real nearest-even generator.

This models the arithmetic of `with_half_len_reduced` and `compute_at`, not
the compiler, floating-point bit patterns, buffer indexing or scheduling.
The interface starts at real raw values. Compare adjacent integers to implement
`round`; recover `away` and show exact binary64 scaling by S for |raw| ≤ 2.
-/

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/- Both loops have exactly the same prefix invariant. The induction is on the
   machine state, not on an unbounded sum reduced modulo the word size at exit. -/
private theorem signed_add_safe {w : ℕ} {x y : BitVec w}
    (h : |x.toInt + y.toInt| < 2 ^ (w - 1)) : ¬ x.saddOverflow y := by
  simp only [BitVec.saddOverflow, ge_iff_le, Bool.or_eq_true, decide_eq_true_eq]
  exact not_or.mpr ⟨not_le.mpr (abs_lt.mp h).2, not_lt.mpr (abs_lt.mp h).1.le⟩

private theorem machine_prefix {w : ℕ} (state term : ℕ → BitVec w) (f : ℕ → ℤ) (B : ℤ)
    (zero : (state 0).toInt = 0) (step : ∀ j, state (j+1) = state j + term j)
    (value : ∀ j, (term j).toInt = f j) (bound : ∀ j, |f j| ≤ B)
    (fits : 257 * B < 2 ^ (w - 1)) {n : ℕ} (hn : n ≤ 257) :
    (state n).toInt = ∑ j ∈ range n, f j ∧ |(state n).toInt| ≤ (n : ℤ) * B ∧
    ∀ j < n, ¬ (state j).saddOverflow (term j) := by
  induction n with
  | zero => simp [zero]
  | succ n ih =>
    obtain ⟨he, hb, hs⟩ := ih (by omega)
    have ha : |(state n).toInt + (term n).toInt| ≤ (↑(n+1) : ℤ) * B := by
      refine (abs_add_le _ _).trans ?_
      rw [value, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      exact add_le_add hb (bound n)
    have hnB : (↑(n+1) : ℤ) * B ≤ 257 * B :=
      mul_le_mul_of_nonneg_right (by omega) ((abs_nonneg _).trans (bound n))
    have safe := signed_add_safe ((ha.trans hnB).trans_lt fits)
    rw [step, BitVec.toInt_add_of_not_saddOverflow safe]
    refine ⟨by rw [he, value, sum_range_succ], ha, ?_⟩
    intro j hj
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | rfl
    · exact hs j lt
    · exact safe

/-- Rust ONE as an i32. -/
def machineOne : Int32 := 1073741824

/-- `round` as a comparison between adjacent integers. At a tie take the lower
    neighbour for negative inputs and the upper one otherwise. -/
def machineRound (x : ℝ) : ℤ :=
  let n := ⌊x⌋
  let lo := x - n
  let hi := (n : ℝ) + 1 - x
  if x < 0 then (if lo ≤ hi then n else n+1)
  else (if lo < hi then n else n+1)

/-- For any real x the adjacent-integer test gives `away`, including negative
    half-integers. In particular no rounded floating addition of 1/2 is used. -/
theorem machine_round (x : ℝ) : machineRound x = away x := by
  have hl := Int.floor_le x
  have hh := Int.lt_floor_add_one x
  by_cases hx : x < 0
  · simp only [machineRound, away, hx, ite_true]
    split <;> apply neg_injective <;> rw [neg_neg] <;> symm <;>
      rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith
  · simp only [machineRound, away, hx, ite_false]
    split <;> symm <;> rw [Int.floor_eq_iff] <;> push_cast <;> constructor <;> linarith

/-- Compare the real-valued rounded coefficient before truncating to i64. -/
def machineCastQ (z : ℝ) : Int64 :=
  if z > scale then machineOne.toInt64
  else if z < -scale then -machineOne.toInt64
  else Int64.ofInt (if z < 0 then -⌊-z⌋ else ⌊z⌋)

def machineQ (x : ℝ) : Int64 := machineCastQ (machineRound (x * scale))

private theorem cast_integer (z : ℤ) : machineCastQ z =
    if z > 1073741824 then machineOne.toInt64
    else if z < -1073741824 then -machineOne.toInt64 else Int64.ofInt z := by
  have hi : (z : ℝ) > scale ↔ z > 1073741824 := by unfold scale; norm_cast
  have lo : (z : ℝ) < -scale ↔ z < -1073741824 := by unfold scale; norm_cast
  simp only [machineCastQ, hi, lo, ← Int.cast_neg, Int.floor_intCast, neg_neg, ite_self]

def machinePre (ρ : ℕ → ℝ) (j : ℕ) : Int32 := (machineQ (ρ j)).toInt32

def machineSum (ρ : ℕ → ℝ) : ℕ → Int64
  | 0 => 0
  | j+1 => machineSum ρ j + machineQ (ρ j)

def machineCorrection (K : ℕ) (ρ : ℕ → ℝ) : Int64 :=
  machineOne.toInt64 - machineSum ρ (2*K+1)

def machineAdjusted (K : ℕ) (ρ : ℕ → ℝ) : Int64 :=
  (machinePre ρ K).toInt64 + machineCorrection K ρ

/-- Centre clamp performed in i64, followed by the i32 store. -/
def machineCenter (z : Int64) : Int32 :=
  let lo := Int32.minValue.toInt64
  let hi := Int32.maxValue.toInt64
  (if z < lo then lo else if hi < z then hi else z).toInt32

def machineTable (K : ℕ) (ρ : ℕ → ℝ) (j : ℕ) : Int32 :=
  if j = K then machineCenter (machineAdjusted K ρ) else machinePre ρ j

private theorem one64_value : machineOne.toInt64.toInt = 1073741824 := by decide

private theorem pre_abs (ρ : ℕ → ℝ) (j : ℕ) : |pre ρ j| ≤ 1073741824 := by
  rw [abs_le, pre, quant, clampQ]
  omega

/-- For every real tap, branching at ±2^30 then casting gives exactly the M4
    integer quantizer. The cast in the middle branch cannot wrap. -/
theorem machine_q (x : ℝ) : (machineQ x).toInt = quant x := by
  rw [machineQ, machine_round, cast_integer, quant, clampQ]
  split
  · rw [one64_value]; omega
  · split
    · rw [show (-machineOne.toInt64).toInt = -1073741824 by decide]; omega
    · rw [Int64.toInt_ofInt_of_le (by omega) (by omega)]; omega

private theorem machine_round_fixed {x : ℝ} (hx : x ∈ binary64Values) : roundEven64 x = x := by
  have h := (roundEven64_spec x).1.2 x hx
  rw [sub_self, abs_zero] at h
  exact sub_eq_zero.mp (abs_nonpos_iff.mp h)

/-- Any binary64 real of magnitude ≤ 2 scales by 2^30 exactly, including
    subnormals: a nonzero significand forces exponent ≤ 1 before scaling. -/
theorem machine_scale_exact {x : ℝ} (hx : x ∈ binary64Values) (hb : |x| ≤ 2) :
    roundEven64 (x * scale) = x * scale := by
  apply machine_round_fixed
  obtain ⟨⟨m,k⟩, ⟨hm,hk⟩, eq⟩ := hx
  change (m : ℝ) * 2^k = x at eq
  by_cases hz : m = 0
  · rw [← eq, hz, Int.cast_zero, zero_mul, zero_mul]
    simpa using mem_binary64 (m := 0) (k := 0) (by decide) (by decide)
  have hm1 : (1 : ℝ) ≤ |(m : ℝ)| := by
    exact_mod_cast (show (1 : ℤ) ≤ |m| by rw [le_abs]; omega)
  have hk1 : k ≤ 1 := by
    by_contra! h
    have hp := zpow_lt_zpow_right₀ (by norm_num : (1 : ℝ) < 2) h
    rw [zpow_one] at hp
    rw [← eq, abs_mul, abs_of_pos (by positivity : 0 < (2:ℝ)^k)] at hb
    exact hp.not_ge ((le_mul_of_one_le_left (by positivity) hm1).trans hb)
  have hl : -1074 ≤ k := hk.1
  have hm0 : |m| ≤ 9007199254740991 := abs_le.mpr hm
  have hr := mem_binary64 (k := k+30) hm0 (by omega)
  rw [zpow_add₀ (by norm_num : (2:ℝ) ≠ 0), ← mul_assoc, eq] at hr
  norm_num [scale] at hr ⊢
  exact hr

/-- Real value of the binary64 product followed by `round` returning binary64.
    Both projections are explicit; the middle tie test is not nearest-even. -/
def machineRounded64 (x : ℝ) : ℝ :=
  roundEven64 (machineRound (roundEven64 (x * scale)) : ℝ)

/-- For binary64 |raw| ≤ 2, the result of rounding the scaled product is exactly
    the M4 integer `away (raw·2^30)`: the integer itself is also representable. -/
theorem machine_scaled_round {x : ℝ} (hx : x ∈ binary64Values) (hb : |x| ≤ 2) :
    machineRounded64 x = (away (x * scale) : ℝ) := by
  rw [machineRounded64, machine_scale_exact hx hb, machine_round]
  apply machine_round_fixed
  have ha := away_half (x * scale)
  have hr : |(away (x * scale) : ℝ)| ≤ 9007199254740991 := by
    rw [abs_le] at hb ha ⊢
    unfold scale at ha ⊢
    constructor <;> linarith
  have hi : |away (x * scale)| ≤ 9007199254740991 := by exact_mod_cast hr
  simpa using mem_binary64 (k := 0) hi (by decide)

/-- For every tap of a legal finite nearest-even row (K ≤ 128, u ≤ 2048,
    1 ≤ d ≤ 2^32−1, p < u), scaling, rounding and the i64 cast give `machineQ`. -/
theorem machine_even_q {u d p K : ℕ} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128) {j : ℕ} (hj : j ∈ taps K) :
    let x := productF roundEven64 K u d p j
    machineCastQ (machineRounded64 x) = machineQ x := by
  let x := productF roundEven64 K u d p j
  have hx : x ∈ binary64Values := (roundEven64_spec _).1.1
  have hb : |x| ≤ 2 := by
    have he : |x - kernel K u d p j| ≤ 1/2500000 := even_raw hp hu hd hdx hk j hj
    have hh : |kernel K u d p j| ≤ 1 := black_abs (beta_mem u d) K (frac u p) j
    linarith [abs_sub_abs_le_abs_sub x (kernel K u d p j)]
  change machineCastQ (machineRounded64 x) = machineQ x
  rw [machine_scaled_round hx hb, machineQ, machine_round]

/-- For every tap, the i64 ±2^30 bound survives the pre-correction i32 store. -/
theorem machine_pre (ρ : ℕ → ℝ) (j : ℕ) : (machinePre ρ j).toInt = pre ρ j := by
  have h := abs_le.mp (pre_abs ρ j)
  rw [machinePre, Int64.toInt_toInt32, machine_q, ← pre]
  exact Int.bmod_eq_of_le (by omega) (by omega)

/-- Any n ≤ 257 raw taps: i64 sum equals the mathematical prefix, has magnitude
    ≤ n·2^30, and every one of its n signed additions has a clear overflow flag. -/
theorem machine_sum_prefix {n : ℕ} (hn : n ≤ 257) (ρ : ℕ → ℝ) :
    (machineSum ρ n).toInt = ∑ j ∈ range n, pre ρ j ∧
    |(machineSum ρ n).toInt| ≤ (n : ℤ) * 1073741824 ∧
    ∀ j < n, ¬ (machineSum ρ j).toBitVec.saddOverflow (machineQ (ρ j)).toBitVec := by
  exact machine_prefix (fun j => (machineSum ρ j).toBitVec)
    (fun j => (machineQ (ρ j)).toBitVec) (pre ρ) 1073741824
    Int64.toInt_zero (by intro j; rw [machineSum, Int64.toBitVec_add])
    (fun j => machine_q (ρ j)) (pre_abs ρ) (by decide) hn

/-- For K ≤ 128, computing S − sum first is an exact i64 subtraction for all
    raw rows. Its magnitude is at most 258·2^30. -/
theorem machine_correction {K : ℕ} (hk : K ≤ 128) (ρ : ℕ → ℝ) :
    (machineCorrection K ρ).toInt = correction K ρ ∧
    |(machineCorrection K ρ).toInt| ≤ 258 * 1073741824 ∧
    ¬ machineOne.toInt64.toBitVec.ssubOverflow (machineSum ρ (2*K+1)).toBitVec := by
  obtain ⟨he, hb, _⟩ := machine_sum_prefix (n := 2*K+1) (by omega) ρ
  rw [abs_le] at hb
  have safe : ¬ machineOne.toInt64.toBitVec.ssubOverflow (machineSum ρ (2*K+1)).toBitVec := by
    simp only [BitVec.ssubOverflow, Int64.toInt_toBitVec, one64_value, ge_iff_le,
      Bool.or_eq_true, decide_eq_true_eq]
    omega
  have eq := BitVec.toInt_sub_of_not_ssubOverflow safe
  rw [← Int64.toBitVec_sub, Int64.toInt_toBitVec, Int64.toInt_toBitVec,
    Int64.toInt_toBitVec, one64_value] at eq
  rw [machineCorrection, eq, abs_le]
  exact ⟨by rw [he]; rfl, by omega, safe⟩

/-- For K ≤ 128 the sign-extended centre plus the correction is exact in i64
    and bounded by 259·2^30, even if the following i32 clamp is active. -/
theorem machine_adjusted {K : ℕ} (hk : K ≤ 128) (ρ : ℕ → ℝ) :
    (machineAdjusted K ρ).toInt = pre ρ K + correction K ρ ∧
    |(machineAdjusted K ρ).toInt| ≤ 259 * 1073741824 ∧
    ¬ (machinePre ρ K).toInt64.toBitVec.saddOverflow (machineCorrection K ρ).toBitVec := by
  obtain ⟨he, hb, _⟩ := machine_correction hk ρ
  have ha := (abs_add_le _ _).trans (add_le_add (pre_abs ρ K) hb)
  have safe : ¬ (machinePre ρ K).toInt64.toBitVec.saddOverflow (machineCorrection K ρ).toBitVec := by
    apply signed_add_safe
    rw [Int64.toInt_toBitVec, Int64.toInt_toBitVec, Int32.toInt_toInt64, machine_pre]
    exact ha.trans_lt (by decide)
  rw [machineAdjusted, ← Int64.toInt_toBitVec, Int64.toBitVec_add,
    BitVec.toInt_add_of_not_saddOverflow safe, Int64.toInt_toBitVec,
    Int64.toInt_toBitVec, Int32.toInt_toInt64, machine_pre]
  exact ⟨by rw [he], ha.trans (by decide), safe⟩

/-- All i64 inputs: the signed comparisons and subsequent i32 store implement
    exactly the asymmetric clamp to [−2^31, 2^31−1]. -/
theorem machine_center (z : Int64) : (machineCenter z).toInt = clamp32 z.toInt := by
  simp only [machineCenter, Int64.toInt_toInt32, Int64.lt_iff_toInt_lt, apply_ite Int64.toInt,
    Int32.toInt_toInt64, Int32.toInt_minValue, Int32.toInt_maxValue, clamp32]
  split_ifs <;> rw [Int.bmod_eq_of_le (by omega) (by omega)] <;> omega

/-- For K ≤ 128 and arbitrary raw taps the stored row equals `table` pointwise,
    including a possibly clamped centre. No zero-loss assumption is needed. -/
theorem machine_table {K : ℕ} (hk : K ≤ 128) (ρ : ℕ → ℝ) (j : ℕ) :
    (machineTable K ρ j).toInt = table K ρ j := by
  by_cases hj : j = K
  · subst j
    rw [machineTable, ite_eq_left rfl, machine_center, (machine_adjusted hk ρ).1,
      table, ite_eq_left rfl, delta]
    omega
  · rw [machineTable, ite_eq_right hj, machine_pre, table, ite_eq_right hj, add_zero]

/-- Signed i128 words are `BitVec 128`; extend both operands before multiplying. -/
def machineWide (x : Int32) : BitVec 128 := x.toBitVec.signExtend 128

def machineMul (x y : Int32) : BitVec 128 := machineWide x * machineWide y

def machineAcc (s q : ℕ → Int32) : ℕ → BitVec 128
  | 0 => 0
  | j+1 => machineAcc s q j + machineMul (s j) (q j)

def machineBias : BitVec 128 := (1 : BitVec 128) <<< (29 : ℕ)

def machineShift (a : BitVec 128) : BitVec 128 := (a + machineBias).sshiftRight 30

/-- Test signed bounds *before* narrowing. Only the middle branch takes low bits. -/
def machineSaturate (v : BitVec 128) : Int32 :=
  let one := machineWide machineOne
  if one.slt v then machineOne
  else if v.slt (-one) then -machineOne
  else Int32.ofBitVec (v.signExtend 32)

def machineOutput (K : ℕ) (s q : ℕ → Int32) : Int32 :=
  machineSaturate (machineShift (machineAcc s q (2*K+1)))

private theorem wide_value (x : Int32) : (machineWide x).toInt = x.toInt := by
  rw [machineWide, BitVec.toInt_signExtend_of_le (by decide), Int32.toInt_toBitVec]

private theorem i32_abs (x : Int32) : |x.toInt| ≤ 2^31 :=
  abs_le.mpr ⟨x.le_toInt, x.toInt_lt.le⟩

private theorem mul_abs (x y : Int32) : |x.toInt * y.toInt| ≤ 2^62 := by
  rw [abs_mul]
  exact (mul_le_mul (i32_abs x) (i32_abs y) (abs_nonneg _) (by decide)).trans (by decide)

/-- Every pair of i32 words, including both minima: their signed i128 product is
    exact and cannot overflow, since its magnitude is at most 2^62. -/
theorem machine_mul (x y : Int32) :
    (machineMul x y).toInt = x.toInt * y.toInt ∧
    ¬ (machineWide x).smulOverflow (machineWide y) := by
  have h := abs_le.mp (mul_abs x y)
  have safe : ¬ (machineWide x).smulOverflow (machineWide y) := by
    simp only [BitVec.smulOverflow, wide_value, ge_iff_le, Bool.or_eq_true, decide_eq_true_eq]
    omega
  exact ⟨by rw [machineMul, BitVec.toInt_mul_of_not_smulOverflow safe, wide_value, wide_value], safe⟩

/-- For arbitrary i32 samples and coefficients and n ≤ 257, the i128 prefix is
    the exact dot product, bounded by n·2^62, with no signed addition overflow. -/
theorem machine_acc_prefix {n : ℕ} (hn : n ≤ 257) (s q : ℕ → Int32) :
    (machineAcc s q n).toInt = ∑ j ∈ range n, (s j).toInt * (q j).toInt ∧
    |(machineAcc s q n).toInt| ≤ (n : ℤ) * 2^62 ∧
    ∀ j < n, ¬ (machineAcc s q j).saddOverflow (machineMul (s j) (q j)) := by
  exact machine_prefix (machineAcc s q) (fun j => machineMul (s j) (q j))
    (fun j => (s j).toInt * (q j).toInt) (2^62) (by rw [machineAcc]; decide)
    (by intro j; rw [machineAcc])
    (fun j => (machine_mul (s j) (q j)).1) (fun j => mul_abs (s j) (q j)) (by decide) hn

/-- With K ≤ 128, all 2K+1 products of two arbitrary i32 rows give `acc` exactly. -/
theorem machine_acc {K : ℕ} (hk : K ≤ 128) (s q : ℕ → Int32) :
    (machineAcc s q (2*K+1)).toInt = acc K (Int32.toInt ∘ s) (Int32.toInt ∘ q) :=
  (machine_acc_prefix (n := 2*K+1) (by omega) s q).1

/-- After any n ≤ 257 i32 products, adding the actual shifted one (2^29) is
    exact in i128. The biased value has magnitude at most 257·2^62 + 2^29. -/
theorem machine_bias {n : ℕ} (hn : n ≤ 257) (s q : ℕ → Int32) :
    (machineAcc s q n + machineBias).toInt = (machineAcc s q n).toInt + 536870912 ∧
    |(machineAcc s q n + machineBias).toInt| ≤ 257 * 2^62 + 2^29 ∧
    ¬ (machineAcc s q n).saddOverflow machineBias := by
  have h := abs_le.mp (machine_acc_prefix hn s q).2.1
  have hv : machineBias.toInt = 536870912 := by decide
  have hb : |(machineAcc s q n).toInt + machineBias.toInt| ≤ 257 * 2^62 + 2^29 := by
    rw [abs_le]; omega
  have safe := signed_add_safe (hb.trans_lt (by decide))
  rw [BitVec.toInt_add_of_not_saddOverflow safe]
  exact ⟨by rw [hv], hb, safe⟩

/-- With K ≤ 128 the i128 arithmetic right shift is floor division by 2^30
    after adding 2^29, also for negative sums and exact halfway cases. -/
theorem machine_shift {K : ℕ} (hk : K ≤ 128) (s q : ℕ → Int32) :
    (machineShift (machineAcc s q (2*K+1))).toInt =
      shifted (acc K (Int32.toInt ∘ s) (Int32.toInt ∘ q)) := by
  rw [machineShift, BitVec.toInt_sshiftRight, Int.shiftRight_eq_div_pow,
    (machine_bias (n := 2*K+1) (by omega) s q).1, machine_acc hk]
  rfl

/-- For every signed i128 word, saturation at ±2^30 followed by the i32 cast
    agrees with `clampQ`, even if the unbounded input would not fit in i32. -/
theorem machine_saturate (v : BitVec 128) : (machineSaturate v).toInt = clampQ v.toInt := by
  have hp : machineOne.toInt = 1073741824 := by decide
  have hn : (-machineOne).toInt = -1073741824 := by decide
  have hw : (-(machineWide machineOne)).toInt = -1073741824 := by decide
  simp only [machineSaturate, BitVec.slt_iff_toInt_lt, hw, wide_value, hp, clampQ]
  split
  · omega
  · split
    · omega
    · rw [Int32.toInt_ofBitVec, BitVec.toInt_signExtend_eq_toInt_bmod_of_le _ (by decide),
        Int.bmod_eq_of_le (by omega) (by omega)]
      omega

/-- With K ≤ 128, `compute_at` arithmetic on any i32 window and stored row
    implements the M4 output, including rounding and ±2^30 clipping. -/
theorem machine_output {K : ℕ} (hk : K ≤ 128) (s q : ℕ → Int32) :
    (machineOutput K s q).toInt = output K (Int32.toInt ∘ s) (Int32.toInt ∘ q) := by
  rw [machineOutput, machine_saturate, machine_shift hk, output]

/-- Complete fixed-width bridge for K ≤ 128, any real raw row and any i32
    window. Neither a zero clamp loss nor an input amplitude bound is needed. -/
theorem machine_generated_output {K : ℕ} (hk : K ≤ 128) (s : ℕ → Int32) (ρ : ℕ → ℝ) :
    (machineOutput K s (machineTable K ρ)).toInt =
      output K (Int32.toInt ∘ s) (table K ρ) := by
  rw [machine_output hk, show Int32.toInt ∘ machineTable K ρ = table K ρ from
    funext (machine_table hk ρ)]

/-- Legal phase, rates and K ≤ 128 with Q31 samples: in the finite nearest-even
    model the decoded i32 output costs DC bias + centre clamp loss + 1/4800. -/
theorem machine_even_output {u d p K : ℕ} {s : ℕ → Int32} (hp : p < u) (hu : u ≤ 2048)
    (hd : 0 < d) (hdx : d ≤ 4294967295) (hk : K ≤ 128)
    (hs : ∀ j ∈ taps K, |(s j).toInt| ≤ 1073741824) :
    |decode (machineOutput K s (machineTable K (productF roundEven64 K u d p))).toInt -
      clip (dot K (Int32.toInt ∘ s) (kernel K u d p))| ≤
      dcErr K (kernel K u d p) + loss K (productF roundEven64 K u d p) + 1/4800 := by
  rw [machine_generated_output hk]
  exact even_output hp hu hd hdx hk hs

end Fir
