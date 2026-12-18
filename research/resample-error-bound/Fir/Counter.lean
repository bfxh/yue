module

public import Fir.Ring

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Rust uses q128 = n*d/u, tests q128 + K < count, then narrows. -/
def next128 (K u d n count : ℕ) : Option (UInt64 × ℕ) :=
  let a := BitVec.ofNat 128 n * BitVec.ofNat 128 d
  let q := a / BitVec.ofNat 128 u
  let p := a % BitVec.ofNat 128 u
  if q + BitVec.ofNat 128 K < BitVec.ofNat 128 count then some (UInt64.ofNat q.toNat, p.toNat)
  else none

/-- The candidate for a nonready output may exceed 64 bits. All operations
    before the guard fit in u128; only a successful candidate is narrowed. -/
theorem next128_exact {K u d n count : ℕ} (hk : K ≤ 128) (hu : u ≤ 2048)
    (hd : d ≤ 4294967295) (hn : n < 2^64) (hc : count < 2^64) :
    (next128 K u d n count).map (fun w => (w.1.toNat,w.2)) =
      if center u d n + K < count then some (center u d n,phase u d n) else none := by
  have ha := Nat.mul_le_mul (show n ≤ 18446744073709551615 by omega) hd
  have hq := Nat.div_le_self (n*d) u
  have ha' : n*d < 2^128 := by omega
  have hq' : n*d/u + K < 2^128 := by omega
  have hcast (v : ℕ) (hv : v < 2^128) : (BitVec.ofNat 128 v).toNat = v := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hv]
  simp only [next128, BitVec.lt_def, BitVec.toNat_add, BitVec.toNat_udiv, BitVec.toNat_umod,
    BitVec.toNat_mul, hcast n (by omega), hcast d (by omega), hcast u (by omega),
    hcast K (by omega), hcast count (by omega), Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hq']
  by_cases h : center u d n + K < count
  · have h1 : n*d/u + K < count := h
    rw [ite_eq_left h, ite_eq_left h1, Option.map_some]
    simp only [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (show n*d/u < 2^64 by omega), center, phase]
  · have h1 : ¬ n*d/u + K < count := h
    rw [ite_eq_right h, ite_eq_right h1]; rfl

/-- Reversed tap address. The guarded subtraction does not wrap for a prefix
    shorter than the lookahead. -/
def read64 (K : ℕ) (st : RingState) (q j : ℕ) : ℤ :=
  let last := UInt64.ofNat q + UInt64.ofNat K
  let back := UInt64.ofNat (2*K-j)
  if last < back then 0 else ringSampleAt K st (last-back).toNat

/-- Every ready window: `end−back` equals the old mathematical address
    `q+j−K`, including the branch for negative addresses. No `q+j` in u64. -/
theorem read64_eq {K q j : ℕ} (st : RingState) (hk : K ≤ 128)
    (hq : q+K < 2^64) (hj : j ∈ taps K) : read64 K st q j = ringTap K st q j := by
  have hj' : j < 2*K+1 := mem_range.mp hj
  let last := UInt64.ofNat q + UInt64.ofNat K
  let back := UInt64.ofNat (2*K-j)
  have he : last.toNat = q+K := by
    unfold last
    rw [UInt64.toNat_add, UInt64.toNat_ofNat', UInt64.toNat_ofNat',
      Nat.mod_eq_of_lt (by omega : q < 2^64), Nat.mod_eq_of_lt (by omega : K < 2^64),
      Nat.mod_eq_of_lt hq]
  have hb : back.toNat = 2*K-j := by
    unfold back; rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  change (if last < back then 0 else ringSampleAt K st (last-back).toNat) = _
  by_cases h : last < back
  · rw [ite_eq_left h, ringTap, ite_eq_left (by rw [UInt64.lt_iff_toNat_lt] at h; omega)]
  · have hs := Nat.le_of_not_gt (mt UInt64.lt_iff_toNat_lt.mpr h)
    have hle : back ≤ last := UInt64.le_iff_toNat_le.mpr hs
    rw [ite_eq_right h, UInt64.toNat_sub_of_le _ _ hle, he, hb, ringTap,
      ite_eq_right (by omega : ¬ q+j < K), show q+K-(2*K-j) = q+j-K by omega]

/-- The oldest sample in a live window has age at most 256. The intermediate
    ring-position sum fits even a 32-bit usize before the modulo. -/
theorem live_address {K q j : ℕ} (x : ℕ → ℤ) (hk : K ≤ 128) (hj : j ∈ taps K)
    (h : 2*K-j ≤ q+K) :
    let st := ringAfter K x (q+K+1)
    let g := q+K-(2*K-j)
    st.count - 1 - g ≤ 256 ∧ st.pos + (2*K+1) ≤ 513 ∧
    1 + (st.count - 1 - g) ≤ st.pos + (2*K+1) := by
  have h1 := ring_cursor K x (q+K+1)
  have hj' : j < 2*K+1 := mem_range.mp hj
  dsimp only
  omega

/-- The prechecked count numerator, including the ceil correction, fits u128. -/
theorem ready_numerator_safe {K u d count : ℕ} (hu : u ≤ 2048) (hd : d ≤ 4294967295)
    (hc : count < 2^64) : (count-K)*u+d < 2^128 := by
  have hh := Nat.mul_le_mul (show count-K ≤ 18446744073709551615 by omega) hu
  omega

end Fir
