module

public import Fir.Pipeline

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Ceil-dividing a u128 product via quotient semantics of (A+d−1)/d.
    The code under test uses `div_ceil`; no signed values are involved. -/
def countWord (K u d t : ℕ) :=
  let D := BitVec.ofNat 128 d
  let A := BitVec.ofNat 128 (t-K) * BitVec.ofNat 128 u
  ((A + D - (1 : BitVec 128)) / D).toNat

/-- The u128 ceiling count agrees with the natural count for u64 prefixes and the legal rate caps. -/
theorem count_exact {K u d t : ℕ} (hu : u ≤ 2048) (hd : 0 < d) (hm : d ≤ 4294967295)
    (ht : t < 2^64) : countWord K u d t = frontier K u d t := by
  have hs := ready_numerator_safe (K := K) hu hm ht
  let D := BitVec.ofNat 128 d
  let A := BitVec.ofNat 128 (t-K) * BitVec.ofNat 128 u
  have he : D.toNat = d := by rw [show D = _ from rfl, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have ha : A.toNat = (t-K)*u := by
    unfold A; rw [BitVec.toNat_mul, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : t-K < 2^128), Nat.mod_eq_of_lt (by omega : u < 2^128),
      Nat.mod_eq_of_lt (by omega)]
  have hh : (A+D).toNat = (t-K)*u+d := by rw [BitVec.toNat_add, ha, he, Nat.mod_eq_of_lt hs]
  have h1 : (1:BitVec 128).toNat = 1 := by decide
  have hv : (1:BitVec 128) ≤ A+D := by rw [BitVec.le_def, h1, hh]; omega
  change ((A+D-1) / D).toNat = _
  rw [BitVec.toNat_udiv, BitVec.toNat_sub_of_le hv, hh, h1, he, frontier]

variable {K u d L : ℕ}

/-- After successful final prechecks every intermediate count and every
    actually performed increment is representable, even if the sentinel is huge. -/
theorem cursor_safe (h : StreamOK K u d L) {t : ℕ} (ht : t ≤ L+K) :
    countWord K u d t = frontier K u d t ∧ frontier K u d t < 2^64 ∧
    (∀ n < frontier K u d t, n+1 < 2^64) ∧ (t < L+K → t+1 < 2^64) := by
  have hf := frontier_mono h.up_pos h.down_pos K ht
  rw [show frontier K u d (L+K) = finalCount u d L by rw [frontier,Nat.add_sub_cancel,finalCount]] at hf
  have hw := hf.trans_lt h.output_fits
  exact ⟨count_exact h.up_cap h.down_pos h.down_cap (ht.trans_lt h.input_fits), hw,
    fun n hn => lt_of_le_of_lt hn hw, fun hx => lt_of_le_of_lt hx h.input_fits⟩

/-- Every coefficient access fits a 32-bit usize and is inside the table,
    whose largest possible valid entry count is 2048·257 = 526336. -/
theorem coefficient_bounds (h : StreamOK K u d L) (n : ℕ) {j : ℕ} (hj : j ∈ taps K) :
    phase u d n * (2*K+1) + j < u*(2*K+1) ∧ u*(2*K+1) ≤ 526336 := by
  have hh := h.half_cap
  have hj' := mem_range.mp hj
  have hp := Nat.mul_le_mul_right (2*K+1) (Nat.succ_le_of_lt (stream_row h n).phase_lt)
  rw [Nat.succ_mul] at hp
  exact ⟨by omega, Nat.mul_le_mul h.up_cap (show 2*K+1 ≤ 257 by omega)⟩

/-- A call emits exactly the preflight difference. In particular, a capacity
    satisfying the Rust check is never exhausted before the last write. -/
theorem block_capacity (h : StreamOK K u d L) (t a : ℕ) :
    (frames K u d t a).length = frontier K u d (t+a) - frontier K u d t := by
  rw [frames_exact h.up_pos h.down_pos, List.length_map, List.length_range']

def blockTrace (K u d : ℕ) : ℕ → List ℕ → List (ℕ × ℕ)
  | _, [] => []
  | t, a::as => frames K u d t a ++ blockTrace K u d (t+a) as

/-- A finite list of chunk lengths, including zeros, yields the same timestamped trace as its sum. -/
theorem blocks_join (h : StreamOK K u d L) (t : ℕ) (lengths : List ℕ) :
    blockTrace K u d t lengths = frames K u d t lengths.sum := by
  induction lengths generalizing t with
  | nil => rfl
  | cons a as ih => rw [blockTrace, ih, List.sum_cons, frames_chunk h.up_pos h.down_pos]

/-- Any number of blocks, including empty ones, followed by the K flush
    pushes, produces exactly the specified list of words. -/
theorem blocks_result (h : StreamOK K u d L) {x : ℕ → ℤ} (hx : InputOK L x) (bank : WordBank)
    (lengths : List ℕ) (hl : lengths.sum = L) :
    ((blockTrace K u d 0 lengths ++ frames K u d L K).map (fire K u d L x bank)) =
      (List.range (finalCount u d L)).map (fun n => some (direct K u d L x bank n)) := by
  rw [blocks_join h, hl]; exact attempts_exact h hx bank

end Fir
