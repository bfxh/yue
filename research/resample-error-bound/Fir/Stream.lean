module

public import Fir.Clock
public import Fir.Counter
public import Fir.Machine
public import Fir.NoClamp

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! A successful complete stream consists of L real pushes and K tail zeros.
    The count and row constraints correspond to successful Rust prechecks;
    per-call slice lengths and successful allocation live outside this semantics. -/

structure StreamOK (K u d L : ℕ) : Prop where
  half_min : 1 ≤ K
  half_cap : K ≤ 128
  up_pos : 0 < u
  up_cap : u ≤ 2048
  down_pos : 0 < d
  down_cap : d ≤ 4294967295
  input_fits : L + K < 2^64
  output_fits : finalCount u d L < 2^64

def InputOK (L : ℕ) (x : ℕ → ℤ) : Prop := ∀ i < L, |x i| ≤ 1073741824
abbrev WordBank := ℕ → ℕ → Int32
def bankInt (bank : WordBank) (p j : ℕ) := (bank p j).toInt

/-- Read from the actual storage layout using the right endpoint, sign extend
    both operands, accumulate in signed 128 bits, round and saturate. -/
def wordAt (K : ℕ) (bank : WordBank) (st : RingState) (q p : ℕ) : Int32 :=
  machineOutput K (fun j => Int32.ofInt (read64 K st q j))
    (fun j => Int32.ofInt (ringFlat K (bankInt bank) (p*(2*K+1)+j)))

/-- `none` denotes a failed readiness check, never substituted by a zero sample. -/
def fire (K u d L : ℕ) (x : ℕ → ℤ) (bank : WordBank) (e : ℕ × ℕ) : Option ℤ :=
  let st := ringAfter K (ringPadded L x) e.1
  let ready := (next128 K u d e.2 st.count).map (fun w => (w.1.toNat,w.2))
  ready.map fun qp => (wordAt K bank st qp.1 qp.2).toInt

def attempts (K u d L : ℕ) (x : ℕ → ℤ) (bank : WordBank) : List (Option ℤ) :=
  (frames K u d 0 L ++ frames K u d L K).map (fire K u d L x bank)

def render (K u d L : ℕ) (x : ℕ → ℤ) (bank : WordBank) : List ℤ :=
  (attempts K u d L x bank).filterMap id

def direct (K u d L : ℕ) (x : ℕ → ℤ) (bank : WordBank) (n : ℕ) :=
  output K (ringWindow K L x (center u d n)) (bankInt bank (phase u d n))

variable {K u d L : ℕ} {x : ℕ → ℤ}

/-- Every scheduled remainder is a legal phase; no coprimality is needed. -/
theorem stream_row (h : StreamOK K u d L) (n : ℕ) : LegalRow K u d (phase u d n) :=
  ⟨Nat.mod_lt _ h.up_pos, h.up_cap, h.down_pos, h.down_cap, h.half_cap⟩

/-- All loop tests through the final nonready sentinel fit, not just the
    tests that emit a sample. Reaching the sentinel does not increment it. -/
theorem stream_test (h : StreamOK K u d L) {t n : ℕ} (ht : t ≤ L+K)
    (hn : n ≤ frontier K u d t) :
    (next128 K u d n t).map (fun w => (w.1.toNat,w.2)) =
      if n < frontier K u d t then some (center u d n, phase u d n) else none := by
  have he := frontier_mono h.up_pos h.down_pos K ht
  have hh : frontier K u d (L+K) = finalCount u d L := by rw [frontier,Nat.add_sub_cancel,finalCount]
  rw [hh] at he
  rw [next128_exact h.half_cap h.up_cap h.down_cap ((hn.trans he).trans_lt h.output_fits)
    (ht.trans_lt h.input_fits)]
  simp only [clock_guard h.up_pos h.down_pos]

/-- The bounded address and fixed-width MAC reproduce a zero-extended history
    window, for every full signed-32 coefficient bank and legal input prefix. -/
theorem word_window {t q p : ℕ} (bank : WordBank) (hk : K ≤ 128)
    (hx : InputOK L x) (ht : t = q+K+1) (htw : t < 2^64) :
    (wordAt K bank (ringAfter K (ringPadded L x) t) q p).toInt =
      output K (ringWindow K L x q) (bankInt bank p) := by
  rw [wordAt, machine_output hk, output, output, acc, acc]
  congr 2
  refine sum_congr rfl (fun j hj => ?_)
  simp only [Function.comp_apply, read64_eq _ hk (by omega : q+K < 2^64) hj,
    ring_window x ht hj, ring_flat_get (bankInt bank) p hj, bankInt, Int32.ofInt_toInt]
  have hs := abs_le.mp (ring_window_bound hx q j hj)
  rw [Int32.toInt_ofInt_of_le (by omega) (by omega)]

/-- At every scheduled event the readiness guard succeeds; the result is
    exactly the full-history dot product for the prescribed centre and phase. -/
theorem fire_due (h : StreamOK K u d L) (hx : InputOK L x) (bank : WordBank)
    {n : ℕ} (hn : n < finalCount u d L) :
    fire K u d L x bank (due K u d n,n) = some (direct K u d L x bank n) := by
  have hq := (output_index h.up_pos h.down_pos).mp hn
  have ht : due K u d n ≤ L+K := by unfold due; omega
  have he : n < frontier K u d (due K u d n) :=
    (clock_guard h.up_pos h.down_pos _ _ _).mpr (Nat.lt_succ_self _)
  simp only [fire, (ring_cursor _ _ _).1, stream_test h ht he.le, ite_eq_left he, Option.map_some]
  exact congrArg some (word_window bank h.half_cap hx rfl (ht.trans_lt h.input_fits))

/-- All successful push/drain/flush calls, not a separate ideal clock. The
    exact ordered list has no missing frames and no duplicated indices. -/
theorem attempts_exact (h : StreamOK K u d L) (hx : InputOK L x) (bank : WordBank) :
    attempts K u d L x bank = (List.range (finalCount u d L)).map
      (fun n => some (direct K u d L x bank n)) := by
  rw [attempts, frames_flush h.up_pos h.down_pos, List.map_map]
  exact List.map_congr_left fun _ hn => fire_due h hx bank (List.mem_range.mp hn)

/-- For a valid stream and any i32 bank, render equals the ordered list of full-history outputs. -/
theorem render_exact (h : StreamOK K u d L) (hx : InputOK L x) (bank : WordBank) :
    render K u d L x bank = (List.range (finalCount u d L)).map (direct K u d L x bank) := by
  rw [render, attempts_exact h hx]
  simp [List.filterMap_map]

/-- Successful process plus flush emits exactly ceil(Lu/d) samples, even when L < K. -/
theorem render_length (h : StreamOK K u d L) (hx : InputOK L x) (bank : WordBank) :
    (render K u d L x bank).length = finalCount u d L := by
  rw [render_exact h hx, List.length_map, List.length_range]

/-- Each n below the final count is present, not an out-of-range read or default value. -/
theorem render_get (h : StreamOK K u d L) (hx : InputOK L x) (bank : WordBank)
    {n : ℕ} (hn : n < finalCount u d L) :
    (render K u d L x bank)[n]? = some (direct K u d L x bank n) := by
  rw [render_exact h hx, List.getElem?_map, List.getElem?_range hn]; rfl

end Fir
