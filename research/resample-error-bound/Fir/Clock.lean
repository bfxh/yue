module

public import Fir.Ring

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Prefix counts and ordered emission traces. The pair `(t,n)` denotes the
    number of pushes (including flush zeros) when output n is actually read. -/

def frontier (K u d t : ℕ) := ((t-K)*u+d-1)/d
def finalCount (u d L : ℕ) := (L*u+d-1)/d
def due (K u d n : ℕ) := center u d n + K + 1

/-- Match the count precheck to the loop guard, including a short prefix. -/
theorem clock_guard {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (K t n : ℕ) :
    n < frontier K u d t ↔ center u d n + K < t := by
  rw [frontier, Nat.lt_div_iff_mul_lt hd, center,
    show (t-K)*u+d-1-(d-1) = (t-K)*u by omega, ← Nat.div_lt_iff_lt_mul hu]
  exact (show ∀ q : ℕ, q < t-K ↔ q+K < t by intro q; omega) _

/-- For positive rates, each pushed sample can only increase the ready count. -/
theorem frontier_mono {u d s t : ℕ} (hu : 0 < u) (hd : 0 < d) (K : ℕ) (h : s ≤ t) :
    frontier K u d s ≤ frontier K u d t := by
  by_contra! hn
  have hl := (clock_guard hu hd K s _).mp hn
  exact (lt_irrefl _) ((clock_guard hu hd K t _).mpr (hl.trans_le h))

/-- One push can release multiple phases but every newly emitted n has the
    same right endpoint t. Earlier frames cannot have triggered n. -/
theorem at_push {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (K t n : ℕ) :
    frontier K u d t ≤ n ∧ n < frontier K u d (t+1) ↔ due K u d n = t+1 := by
  rw [← not_lt, clock_guard hu hd, clock_guard hu hd, due]; omega

/-- A finite recursion representing the while loop. Fuel is a proof device;
    the next theorem shows the guard, not the chosen fuel, determines the list. -/
def drain (K u d t : ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if center u d n + K < t then n :: drain K u d t f (n+1) else []

/-- Once the fuel covers all ready indices the guard yields precisely the half-open output range. -/
theorem drain_exact {u d K t f n : ℕ} (hu : 0 < u) (hd : 0 < d)
    (hf : frontier K u d t ≤ n+f) :
    drain K u d t f n = List.range' n (frontier K u d t - n) := by
  induction f generalizing n with
  | zero => rw [drain, Nat.sub_eq_zero_of_le (by omega)]; rfl
  | succ f ih =>
    rw [drain]
    split
    · rename_i ha
      have hn := (clock_guard hu hd K t n).mpr ha
      have hs : frontier K u d t - n = frontier K u d t - (n+1) + 1 := by omega
      rw [ih (by omega), hs, List.range'_succ]
    · rename_i ha
      have hn := not_lt.mp (mt (clock_guard hu hd K t n).mp ha)
      rw [Nat.sub_eq_zero_of_le hn]; rfl

/-- Output cursor at the end of an actual drain. The next centre is not ready. -/
theorem drain_stops {u d K t n : ℕ} (hu : 0 < u) (hd : 0 < d)
    (hn : n ≤ frontier K u d t) :
    let after := n + (drain K u d t (frontier K u d t) n).length
    after = frontier K u d t ∧ t ≤ center u d after + K := by
  dsimp only
  rw [drain_exact hu hd (by omega), List.length_range', Nat.add_sub_of_le hn]
  exact ⟨rfl, not_lt.mp (fun h => (lt_irrefl _) ((clock_guard hu hd K t _).mpr h))⟩

def frames (K u d start : ℕ) : ℕ → List (ℕ × ℕ)
  | 0 => []
  | l+1 =>
    let t := start+l
    let next := drain K u d (t+1) (frontier K u d (t+1)) (frontier K u d t)
    frames K u d start l ++ next.map (fun n => (t+1,n))

private theorem range_join {a b c : ℕ} (hab : a ≤ b) (hbc : b ≤ c) :
    List.range' a (b-a) ++ List.range' b (c-b) = List.range' a (c-a) := by
  have h := List.range'_append_1 (s := a) (m := b-a) (n := c-b)
  rwa [Nat.add_sub_of_le hab, show b-a+(c-b)=c-a by omega] at h

/-- Actual ready calls in a chunk, in order, with their firing times. -/
theorem frames_exact {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (K start len : ℕ) :
    frames K u d start len =
      (List.range' (frontier K u d start) (frontier K u d (start+len)-frontier K u d start)).map
        (fun n => (due K u d n,n)) := by
  induction len with
  | zero => simp [frames]
  | succ l ih =>
    let t := start+l
    have ha := frontier_mono hu hd K (Nat.le_add_right start l)
    have hb := frontier_mono hu hd K (Nat.le_succ t)
    have he : (List.range' (frontier K u d t) (frontier K u d (t+1)-frontier K u d t)).map
        (fun n => (t+1,n)) = (List.range' (frontier K u d t)
        (frontier K u d (t+1)-frontier K u d t)).map (fun n => (due K u d n,n)) := by
      apply List.map_congr_left
      intro n hn
      obtain ⟨i,hi,eq⟩ := List.mem_range'.mp hn
      rw [one_mul] at eq
      rw [(at_push hu hd K t n).mp (by omega)]
    rw [frames, ih]
    rw [drain_exact hu hd (by omega), he, ← List.map_append, range_join ha hb]
    rfl

/-- Arbitrary partitions preserve both firing times and output order. -/
theorem frames_chunk {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (K t a b : ℕ) :
    frames K u d t (a+b) = frames K u d t a ++ frames K u d (t+a) b := by
  have h1 := frontier_mono hu hd K (Nat.le_add_right t a)
  have h2 := frontier_mono hu hd K (Nat.le_add_right (t+a) b)
  rw [frames_exact hu hd, frames_exact hu hd, frames_exact hu hd, ← List.map_append,
    range_join h1 h2, Nat.add_assoc]

/-- After L real pushes and K flush pushes, all indices 0,…,ceil(Lu/d)−1
    and only those indices have been emitted, exactly once and in order. -/
theorem frames_flush {u d : ℕ} (hu : 0 < u) (hd : 0 < d) (K L : ℕ) :
    frames K u d 0 L ++ frames K u d L K =
      (List.range (finalCount u d L)).map (fun n => (due K u d n,n)) := by
  have h0 : frontier K u d 0 = 0 := by
    have hn := clock_guard hu hd K 0 0
    omega
  have h := frames_chunk hu hd K 0 L K
  rw [Nat.zero_add] at h
  rw [← h, frames_exact hu hd, h0, Nat.zero_add, Nat.sub_zero, List.range_eq_range',
    frontier, Nat.add_sub_cancel, finalCount]

/-- At the final count the integer centre must lie inside the original length L. -/
theorem output_index {u d n L : ℕ} (hu : 0 < u) (hd : 0 < d) :
    n < finalCount u d L ↔ center u d n < L := by
  simpa only [frontier, Nat.sub_zero, Nat.add_zero, finalCount] using clock_guard hu hd 0 L n

end Fir
