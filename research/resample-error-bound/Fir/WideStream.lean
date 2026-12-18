module

public import Fir.Pipeline
public import Fir.Wideband
public import Fir.Images
public import Fir.Upsample

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! Frozen-table spectral route. This route is independent of the real-valued
    generator and exposes exactly which finite integer rows the runtime must use. -/

def fits32 (rows : List (List ℤ)) :=
  rows.all fun row => row.all fun z => decide (-2147483648 ≤ z ∧ z < 2147483648)

def bankWords (rows : List (List ℤ)) : WordBank :=
  fun p j => Int32.ofInt ((rowAt rows p)[j]?.getD 0)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 1600000 in
/-- The two certified asymmetric bank literals fit storage without truncation. -/
theorem banks_fit : fits32 downBank = true ∧ fits32 upBank = true := by
  decide +kernel

variable {ι : Type*} {I : Finset ι} {t : ι → WideTone} {rows : List (List ℤ)}
  {K L u d n : ℕ}

private theorem read_bank (h : fits32 rows = true) (p j : ℕ) :
    bankInt (bankWords rows) p j = (rowAt rows p)[j]?.getD 0 := by
  apply Int32.toInt_ofInt_of_le
  all_goals
    unfold rowAt
    cases hp : rows[p]? with
    | none => simp
    | some r =>
      rw [Option.getD_some]
      have hr := List.all_eq_true.mp h _ (List.mem_of_getElem? hp)
      cases hj : r[j]? with
      | none => norm_num
      | some v =>
        have hh : -2147483648 ≤ v ∧ v < 2147483648 :=
          of_decide_eq_true (List.all_eq_true.mp hr _ (List.mem_of_getElem? hj))
        rw [Option.getD_some]; omega

/-- Samples on [0,L); comparison with the infinite ideal still charges the
    actual missing values, even when the ring was never filled. -/
def supportQ (L : ℕ) (f : ℤ → ℂ) (i : ℕ) := wideRounded (Ico 0 (L:ℤ)) f i

private theorem signed_window (f : ℤ → ℂ) (K u d L n : ℕ) :
    ringWindow K L (supportQ L f) (center u d n) =
      wideRounded (Ico 0 (L:ℤ)) f ∘ wideIndex K u d n := by
  funext j
  let q := center u d n
  change (if q+j < K then (0:ℤ) else ringPadded L (supportQ L f) (q+j-K)) =
    wideRounded (Ico 0 (L:ℤ)) f ((q:ℤ) + j - K)
  by_cases h : q+j < K
  · rw [ite_eq_left h, wideRounded, ite_eq_right (by rw [mem_Ico]; omega)]
  · rw [ite_eq_right h, ← Int.natCast_add, ← Int.natCast_sub (Nat.le_of_not_gt h), ringPadded]
    split
    · rfl
    · rw [wideRounded, ite_eq_right (by rw [mem_Ico]; omega)]

/-- The scheduled fixed-width stream, after *both* zero-padded edges, for any
    finite mixture certified on the stored rows. No orthogonality is assumed. -/
theorem wide_stream (h : StreamOK K u d L) (hf : fits32 rows = true)
    (ht : WideCertified rows K u d I t) (hx : ∀ l ∈ Ico 0 (L:ℤ), |(wideInput I t l).re| ≤ 1)
    (hn : n < finalCount u d L) :
    ∃ y : ℤ, (render K u d L (supportQ L (wideInput I t)) (bankWords rows))[n]? = some y ∧
      |decode y - clip (wideIdeal u d n I t).re| ≤ wideBudget I t +
        wideCharge rows K u d n (wideResidual (Ico 0 (L:ℤ)) (wideInput I t)) + unitErr := by
  have hr := wide_rounded_output ht n (Ico 0 (L:ℤ)) hx
  have hu : InputOK L (supportQ L (wideInput I t)) := fun i _ => hr.1 i
  refine ⟨_, render_get h hu _ hn, ?_⟩
  rw [direct, signed_window, show bankInt (bankWords rows) (phase u d n) = wideRow rows u d n
    from funext (read_bank hf _)]
  exact hr.2

/-- No spectral assumptions left to supply other than membership of each tone
    in a certified band. Arbitrary mixtures of pass and stop tones are allowed. -/
theorem down_mixture (band : ∀ i ∈ I,
    (|(t i).ω| ≤ 3*π/4 ∧ (t i).b = 1 ∧ (t i).ε = 1/80) ∨
    (63*π/64 ≤ |(t i).ω| ∧ |(t i).ω| ≤ π ∧ (t i).b = 0 ∧ (t i).ε = 1/100)) :
    WideCertified downBank 32 147 160 I t := by
  intro i hi
  rcases band i hi with ⟨hw,hb,he⟩ | ⟨hl,hu,hb,he⟩
  · rw [hb,he]; exact down_scheduled hw
  · rw [hb,he]; exact (down_folded_stop hl hu).2

/-- Each pass tone of the upsampling design may have arbitrary complex phase. -/
theorem up_mixture (band : ∀ i ∈ I,
    |(t i).ω| ≤ 5*π/6 ∧ (t i).b = 1 ∧ (t i).ε = 1/24) :
    WideCertified upBank 16 160 147 I t := by
  intro i hi
  obtain ⟨hw,hb,he⟩ := band i hi
  rw [hb,he]; exact up_scheduled hw

end Fir
