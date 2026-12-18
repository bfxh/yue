module

public import Fir.WideStream
public import Fir.Control

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-! General analytic route, not dependent on any frozen constants. The storage
    list is finite; all index conversions below use actual scheduled bounds. -/

def designRows (K u d : ℕ) : List (List ℤ) :=
  (List.range u).map fun p => (List.range (2*K+1)).map (bankInt (generatedBank K u d) p)

def designPeak (K u d : ℕ) (hu : 0 < u) (b : ℂ) (v r : ℝ) : ℝ :=
  (range u).sup' ⟨0,mem_range.mpr hu⟩ fun p =>
    E K (frac u p) (normalized K (kernel K u d p)) b v r

variable {K u d L p j : ℕ}

/-- For p < u and j ≤ 2K, serializing and looking up a row preserves its signed value. -/
theorem design_get (d : ℕ) (hp : p < u) (hj : j ∈ taps K) :
    (rowAt (designRows K u d) p)[j]?.getD 0 = bankInt (generatedBank K u d) p j := by
  have h := mem_range.mp hj
  simp only [rowAt, designRows, List.getElem?_map, List.getElem?_range hp, Option.map_some,
    Option.getD_some, List.getElem?_range h]

/-- All serialized machine coefficients are exact signed 32-bit integers. -/
theorem design_fits (K u d : ℕ) : fits32 (designRows K u d) = true := by
  rw [fits32, List.all_eq_true]
  intro row hr
  obtain ⟨p,_,rfl⟩ := List.mem_map.mp hr
  rw [List.all_eq_true]
  intro y hy
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp hy
  rw [decide_eq_true_eq]
  exact ⟨Int32.le_toInt _, Int32.toInt_lt _⟩

/-- The finite row lookup and the generator agree on every tap the hardware
    actually consumes, so reconstructing a bank does not change the stream. -/
theorem design_render (h : StreamOK K u d L) {x : ℕ → ℤ} (hx : InputOK L x) :
    render K u d L x (bankWords (designRows K u d)) = render K u d L x (generatedBank K u d) := by
  rw [render_exact h hx, render_exact h hx]
  apply List.map_congr_left
  intro n _
  unfold direct output acc
  congr 2
  apply sum_congr rfl
  intro i hi
  simp only [bankInt, bankWords, design_get d (stream_row h n).phase_lt hi, Int32.ofInt_toInt]

/-- Every legal ratio, actual calculated integer table, no hypothesis on
    centre headroom or tap errors. Peak is a finite supremum of analytic cells. -/
theorem design_rate (h : StreamOK K u d L) {ω v r : ℝ} (b : ℂ)
    (hr : r*((K:ℝ)+1) ≤ 1) (hw : |ω-v| ≤ r) :
    RateBound (designRows K u d) K u d ω b (1/4800 + designPeak K u d h.up_pos b v r) := by
  refine certify_rate h.up_pos fun p hp => ?_
  have legal : LegalRow K u d p := ⟨hp,h.up_cap,h.down_pos,h.down_cap,h.half_cap⟩
  have eq : H K (frac u p) (coeff (rowAt (designRows K u d) p)) ω =
      H K (frac u p) (decode ∘ table K (productF roundEven64 K u d p)) ω := by
    apply sum_congr rfl
    intro j hj
    rw [term, term, coeff, design_get d hp hj, bankInt, generatedBank, machine_table h.half_cap]
    rfl
  rw [eq]
  exact (corrected_band legal b hr hw).trans (add_le_add le_rfl
    (le_sup' (fun p => E K (frac u p) (normalized K (kernel K u d p)) b v r) (mem_range.mpr hp)))

variable {ι : Type*} {I : Finset ι} {t : ι → WideTone}

/-- The decoded error relative to the clipped real ideal under finite support. -/
def charged (rows : List (List ℤ)) (K u d L n : ℕ) (I : Finset ι) (t : ι → WideTone) :=
  wideBudget I t + wideCharge rows K u d n (wideResidual (Ico 0 (L:ℤ)) (wideInput I t)) + unitErr

/-- Whole output energy after rounding and saturation for the frozen or
    computed table. The sum on the right counts boundary errors individually. -/
theorem wide_stream_energy {rows : List (List ℤ)} (h : StreamOK K u d L)
    (hf : fits32 rows = true) (ht : WideCertified rows K u d I t)
    (hx : ∀ l ∈ Ico 0 (L:ℤ), |(wideInput I t l).re| ≤ 1)
    (W : Finset ℕ) (hw : ∀ n ∈ W, n < finalCount u d L) :
    let ys := render K u d L (supportQ L (wideInput I t)) (bankWords rows)
    (∑ n ∈ W, |decode (ys[n]?.getD 0) - clip (wideIdeal u d n I t).re|^2) ≤
      ∑ n ∈ W, (charged rows K u d L n I t)^2 := by
  refine sum_le_sum fun n hn => ?_
  obtain ⟨y,hy,he⟩ := wide_stream h hf ht hx (hw _ hn)
  rw [hy, Option.getD_some]
  exact pow_le_pow_left₀ (abs_nonneg _) he 2

/-- General end-to-end finite-spectrum result. The only frequency premises
    specify cells and their explicit budgets, never measured frequency gains. -/
theorem design_energy (h : StreamOK K u d L) (v r : ι → ℝ)
    (cells : ∀ i ∈ I, r i*((K:ℝ)+1) ≤ 1 ∧ |(t i).ω - v i| ≤ r i ∧
      (t i).ε = 1/4800 + designPeak K u d h.up_pos (t i).b (v i) (r i))
    (hx : ∀ l ∈ Ico 0 (L:ℤ), |(wideInput I t l).re| ≤ 1)
    (W : Finset ℕ) (hw : ∀ n ∈ W, n < finalCount u d L) :
    let ys := render K u d L (supportQ L (wideInput I t)) (generatedBank K u d)
    (∑ n ∈ W, |decode (ys[n]?.getD 0) - clip (wideIdeal u d n I t).re|^2) ≤
      ∑ n ∈ W, (charged (designRows K u d) K u d L n I t)^2 := by
  have ht : WideCertified (designRows K u d) K u d I t := by
    intro i hi
    obtain ⟨hr,hw',he⟩ := cells i hi
    rw [he]; exact design_rate h _ hr hw'
  have hi : InputOK L (supportQ L (wideInput I t)) :=
    fun i _ => (wide_rounded_output ht 0 (Ico 0 (L:ℤ)) hx).1 i
  have he := wide_stream_energy h (design_fits K u d) ht hx W hw
  dsimp only at he
  rw [design_render h hi] at he
  exact he

end Fir
