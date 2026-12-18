module

public import Fir.Stream

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- A machine table including the signed centre update, not a precomputed ideal row. -/
def generatedBank (K u d : ℕ) : WordBank :=
  fun p => machineTable K (productF roundEven64 K u d p)

def correctedReference (K u d L : ℕ) (x : ℕ → ℤ) (n : ℕ) : ℝ :=
  clip (dot K (ringWindow K L x (center u d n))
    (normalized K (kernel K u d (phase u d n))))

variable {K u d L n : ℕ} {x : ℕ → ℤ}

/-- For each phase of a legal design, even the actual i64 intermediate
    lies strictly inside i32, and the stored row sums to 2^30 as integers. -/
theorem stored_dc {p : ℕ} (hr : LegalRow K u d p) :
    let ρ := productF roundEven64 K u d p
    |(machineAdjusted K ρ).toInt| ≤ 1879048192 ∧
      (∑ j ∈ taps K, (generatedBank K u d p j).toInt) = 1073741824 := by
  constructor
  · rw [(machine_adjusted hr.half_cap _).1]
    exact center_margin even_arithmetic hr
  · simp only [generatedBank, machine_table hr.half_cap]
    exact generated_sum even_arithmetic hr

private theorem compiled_row (h : StreamOK K u d L) (p : ℕ) :
    bankInt (generatedBank K u d) p = table K (productF roundEven64 K u d p) :=
  funext (machine_table h.half_cap _)

/-- End-to-end sample theorem. The complete list is obtained by pushing the
    real prefix then the flush zeros. Error is absolute in normalized sample
    units. The uncorrected reference incurs its own DC charge; the corrected
    reference does not. No coefficient accuracy or headroom premise. -/
theorem stream_result (h : StreamOK K u d L) (hx : InputOK L x) :
    let ys := render K u d L x (generatedBank K u d)
    ys.length = finalCount u d L ∧ ∀ n < finalCount u d L, ∃ y : ℤ,
      ys[n]? = some y ∧ |y| ≤ 1073741824 ∧
      |decode y - correctedReference K u d L x n| ≤ 1/4800 ∧
      |decode y - clip (dot K (ringWindow K L x (center u d n))
        (kernel K u d (phase u d n)))| ≤ dcErr K (kernel K u d (phase u d n)) + 1/4800 := by
  refine ⟨render_length h hx _, fun i hi => ⟨_, render_get h hx _ hi, ?_, ?_⟩⟩
  · unfold direct output clampQ
    rw [abs_le]; omega
  · rw [direct, compiled_row h]
    exact corrected_output (stream_row h i) (ring_window_bound hx _)

/-- Exact steady-state output for every signed legal constant, not just full
    scale or the zero phase. The exclusions at each end are essential. -/
theorem stream_dc (h : StreamOK K u d L) {c : ℤ} (hc : |c| ≤ 1073741824)
    (left : K ≤ center u d n) (right : center u d n + K < L) :
    (render K u d L (fun _ => c) (generatedBank K u d))[n]? = some c := by
  have hx : InputOK L (fun _ => c) := fun _ _ => hc
  have hn : n < finalCount u d L := (output_index h.up_pos h.down_pos).mpr (by omega)
  rw [render_get h hx _ hn, direct, compiled_row h]
  have he : output K (ringWindow K L (fun _ => c) (center u d n))
      (table K (productF roundEven64 K u d (phase u d n))) =
      output K (fun _ => c) (table K (productF roundEven64 K u d (phase u d n))) := by
    unfold output acc
    congr 2
    apply sum_congr rfl
    intro j hj
    have hj' := mem_range.mp hj
    rw [ringWindow, ite_eq_right (by omega), ringPadded, ite_eq_left (by omega)]
  rw [he, generated_dc (stream_row h n) hc]

/-- On any subset of actual outputs the squared error to the normalized real
    reference sums to at most |W|/4800², including the two transient edges. -/
theorem stream_energy (h : StreamOK K u d L) (hx : InputOK L x) (W : Finset ℕ)
    (hw : ∀ i ∈ W, i < finalCount u d L) :
    let ys := render K u d L x (generatedBank K u d)
    (∑ i ∈ W, |decode (ys[i]?.getD 0) - correctedReference K u d L x i|^2) ≤
      (W.card:ℝ) * (1/4800)^2 := by
  calc
    _ ≤ ∑ _i ∈ W, (1/4800:ℝ)^2 := by
      refine sum_le_sum fun i hi => ?_
      obtain ⟨y,hy,_,he,_⟩ := (stream_result h hx).2 i (hw i hi)
      rw [hy, Option.getD_some]
      exact pow_le_pow_left₀ (abs_nonneg _) he 2
    _ = _ := by rw [sum_const, nsmul_eq_mul]

end Fir
