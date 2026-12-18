module

public import Fir.Scheduled
public import Fir.Bank147

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

set_option maxRecDepth 4096 in
private theorem down_test {p : ℕ} (hp : p < 147) : downTest p (rowAt downBank p) := by
  have hl : downBank.length = 147 := by decide +kernel
  have hi := checked_at down_checked (show p < downBank.length by rw [hl]; exact hp)
  rw [Nat.zero_add] at hi
  exact hi

/-- Default 48→44.1 kHz, all 147 phases. 18 kHz inclusive. Ripple, derivative,
    nonvanishing response, phase slope and complex error on the whole band. -/
theorem down_all_phases {ω : ℝ} (hw : |ω| ≤ 3*π/4) (p : ℕ) (hp : p < 147) :
    WithinPass 32 (frac 147 p) (rowAt downBank p) ω (1/3900) 225 (1/80) :=
  down_pass_row (down_test hp) hw

/-- Uniform complex error and all demodulated error bins, no extra phase-count
    factor. `rate_output` applies to the rounded and clipped result. -/
theorem down_scheduled {ω : ℝ} (hw : |ω| ≤ 3*π/4) :
    RateBound downBank 32 147 160 ω 1 (1/80) :=
  certify_rate (by decide) fun p hp => (down_all_phases hw p hp).1

/-- Folded stop tones at |f| in [23.625,24] kHz: every phase, time and
    normalized carrier image is bounded by 0.01 in linear amplitude. -/
theorem down_folded_stop {ω : ℝ} (lo : 63*π/64 ≤ |ω|) (hi : |ω| ≤ π) :
    π < |ω*160/147| ∧ RateBound downBank 32 147 160 ω 0 (1/100) := by
  constructor
  · rw [abs_div, abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 160),
      abs_of_pos (by norm_num : (0:ℝ) < 147)]
    linarith [Real.pi_pos]
  · refine certify_rate (by decide) (fun p hp => ?_)
    rw [sub_zero]; exact down_stop_row (down_test hp) lo hi

end Fir
