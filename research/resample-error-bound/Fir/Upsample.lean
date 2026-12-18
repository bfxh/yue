module

public import Fir.Scheduled
public import Fir.Bank160

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

set_option maxRecDepth 4096 in
private theorem up_test {p : ℕ} (hp : p < 160) : upTest p (rowAt upBank p) := by
  have hl : upBank.length = 160 := by decide +kernel
  have hi := checked_at up_checked (show p < upBank.length by rw [hl]; exact hp)
  rw [Nat.zero_add] at hi
  exact hi

/-- Default 44.1→48 kHz, all 160 phases. 18.375 kHz inclusive. Ripple, derivative,
    nonvanishing response, phase slope and complex error on the whole band. -/
theorem up_all_phases {ω : ℝ} (hw : |ω| ≤ 5*π/6) (p : ℕ) (hp : p < 160) :
    WithinPass 16 (frac 160 p) (rowAt upBank p) ω (1/1100) 70 (1/24) :=
  up_pass_row (up_test hp) hw

/-- Uniform complex error and all demodulated error bins, no extra phase-count
    factor. `rate_output` applies to the rounded and clipped result. -/
theorem up_scheduled {ω : ℝ} (hw : |ω| ≤ 5*π/6) :
    RateBound upBank 16 160 147 ω 1 (1/24) :=
  certify_rate (by decide) fun p hp => (up_all_phases hw p hp).1

end Fir
