module

public import Fir.BankCheck

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- The slope and stop limits are rational. DC and row length are checked too. -/
def downTest (p : ℕ) (xs : List ℤ) : Prop :=
  passOK 147 32 8 2000 225 p xs = true ∧ stopOK xs = true
def upTest (p : ℕ) (xs : List ℤ) : Prop :=
  passOK 160 16 16 600 70 p xs = true

/-- Indexed induction binds the certificate to the order of rows, so a duplicated
    or permuted phase cannot silently inherit another phase’s derivative check. -/
inductive Checked (P : ℕ → List ℤ → Prop) : ℕ → List (List ℤ) → Prop where
  | nil (n) : Checked P n []
  | cons {n row rows} : P n row → Checked P (n+1) rows → Checked P n (row::rows)

def rowAt (rows : List (List ℤ)) (p : ℕ) : List ℤ := rows[p]?.getD []

theorem checked_at {P : ℕ → List ℤ → Prop} {rows : List (List ℤ)} {n : ℕ}
    (h : Checked P n rows) {p : ℕ} (hp : p < rows.length) : P (n+p) (rowAt rows p) := by
  induction h generalizing p with
  | nil => simp at hp
  | @cons n row rows head _ ih =>
    cases p with
    | zero => simpa [rowAt] using head
    | succ p =>
      have hp' : p < rows.length := by simpa using hp
      simpa [rowAt, Nat.add_assoc, Nat.add_comm 1] using ih hp'

end Fir
