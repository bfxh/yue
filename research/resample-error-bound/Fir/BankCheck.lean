module

public import Fir.Chebyshev

@[expose] public section

noncomputable section
open Real Finset
namespace Fir

/-- Integer autocorrelation lags 1,...,N−1 (lag zero is `energy0`). -/
def lags : List ℤ → List ℤ
  | [] => []
  | a :: xs => combine (times a xs) (lags xs)

def energy0 : List ℤ → ℤ
  | [] => 0
  | a :: xs => a*a + energy0 xs

/-- Clear the denominator d in 2 cos ω = 2(b + r cos θ)/d. -/
def sweep (b r : ℤ) (p : List ℤ) := combine (times (2*b) p) (times r (adjacent p))

def backward (b r d : ℤ) : List ℤ → ℤ × List ℤ × List ℤ
  | [] => (1, [], [])
  | a :: xs =>
    let (s, p, q) := backward b r d xs
    (d*s, combine [d*s*a] (combine (sweep b r p) (times (-d) q)), times d p)

/-- Compute an integer upper certificate for |power − goal| ≤ tolerance/den. -/
def powerOK (b r d goal tolerance den : ℤ) (xs : List ℤ) : Bool :=
  let (s,p,q) := backward b r d (lags xs)
  let w := combine [d*s*(energy0 xs-goal)] (combine (sweep b r p) (times (-2*d) q))
  decide (0 < d*s ∧ 0 < den ∧ den * mass w ≤ tolerance * (d*s))

def weighted (u : ℤ) : ℤ → List ℤ → List ℤ
  | _, [] => []
  | w, a :: xs => (w*a) :: weighted u (w+u) xs

def passOK (u K d ripple slope : ℕ) (p : ℕ) (xs : List ℤ) : Bool :=
  let h : ℤ := 1073741824
  decide (xs.length = 2*K+1 ∧ xs.sum = h) &&
    powerOK 1 (d-1 : ℤ) d (h*h) (h*h) ripple xs &&
    powerOK 1 (d-1 : ℤ) d 0 ((u*h)*(u*h)) ((slope:ℤ)*slope)
      (weighted u (-((u:ℤ)*K)-p) xs)

def stopOK (xs : List ℤ) : Bool :=
  powerOK (-1023) 1 1024 0 (1073741824*1073741824) 10000 xs

end Fir
