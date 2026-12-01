import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

namespace BohemianHeight

def signs : List ℤ := [-1, 0, 1]

def coeffs (a b c d : ℤ) : List ℤ :=
  [a^4-3*a^2*b+2*a*c+b^2-d, -4*a^3+6*a*b-2*c, 6*a^2-3*b, -4*a, 1]

/-- The order-four formula agrees with expanding the Hessenberg recurrence. -/
theorem order_four (a b c d z : ℤ) :
    (z-a)^4 - 3*b*(z-a)^2 - 2*c*(z-a) + b^2-d =
    (a^4-3*a^2*b+2*a*c+b^2-d) + (-4*a^3+6*a*b-2*c)*z +
      (6*a^2-3*b)*z^2 + (-4*a)*z^3 + z^4 := by ring

def peak (p : List ℤ) : ℕ × ℕ :=
  p.zipIdx.foldl (fun best item =>
    if best.1 ≤ item.1.natAbs then (item.1.natAbs, item.2) else best) (0,0)

def census : List (ℕ × ℕ) := signs.flatMap fun a => signs.flatMap fun b =>
  signs.flatMap fun c => signs.map fun d => peak (coeffs a b c d)

def bins : List (ℕ × ℕ) := [(1,4),(2,1),(3,2),(4,3),(6,2),(9,2),(10,1),(12,1)]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 1500000 in
theorem four_by_four_census : bins.map (fun bin => census.count bin) =
    [3,6,18,18,18,6,6,6] ∧ census.length = 81 := by decide

/-- Algebraic form of the Gaussian peak correction, isolating the lattice distance. -/
theorem complete_peak_square (v w c delta fourth pref : ℝ) :
    3*v*fourth - 5*w^2 - 12*v^2*pref - 12*v^2*(c-delta)^2 + 12*v*w*(c-delta) =
    3*v*fourth - 2*w^2 - 12*v^2*pref - 3*(2*v*(delta-c)+w)^2 := by ring

end BohemianHeight
