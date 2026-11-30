import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

namespace LatticeGluing

def det2 (a b c d : ℤ) := a * d - b * c

theorem rebase_minor (a b c d : ℤ) :
    det2 (-a) (-b) (c-a) (d-b) = -det2 a b c d := by
  unfold det2
  ring

theorem scaled_minor (a b c d m n : ℤ) :
    det2 (m*a) (m*b) (n*c) (n*d) = m*n*det2 a b c d := by
  unfold det2
  ring

theorem triangle_ratios (x y z a b c : ℚ) (hx : x ≠ 0) (hy : y ≠ 0)
    (h1 : x*y*a = x*z*b) (h2 : x*y*a = y*z*c) :
    y*a = z*b ∧ x*a = z*c := by
  constructor
  · apply mul_left_cancel₀ hx
    linear_combination h1
  · apply mul_left_cancel₀ hy
    linear_combination h2

/-- Rational compatibility along a single triangle. -/
theorem composed_relation (x y z u v g : ℚ) :
    (x - u*y)/g + u*((y-v*z)/g) = (x-u*v*z)/g := by
  ring

inductive Walk {V : Type*} (edge : V → V → Prop) : V → V → Prop
  | here (v : V) : Walk edge v v
  | step {a b c : V} : Walk edge a b → edge b c → Walk edge a c

/-- Matching edge ratios on a connected propagation graph fix a single scale. -/
theorem propagate_lengths {V : Type*} {edge : V → V → Prop}
    (l m : V → ℚ) (positive : ∀ i, m i ≠ 0)
    (ratio : ∀ i j, edge i j → l i * m j = l j * m i)
    {a b : V} (path : Walk edge a b) : l a / m a = l b / m b := by
  induction path with
  | here => rfl
  | step _ e ih =>
    exact ih.trans ((div_eq_div_iff (positive _) (positive _)).2 (ratio _ _ e))

/-- A threshold component cannot bridge endpoints below that threshold. -/
theorem threshold_path {V : Type*} (level : V → V → ℕ) (k : ℕ)
    (diagonal : ∀ i, k ≤ level i i)
    (triangle : ∀ i j m, min (level i j) (level j m) ≤ level i m)
    {i j : V} (path : Walk (fun a b => k ≤ level a b) i j) : k ≤ level i j := by
  induction path with
  | here v => exact diagonal v
  | step _ h ih => exact le_trans (le_min ih h) (triangle _ _ _)

/-- The residue of a two-edge path equals the direct residue at every common modulus. -/
theorem residues_compose (u v w s t k : ℤ) (h : u*v - w = k*t) :
    (u*v*s - w*s) = k*(t*s) := by
  linear_combination s*h

theorem count_exact_exponent (p r : ℕ) :
    p^(r+1) - p^r = p^r*(p-1) := by
  rw [pow_succ, Nat.mul_sub, Nat.mul_one]

end LatticeGluing
