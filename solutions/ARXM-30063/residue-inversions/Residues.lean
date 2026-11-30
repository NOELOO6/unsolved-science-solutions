import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ResidueInversions

abbrev Entry := Bool × Nat

def edge (u v : Entry) : Nat := if u.1 ≠ v.1 ∧ v.2 < u.2 then 1 else 0

def fromEntry (u : Entry) : List Entry → Nat
  | [] => 0
  | v :: vs => edge u v + fromEntry u vs

def statistic : List Entry → Nat
  | [] => 0
  | u :: us => fromEntry u us + statistic us

def otherColours (c : Bool) : List Entry → Nat
  | [] => 0
  | u :: us => (if c ≠ u.1 then 1 else 0) + otherColours c us

theorem from_insert (u top : Entry) (l r : List Entry) :
    fromEntry u (l ++ top :: r) = fromEntry u (l ++ r) + edge u top := by
  induction l with
  | nil => simp [fromEntry, Nat.add_comm]
  | cons x xs ih => simp only [List.cons_append, fromEntry, ih]; omega

theorem top_contribution (top : Entry) (r : List Entry)
    (h : ∀ v ∈ r, v.2 < top.2) : fromEntry top r = otherColours top.1 r := by
  induction r with
  | nil => rfl
  | cons v vs ih =>
    have hv := h v (by simp)
    have ht : ∀ u ∈ vs, u.2 < top.2 := fun u hu => h u (by simp [hu])
    simp only [fromEntry, otherColours, edge, hv, and_true, ih ht]

/-- Insertion of the largest value creates exactly the opposite-colour
comparisons on its right. This is valid for any ordered colour word. -/
theorem insert_largest (top : Entry) (l r : List Entry)
    (hl : ∀ v ∈ l, v.2 ≤ top.2) (hr : ∀ v ∈ r, v.2 < top.2) :
    statistic (l ++ top :: r) = statistic (l ++ r) + otherColours top.1 r := by
  induction l with
  | nil => simp [statistic, top_contribution top r hr, Nat.add_comm]
  | cons u us ih =>
    have hu := hl u (by simp)
    have ht : ∀ v ∈ us, v.2 ≤ top.2 := fun v hv => hl v (by simp [hv])
    have zero : edge u top = 0 := by simp [edge, Nat.not_lt_of_ge hu]
    simp only [List.cons_append, statistic, from_insert, zero, Nat.add_zero, ih ht]
    omega

/-- The central coefficient difference after two Eulerian row expansions. -/
theorem central_identity (m u v w : ℝ) :
    2*(m+1)*((m-1)*u+(m+1)*v) - m*(2*m*u) -
      (m+2)*((m-2)*v+(m+2)*w) = (m+2)^2*(v-w)-2*(u-v) := by ring

theorem central_positive (m u v w : ℝ) (hm : 3 ≤ m) (hv : 0 < v)
    (hgap : 4*v ≤ (m+1)*(v-w)) (hu : u ≤ 11*v) :
    0 < (m+2)^2*(v-w)-2*(u-v) := by
  have hpos : 0 < m+1 := by linarith
  have delta : 0 < v-w := by
    by_contra! h
    nlinarith [mul_nonpos_of_nonneg_of_nonpos hpos.le h]
  have factor : 0 < (m+2)^2-5*(m+1) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hm) (show 0 ≤ m+2 by linarith)]
  nlinarith [mul_pos factor delta]

end ResidueInversions
