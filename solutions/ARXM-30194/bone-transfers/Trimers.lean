import Mathlib.Data.Nat.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace Trimers

/-- The four local cover equations and disjointness at (1,2) exclude
a reflection-invariant stone tiling in any triangular region of side ≥ 3.
Variables count translated up/down triangular stones, identified by reflection. -/
theorem asymmetric_apex (u00 u01 u11 u02 d00 d01 : ℕ)
    (corner : u00 = 1)
    (next : u00 + u01 + d00 = 1)
    (axis : u11 + 2*u01 + 2*d01 + d00 = 1)
    (side : u02 + u01 + d01 = 1)
    (disjoint : u11 + u02 ≤ 1) : False := by omega

/-- A single crossing trimer cannot cover one or two vertices on the
multiple-of-three side of a bridge. -/
theorem bridge (inside total crossed : ℕ) (h : 3*inside + crossed = 3*total)
    (small : crossed ≤ 2) : crossed = 0 := by omega

/-- Component counts for the two independent choices in every chamber. -/
theorem chamber_choices (m : ℕ) : 2^(m+1) = 2^m + 2^m := by
  rw [Nat.pow_succ]
  omega

/-- For any 3-cycle action, every nonfixed orbit contributes three
tilings to the full count. -/
theorem rotation_residue (total fixed triples : ℕ) (h : total=fixed+3*triples) :
    total%3=fixed%3 := by omega

/-- Counts in a free involution split into pairs. -/
theorem even_count (count pairs : ℕ) (h : count=pairs+pairs) : 2∣count := by
  exact ⟨pairs, by omega⟩

end Trimers
