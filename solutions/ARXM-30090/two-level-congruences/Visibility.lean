import Mathlib.Data.Nat.Basic

namespace SPSVisibility

abbrev Point := Nat × Nat

def northwest (q p : Point) : Bool := decide (q.1 < p.1 ∧ p.2 < q.2)

def visible (points : List Point) (p q : Point) : Bool :=
  points.any (fun z => northwest z p) &&
  points.any (fun z => northwest p z) &&
  ((northwest q p &&
    !(points.any (fun t => decide (q.1 < t.1 ∧ t.1 ≤ p.1 ∧ q.2 < t.2)))) ||
   (northwest p q &&
    !(points.any (fun t => decide (q.2 < t.2 ∧ t.2 ≤ p.2 ∧ q.1 < t.1)))))

def positions : List Point := [(1,5),(2,2),(3,4),(4,1),(5,3)]

def dependencies (s : List Point) : List (Nat × Nat) :=
  s.flatMap fun p => (s.filter (visible s p)).map fun q => (p.1,q.1)

theorem path_dependency_table :
    dependencies positions = [(2,1),(2,4),(3,1),(3,5)] := by decide

def downset (mask : Nat) : Bool :=
  (dependencies positions).all fun edge =>
    !(mask.testBit (edge.2-1)) || mask.testBit (edge.1-1)

theorem path_has_thirteen_ideals :
    ((List.range 32).filter downset).length = 13 := by decide

def inversions (s : List Point) : Nat :=
  (s.flatMap fun p => s.filter (northwest p)).length

theorem path_has_thirteen_lattice_elements :
    1 + positions.length + inversions positions = 13 := by decide

end SPSVisibility
