import Mathlib.Data.Nat.Basic

namespace PetersenCycles

abbrev Col := Nat × Nat

def two (x y z : Nat) : Bool :=
  (x == y && y != z) || (x == z && z != y) || (y == z && z != x)

/-- A state contains the last four outer/inner color pairs. -/
def checkWalk : List Col → List Col → Bool
  | s, [] => s == [(0,1),(1,2),(2,0),(0,1)]
  | [a,b,c,d], e::es =>
    e.1 < 4 && e.2 < 4 && e.1 != e.2 && d.1 != e.1 && c.2 != e.2 &&
    two c.1 e.1 d.2 && two a.2 e.2 c.1 && checkWalk [b,c,d,e] es
  | _, _::_ => false

def start : List Col := [(0,1),(1,2),(2,0),(0,1)]
def walk3 : List Col := [(1,2),(2,0),(0,1)]
def walk8 : List Col := [(2,1),(1,0),(0,2),(2,3),(0,1),(1,2),(2,0),(0,1)]
def walk10 : List Col := [(2,1),(1,2),(3,2),(2,3),(1,3),(3,0),(0,1),(1,2),(2,0),(0,1)]

theorem three_closed_walks :
    checkWalk start walk3 = true ∧ checkWalk start walk8 = true ∧
    checkWalk start walk10 = true ∧
    walk3.length = 3 ∧ walk8.length = 8 ∧ walk10.length = 10 := by decide

/-- All orders beyond the isolated exceptional order are covered by
concatenating three closed walks at the same state. -/
theorem length_coverage (n : Nat) (h : 8 ≤ n) :
    ∃ a b c : Nat, n = 3*a+8*b+10*c := by
  by_cases h0 : n%3 = 0
  · exact ⟨n/3,0,0,by omega⟩
  by_cases h1 : n%3 = 1
  · exact ⟨(n-10)/3,0,1,by omega⟩
  · exact ⟨(n-8)/3,1,0,by omega⟩

end PetersenCycles
