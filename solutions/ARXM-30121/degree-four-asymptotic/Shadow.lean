import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace PureShadows

/-- Prime-power encodings of the nonconstant divisors of each quartic
monomial type, listed with degree, largest degree first. -/
def shapes : List (List (Nat × Nat)) :=
  [[(16,4), (8,3), (4,2), (2,1)],
   [(24,4), (12,3), (8,3), (6,2), (4,2), (3,1), (2,1)],
   [(36,4), (18,3), (12,3), (9,2), (6,2), (4,2), (3,1), (2,1)],
   [(60,4), (30,3), (20,3), (12,3), (15,2), (10,2), (6,2), (4,2), (5,1), (3,1), (2,1)],
   [(210,4), (105,3), (70,3), (42,3), (30,3), (35,2), (21,2), (15,2), (14,2), (10,2), (6,2), (7,1), (5,1), (3,1), (2,1)]]

/-- At each divisor, branch on including it precisely if all its strict
multiples in the generator have already been included. -/
def filters (divs : List (Nat × Nat)) : List Nat :=
  divs.foldl (fun states x =>
    states.flatMap (fun mask =>
      if divs.all (fun y => y.1 == x.1 || y.1 % x.1 != 0 || mask.testBit y.1) then
        [mask, mask ||| (1 <<< x.1)] else [mask])) [0]

def levels (divs : List (Nat × Nat)) (mask degree : Nat) : Nat :=
  divs.countP fun x => x.2 == degree && mask.testBit x.1

def inside (a b c : Nat) : Bool :=
  c ≤ 4 && 2*b ≤ 3*c && a ≤ b && a ≤ c && 3*a+c ≤ 4+2*b

set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
theorem all_quartic_filters :
    shapes.all (fun divs => (filters divs).all (fun mask =>
      inside (levels divs mask 1) (levels divs mask 2) (levels divs mask 3))) = true := by decide

/-- The inequalities are homogeneous when the number of facets is retained. -/
def feasible (t a b c : Nat) : Prop :=
  c ≤ 4*t ∧ 2*b ≤ 3*c ∧ a ≤ b ∧ a ≤ c ∧ 3*a+c ≤ 4*t+2*b

theorem addition {t a b c s x y z : Nat} (h : feasible t a b c) (k : feasible s x y z) :
    feasible (t+s) (a+x) (b+y) (c+z) := by
  obtain ⟨h1,h2,h3,h4,h5⟩ := h
  obtain ⟨k1,k2,k3,k4,k5⟩ := k
  unfold feasible
  omega

def det (a b c d e f g h i : Int) : Int :=
  a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)

theorem normalized_volumes :
    det 0 0 4 0 6 6 4 4 4 = -96 ∧
    det 0 4 2 0 6 2 4 4 2 = -16 ∧
    (96+16 : Nat) = 2*56 := by decide

end PureShadows
