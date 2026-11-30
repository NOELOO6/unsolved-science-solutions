import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith

namespace OccurrenceBound

/-- Count ordinary subsequences using pairwise comparison with earlier picks. -/
def occ : List Nat → List Nat → List (Nat × Nat) → Nat
  | [], _, _ => 1
  | _::_, [], _ => 0
  | a::as, b::bs, chosen =>
    occ (a::as) bs chosen +
      if chosen.all (fun (u,v) => decide ((u < a) ↔ (v < b))) then
        occ as bs ((a,b)::chosen) else 0
termination_by a b _ => a.length + b.length

theorem single_embedding :
    occ [6,2,5,1,3,4] [14,5,2,8,11,7,9,10,3,12,1,6,13,4] [] = 1 := by decide

/-- Eight optional letters, after removing the unique six-letter pattern. -/
def extras : List Nat := [4,1,2,6,0,5,7,3]
def selected (m : Nat) : List (Nat × Nat) :=
  extras.zipIdx.filter fun (_,i) => m.testBit i
def key (m : Nat) : Nat :=
  let s := selected m
  s.foldl (fun z (v,i) =>
    40*z + 1 + 4*(s.countP fun (u,_) => u < v) +
      (if 2 ≤ i then 2 else 0) + (if 6 ≤ v then 1 else 0)) 0

def representative : Array Nat := #[0, 1, 1, 3, 4, 5, 6, 7, 8, 9, 9, 11, 12, 13, 14, 15, 4, 5, 5, 19, 20, 21, 22, 23, 24, 25, 25, 27, 28, 29, 30, 31, 4, 6, 6, 35, 36, 37, 38, 39, 24, 41, 41, 43, 44, 45, 46, 47, 36, 37, 37, 51, 52, 53, 54, 55, 56, 57, 57, 59, 60, 61, 62, 63, 8, 9, 9, 11, 12, 13, 14, 15, 72, 73, 73, 75, 76, 77, 78, 79, 12, 13, 13, 83, 84, 85, 86, 87, 88, 89, 89, 91, 92, 93, 94, 95, 12, 14, 14, 99, 100, 101, 102, 103, 88, 105, 105, 107, 108, 109, 110, 111, 100, 101, 101, 115, 116, 117, 118, 119, 120, 121, 121, 123, 124, 125, 126, 127, 4, 5, 6, 7, 36, 133, 38, 135, 24, 25, 41, 139, 44, 141, 46, 143, 36, 133, 37, 147, 52, 149, 54, 151, 56, 153, 57, 155, 60, 157, 62, 159, 20, 22, 162, 163, 164, 165, 166, 167, 168, 169, 170, 171, 172, 173, 174, 175, 164, 165, 178, 179, 180, 181, 182, 183, 184, 185, 186, 187, 188, 189, 190, 191, 24, 25, 41, 139, 44, 141, 46, 143, 200, 201, 202, 203, 204, 205, 206, 207, 44, 141, 45, 211, 212, 213, 214, 215, 216, 217, 218, 219, 220, 221, 222, 223, 28, 30, 226, 227, 228, 229, 230, 231, 232, 233, 234, 235, 236, 237, 238, 239, 228, 229, 242, 243, 244, 245, 246, 247, 248, 249, 250, 251, 252, 253, 254, 255]
def value : Array Int := #[1, -1, -1, 0, -1, 1, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, -1, 1, 1, 0, 0, 0, -1, 1, 1, -1, -1, 0, -1, 1, 1, -1, -1, 1, 1, 0, 0, -1, 0, 1, 1, -1, -1, 0, -1, 1, 1, -1, 0, -1, -1, 0, 0, 0, 1, -1, 0, 1, 1, 0, 1, -1, -1, 1, -1, 1, 1, 0, 1, -1, -1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 1, -1, -1, 0, 0, 0, 1, -1, -1, 1, 1, 0, 1, -1, -1, 1, 1, -1, -1, 0, 0, 1, 0, -1, -1, 1, 1, 0, 1, -1, -1, 1, 0, 1, 1, 0, 0, 0, -1, 1, 0, -1, -1, 0, -1, 1, 1, -1, -1, 1, 1, -1, 0, 0, 0, 0, 1, -1, -1, 1, -1, 1, 1, -1, 0, 0, -1, 1, 0, 0, 1, -1, 0, 0, 1, -1, 1, -1, -1, 1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 1, 0, -1, 0, -1, 0, 1, 0, 1, 0, -1, 0, 0, 0, 0, 0, -1, 0, 1, 0, 1, 0, -1, 1, -1, -1, 1, -1, 1, 1, -1, 0, 0, 0, 0, 0, 0, 0, 0, -1, 1, 1, -1, 0, 0, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, -1, 1, 1, -1, 1, -1, -1, 1, 1, -1, -1, 1, -1, 1, 1, -1, 1, -1, -1, 1, 0, 0, 1, -1, -1, 1, 1, -1, 0, -1, -1, 3]

/-- Sum over distinct patterns obtained by deleting a nonempty selection.
The visited bit at index r records that representative r has been used. -/
def subsum (m : Nat) : Nat → Nat → Nat → Int
  | 0, _, _ => 0
  | fuel+1, sub, seen =>
    let r := representative[sub]!
    let v := if seen.testBit r then 0 else value[r]!
    if sub = 0 then v else
      v + subsum m fuel ((sub-1) &&& m) (seen ||| (1 <<< r))

def recOK (m : Nat) : Bool :=
  if m = 0 then value[m]! == 1 else
    value[m]! == -(subsum m m ((m-1) &&& m) 0)

def keysOK (m : Nat) : Bool :=
  let r := representative[m]!
  r ≤ m && representative[r]! == r && key r == key m && value[r]! == value[m]!

def uniqueKeys : Bool :=
  let reps := (List.range 256).filter fun m => representative[m]! == m
  (reps.map key).eraseDups.length == reps.length

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
theorem distinct_representatives : uniqueKeys = true := by decide
theorem identify_all : (List.range 256).all keysOK = true := by decide
theorem all_mobius_equations : (List.range 256).all recOK = true := by decide
theorem seed_value : value[255]! = 3 := by decide

/-- Summing a product of two integer-valued functions over a Cartesian
principal ideal factors. Together with the delta equations defining the
Möbius function this proves the product rule used in the paper. -/
theorem sum_product (xs ys : List Int) :
    (xs.map (fun x => (ys.map (fun y => x*y)).sum)).sum = xs.sum * ys.sum := by
  have h (x : Int) : (ys.map (fun y => x*y)).sum = x*ys.sum := by
    induction ys with
    | nil => simp
    | cons y t ih => simp [ih, Int.mul_add]
  simp only [h]
  induction xs with
  | nil => simp
  | cons x t ih => simp [ih, Int.add_mul]

end OccurrenceBound
