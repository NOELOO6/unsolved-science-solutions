import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Tactic.Ring

namespace SolitonCollision

/-- All terminal heights of an oriented polygonal walk starting at zero. -/
def endpoints : List ℤ → List ℤ
  | [] => [0]
  | x :: xs => (endpoints xs).map (fun h => h+x) ++ (endpoints xs).map (fun h => h-x)

/-- All weights obtainable by assigning each side to one part. -/
def subsetWeights : List ℤ → List ℤ
  | [] => [0]
  | x :: xs => (subsetWeights xs).map (fun t => t+x) ++ subsetWeights xs

theorem signed_height (xs : List ℤ) (h : ℤ) :
    h ∈ endpoints xs ↔ ∃ t ∈ subsetWeights xs, h = 2*t-xs.sum := by
  induction xs generalizing h with
  | nil => simp [endpoints, subsetWeights]
  | cons x xs ih =>
    simp only [endpoints, subsetWeights, List.mem_append, List.mem_map, List.sum_cons]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩)
      · obtain ⟨t, ht, eq⟩ := (ih a).mp ha
        exact ⟨t+x, Or.inl ⟨t, ht, rfl⟩, by omega⟩
      · obtain ⟨t, ht, eq⟩ := (ih a).mp ha
        exact ⟨t, Or.inr ht, by omega⟩
    · rintro ⟨t, (⟨u, hu, rfl⟩ | ht), eq⟩
      · exact Or.inl ⟨2*u-xs.sum, (ih _).mpr ⟨u, hu, rfl⟩, by omega⟩
      · exact Or.inr ⟨2*t-xs.sum, (ih _).mpr ⟨t, ht, rfl⟩, by omega⟩

theorem returns_to_start (xs : List ℤ) :
    0 ∈ endpoints xs ↔ ∃ t ∈ subsetWeights xs, 2*t = xs.sum := by
  rw [signed_height]
  constructor <;> rintro ⟨t, ht, eq⟩ <;> exact ⟨t, ht, by omega⟩

end SolitonCollision
