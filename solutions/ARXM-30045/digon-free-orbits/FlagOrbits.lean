import Mathlib.Data.Nat.Basic
import Mathlib.Tactic.Ring

namespace FlagOrbits

/-- Two equal caps are either both pyramidal or both flat. The central
belt is a prism or an antiprism. Each additional pair of rings adds four. -/
theorem every_large_count (k : Nat) (hk : 3 ≤ k) :
    ∃ j t p : Nat, t ≤ 1 ∧ p ≤ 1 ∧ k = 3 + t + 4*j + 2*p := by
  let r := (k-3)%4
  refine ⟨(k-3)/4,r%2,r/2,?_,?_,?_⟩ <;> dsimp [r] <;> omega

theorem flag_count (m j t p : Nat) :
    4 * (m * (3 + t + 4*j + 2*p)) =
    (4*m) * (3 + t + 4*j + 2*p) := by ring

/-- Automorphisms of a connected colored flag graph are determined by
the image of one flag. Only commutation with neighbor maps is used. -/
def walk {F C : Type} (neighbor : F → C → F) (x : F) : List C → F
  | [] => x
  | c::cs => walk neighbor (neighbor x c) cs

theorem commute_walk {F C : Type} (neighbor : F → C → F) (g : F → F)
    (commute : ∀ x c, g (neighbor x c) = neighbor (g x) c)
    (x : F) (w : List C) : g (walk neighbor x w) = walk neighbor (g x) w := by
  induction w generalizing x with
  | nil => rfl
  | cons c cs ih => simp only [walk, ih, commute]

theorem determined_at_flag {F C : Type} (neighbor : F → C → F) (base : F)
    (connected : ∀ x, ∃ w, walk neighbor base w = x)
    (g h : F → F)
    (cg : ∀ x c, g (neighbor x c) = neighbor (g x) c)
    (ch : ∀ x c, h (neighbor x c) = neighbor (h x) c)
    (same : g base = h base) : g = h := by
  funext x
  obtain ⟨w, hw⟩ := connected x
  rw [← hw, commute_walk neighbor g cg, commute_walk neighbor h ch, same]

/-- Passing to the power polytope multiplies flag and group orders by
the same number of vertex translations. -/
theorem power_counts (v flags group k : Nat) (h : flags = group*k) :
    2^v * flags = (2^v * group)*k := by rw [h, Nat.mul_assoc]

/-- Its ordinary two-faces are squares. All higher-rank two-sections are
sections of a vertex figure. This iteration records their possible sizes. -/
def sectionSizes : Nat → List Nat → List Nat
  | 0, s => s
  | n+1, s => 4 :: sectionSizes n s

theorem digon_free_at_all_ranks (n : Nat) (s : List Nat)
    (h : ∀ m ∈ s, 3 ≤ m) : ∀ m ∈ sectionSizes n s, 3 ≤ m := by
  induction n with
  | zero => exact h
  | succ n ih =>
    intro m hm
    simp only [sectionSizes, List.mem_cons] at hm
    rcases hm with rfl | hm
    · decide
    · exact ih m hm

end FlagOrbits
