import Mathlib.Data.Int.Basic
import Mathlib.Order.Monotone.Basic

namespace CanonicalGaps

/-- Two translated rectangles exhaust their enlarged box except for its two opposite corners. -/
theorem corner_classification (m n i j : ℤ) (hm : 1 ≤ m) (hn : 1 ≤ n) :
    ((0 ≤ i ∧ i < m ∧ 0 ≤ j ∧ j < n) ∨ (1 ≤ i ∧ i ≤ m ∧ 1 ≤ j ∧ j ≤ n)) ↔
      (0 ≤ i ∧ i ≤ m ∧ 0 ≤ j ∧ j ≤ n ∧ ¬(i=0 ∧ j=n) ∧ ¬(i=m ∧ j=0)) := by
  omega

/-- Column endpoints determine the labels throughout the interval between two centers. -/
theorem no_repeated_patch {W L : Type*} [Preorder W] [PartialOrder L]
    (lo hi : W → L) (lower : Antitone lo) (upper : Antitone hi) {x y z : W}
    (hxy : x ≤ y) (hyz : y ≤ z) (hl : lo x = lo z) (hh : hi x = hi z) :
    lo y = lo x ∧ hi y = hi x := by
  constructor
  · exact le_antisymm (lower hxy) (hl.le.trans (lower hyz))
  · exact le_antisymm (upper hxy) (hh.le.trans (upper hyz))

/-- Limits on numbers of lost and gained distinct lengths after two deletions. -/
theorem two_deletions (full once punctured : ℕ)
    (h₁ : full ≤ once+2) (h₂ : once ≤ full+1)
    (h₃ : once ≤ punctured+2) (h₄ : punctured ≤ once+1) :
    full ≤ punctured+4 ∧ punctured ≤ full+2 := by omega

end CanonicalGaps
