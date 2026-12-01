import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace OrderedPicard

section Radius

variable {X : Type*} [DecidableEq X]

noncomputable def star (w : X → ℝ) (x y : X) : ℝ :=
  if x = y then 0 else max (w x) (w y)

theorem starSymm (w : X → ℝ) (x y : X) : star w x y = star w y x := by
  by_cases h : x = y
  · subst y; rfl
  · simp [star,h,Ne.symm h,max_comm]

theorem strongTriangle (w : X → ℝ) (hw : ∀ x, 0 ≤ w x) (x y z : X) :
    star w x z ≤ max (star w x y) (star w y z) := by
  by_cases hx : x = y
  · subst y
    exact le_max_right _ _
  by_cases hy : y = z
  · subst z
    exact le_max_left _ _
  by_cases hz : x = z
  · subst z
    simp only [star,if_pos rfl,if_neg hx,if_neg (Ne.symm hx)]
    exact le_trans (hw x) (le_trans (le_max_left _ _) (le_max_left _ _))
  simp only [star,if_neg hx,if_neg hy,if_neg hz]
  exact max_le (le_trans (le_max_left _ _) (le_max_left _ _))
               (le_trans (le_max_right _ _) (le_max_right _ _))

theorem starContract (f : X → X) (w : X → ℝ) (q : ℝ)
    (hq : 0 ≤ q) (hw : ∀ x, 0 ≤ w x) (hstep : ∀ x, w (f x) ≤ q*w x) (x y : X) :
    star w (f x) (f y) ≤ q*star w x y := by
  by_cases h : x = y
  · subst y; simp [star]
  by_cases he : f x = f y
  · simp only [star,if_neg h,if_pos he]
    exact mul_nonneg hq (le_trans (hw x) (le_max_left _ _))
  simp only [star,if_neg h,if_neg he]
  exact max_le ((hstep x).trans (mul_le_mul_of_nonneg_left (le_max_left _ _) hq))
               ((hstep y).trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hq))

end Radius

section Order

variable {X : Type*} [LinearOrder X]

/-- A cofinal orbit from below must reach p if a lower comparison point does. -/
theorem hittingObstruction (u : ℕ → X → X) (p x y : X)
    (hmon : ∀ n, Monotone (u n)) (hp : ∀ n, u n p = p)
    (hcomp : ∀ m n x, u m (u n x) = u (m+n) x)
    (hy : y ≤ p) (hfinite : ∃ m, u m x = p) (hcross : ∃ n, x ≤ u n y) :
    ∃ k, u k y = p := by
  obtain ⟨m,hm⟩ := hfinite
  obtain ⟨n,hn⟩ := hcross
  refine ⟨m+n,le_antisymm ?_ ?_⟩
  · calc u (m+n) y ≤ u (m+n) p := hmon _ hy
         _ = p := hp _
  · calc p = u m x := hm.symm
         _ ≤ u m (u n y) := hmon _ hn
         _ = u (m+n) y := hcomp _ _ _

/-- Uniform crossing of a penultimate point forces uniform capture on its side. -/
theorem uniformCapture (f g : X → X) (p y : X) (hf : Monotone f) (hy : f y = p)
    (hp : f p = p) (hcross : ∀ x, x ≤ p → y ≤ g x ∧ g x ≤ p) (x : X) (hx : x ≤ p) :
    f (g x) = p := by
  obtain ⟨h₁,h₂⟩ := hcross x hx
  exact le_antisymm ((hf h₂).trans hp.le) (hy.ge.trans (hf h₁))

end Order
end OrderedPicard
