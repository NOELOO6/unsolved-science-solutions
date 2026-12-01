import Mathlib.Analysis.InnerProductSpace.Continuous

namespace CodeCoordinateSwap

/-- Two nonconstant labellings of a set separate some common pair of points. -/
theorem common_pair {I P Q : Type*} (p : I → P) (q : I → Q)
    (hp : ∃ a b, p a ≠ p b) (hq : ∃ c d, q c ≠ q d) :
    ∃ i j, p i ≠ p j ∧ q i ≠ q j := by
  obtain ⟨a, b, hab⟩ := hp
  obtain ⟨c, d, hcd⟩ := hq
  by_cases h : q a = q b
  · have hs : ∃ s, q a ≠ q s := by
      by_cases hac : q a = q c
      · exact ⟨d, fun had => hcd (hac.symm.trans had)⟩
      · exact ⟨c, hac⟩
    obtain ⟨s, hs⟩ := hs
    by_cases ha : p a = p s
    · exact ⟨b, s, fun hbs => hab (ha.trans hbs.symm), fun hbs => hs (h.trans hbs)⟩
    · exact ⟨a, s, ha, hs⟩
  · exact ⟨a, b, hab, h⟩

variable {F V W : Type*} [Field F] [AddCommGroup V] [Module F V]
    [AddCommGroup W] [Module F W]

/-- A dual witness annihilating the old image detects the complete kernel after a swap. -/
theorem swap_kernel (a : V →ₗ[F] W) (p : V →ₗ[F] F) (z : W) (q : W →ₗ[F] F)
    (kill : ∀ v, q (a v) = 0) (detect : q z ≠ 0) (x : V) :
    a x + p x • z = 0 ↔ a x = 0 ∧ p x = 0 := by
  constructor
  · intro h
    have probe := congrArg q h
    have scalar : p x * q z = 0 := by simpa [kill, smul_eq_mul] using probe
    have px : p x = 0 := (mul_eq_zero.mp scalar).resolve_right detect
    exact ⟨by simpa [px] using h, px⟩
  · rintro ⟨h, hx⟩
    simp [h, hx]

/-- Each kernel word splits into a surviving word and a scalar multiple of a pivot.
    Together with `swap_kernel`, this gives the exact one-dimensional loss. -/
theorem kernel_pivot (a : V →ₗ[F] W) (p : V →ₗ[F] F) (u : V)
    (hu : a u = 0) (hp : p u = 1) (x : V) (hx : a x = 0) :
    ∃ y : V, a y = 0 ∧ p y = 0 ∧ x = y + p x • u := by
  refine ⟨x - p x • u, ?_, ?_, ?_⟩
  · simp [hx, hu]
  · simp [hp, smul_eq_mul]
  · simp

end CodeCoordinateSwap
