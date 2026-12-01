import Mathlib.Data.Set.Basic
import Mathlib.Tactic.Push

namespace CoverProfiles

variable {α : Type*} (R : α → α → Prop)
def upper (X : α → Prop) (x : α) : Prop :=
  ∃ y, R x y ∧ ∀ z, R y z → X z
def lower (X : α → Prop) (x : α) : Prop :=
  ∀ y, R x y → ∃ z, R y z ∧ X z
def directedCones : Prop :=
  ∀ x y z, R x y → R x z → ∃ t, R y t ∧ R z t
def terminal (t : α) : Prop := ∀ v, R t v → R v t

variable (relRefl : ∀ x, R x x) (relTrans : ∀ {x y z}, R x y → R y z → R x z)

include relRefl relTrans

/-- The existential fixed-point implication holds for all inputs precisely
when all cones are directed; the contraposition constructs a fixed witness. -/
theorem upperImpLower :
    (∀ X : α → Prop, (∀ x, upper R X x ↔ X x) → ∀ x, lower R X x ↔ X x) ↔
    directedCones R := by
  constructor
  · intro hyp x y z hxy hxz
    let X : α → Prop := fun w => ∃ a, R w a ∧ R y a
    have fixed : ∀ w, upper R X w ↔ X w := by
      intro w
      constructor
      · rintro ⟨a,hwa,ha⟩
        obtain ⟨b,hab,hyb⟩ := ha a (relRefl a)
        exact ⟨b,relTrans hwa hab,hyb⟩
      · rintro ⟨a,hwa,hya⟩
        exact ⟨a,hwa,fun b hab => ⟨b,relRefl b,relTrans hya hab⟩⟩
    have hx : X x := ⟨y,hxy,relRefl y⟩
    obtain ⟨b,hzb,c,hbc,hyc⟩ := (hyp X fixed x).2 hx z hxz
    exact ⟨c,hyc,relTrans hzb hbc⟩
  · intro directed X fixed x
    constructor
    · intro low
      obtain ⟨y,hxy,hy⟩ := low x (relRefl x)
      obtain ⟨z,hyz,hz⟩ := (fixed y).2 hy
      exact (fixed x).1 ⟨z,relTrans hxy hyz,hz⟩
    · intro hx y hxy
      obtain ⟨z,hxz,hz⟩ := (fixed x).2 hx
      obtain ⟨t,hzt,hyt⟩ := directed x z y hxz hxy
      exact ⟨t,hyt,hz t hzt⟩

theorem dual (X : α → Prop) (x : α) :
    lower R (fun y => ¬ X y) x ↔ ¬ upper R X x := by
  classical
  constructor
  · intro h
    rintro ⟨y,hxy,full⟩
    obtain ⟨z,hyz,hz⟩ := h y hxy
    exact hz (full z hyz)
  · intro h y hxy
    by_contra hno
    apply h
    refine ⟨y,hxy,?_⟩
    intro z hz
    by_contra hn
    exact hno ⟨z,hz,hn⟩

/-- Cofinal terminal classes suffice; in a finite preorder they always exist. -/
theorem upperProfile (cofinal : ∀ x, ∃ t, R x t ∧ terminal R t)
    (X : α → Prop) (x : α) :
    upper R X x ↔ ∃ t, R x t ∧ terminal R t ∧ ∀ v, R t v → X v := by
  constructor
  · rintro ⟨y,hxy,hy⟩
    obtain ⟨t,hyt,ht⟩ := cofinal y
    exact ⟨t,relTrans hxy hyt,ht,fun v htv => hy v (relTrans hyt htv)⟩
  · rintro ⟨t,hxt,_,ht⟩
    exact ⟨t,hxt,ht⟩

theorem lowerProfile (cofinal : ∀ x, ∃ t, R x t ∧ terminal R t)
    (X : α → Prop) (x : α) :
    lower R X x ↔ ∀ t, R x t → terminal R t → ∃ v, R t v ∧ X v := by
  constructor
  · intro h t ht _; exact h t ht
  · intro h y hxy
    obtain ⟨t,hyt,ht⟩ := cofinal y
    obtain ⟨v,htv,hv⟩ := h t (relTrans hxy hyt) ht
    exact ⟨v,relTrans hyt htv,hv⟩

/-- A nonterminal singleton has two equal, empty approximations. -/
theorem defectSingleton (x y : α) (hxy : R x y) (hyx : ¬R y x) (w : α) :
    ¬upper R (· = x) w ∧ ¬lower R (· = x) w := by
  constructor
  · rintro ⟨a,_,ha⟩
    have he := ha a (relRefl a)
    subst a
    have ey := ha y hxy
    exact hyx (by rw [ey]; exact relRefl x)
  · intro h
    obtain ⟨a,hwa,hax⟩ := h w (relRefl w)
    have hwx : R w x := by simpa only [hax] using hwa
    obtain ⟨b,hyb,hbx⟩ := h y (relTrans hwx hxy)
    exact hyx (by simpa only [hbx] using hyb)

end CoverProfiles
