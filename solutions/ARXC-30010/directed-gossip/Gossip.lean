import Mathlib.Data.Finset.Max
import Mathlib.Logic.Relation

namespace DirectedGossip

variable {V : Type*}

/-- Every known secret is accompanied by every larger secret of the poset. -/
def Upper (before : V → V → Prop) (knows : V → Prop) : Prop :=
  ∀ ⦃a b⦄, knows a → before a b → knows b

def Ready (before : V → V → Prop) (own : V) (knows : V → Prop) : Prop :=
  ∀ x, before own x → knows x

def Guard (before : V → V → Prop) (caller callee : V) (knows : V → Prop) : Prop :=
  ¬ knows callee ∧ Ready before caller knows ∧ Ready before callee knows

/-- A heretofore untouched participant may have just its own secret.
After a permitted call, both participants hold an upward-closed set. -/
theorem union_upper {r : V → V → Prop} {i j : V} {s t : V → Prop}
    (hs : Upper r s ∨ ∀ x, s x → x = i)
    (ht : Upper r t ∨ ∀ x, t x → x = j) (g : Guard r i j s) :
    Upper r (fun x => s x ∨ t x) := by
  intro a b hab hr
  rcases hab with ha | ha
  · left
    rcases hs with h | h
    · exact h ha hr
    · exact g.2.1 b (h a ha ▸ hr)
  · rcases ht with h | h
    · exact Or.inr (h ha hr)
    · exact Or.inl (g.2.2 b (h a ha ▸ hr))

/-- In a finite topological ordering, choose the last missing secret.
All of its strict successors are already known. -/
theorem enabled_of_missing [LinearOrder V] (people : Finset V) (covers : ∀ x, x ∈ people)
    {r : V → V → Prop} (rises : ∀ {x y}, r x y → x < y) (i : V) (s : V → Prop)
    (own : s i) (upper : Upper r s) (missing : ∃ x, ¬ s x) :
    ∃ j, Guard r i j s := by
  classical
  let m := people.filter (fun x : V => ¬ s x)
  have ne : m.Nonempty := by
    obtain ⟨x,hx⟩ := missing
    exact ⟨x, Finset.mem_filter.mpr ⟨covers _,hx⟩⟩
  let j := m.max' ne
  have mem : j ∈ m := Finset.max'_mem m ne
  refine ⟨j,(Finset.mem_filter.mp mem).2,fun x h => upper own h,?_⟩
  intro x hx
  by_contra hn
  have xm : x ∈ m := Finset.mem_filter.mpr ⟨covers _,hn⟩
  exact (not_lt_of_ge (Finset.le_max' m x xm)) (rises hx)

/-- Transitive propagation of an incoming-information prohibition. clean
is the secret-erasure lemma and forced records its forced-contact consequence. -/
theorem propagate {r : V → V → Prop} {p b a : V}
    {informedCall : V → V → Prop} {cleanState : V → V → V → Prop}
    (defineR : ∀ u v, r u v ↔ ¬ informedCall u v)
    (clean : informedCall p a → r b a → cleanState p b a)
    (forced : cleanState p b a → r b a → ¬ r p b)
    (pb : r p b) (ba : r b a) : r p a := by
  apply (defineR p a).2
  intro bad
  exact (forced (clean bad ba) ba) pb

/-- Acyclicity of the actual missing arcs follows from transitivity and
the impossibility of mutual distinct exclusions. -/
theorem path_exclusion {r : V → V → Prop} (tr : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    {x y : V} (path : Relation.TransGen r x y) : r x y := by
  induction path with
  | single h => exact h
  | tail _ h ih => exact tr ih h

/-- Secrets needed to execute an arbitrary permitted arc without giving
the caller the callee's secret. -/
theorem arc_preparation {r : V → V → Prop} (tr : ∀ ⦃a b c⦄, r a b → r b c → r a c)
    (irr : ∀ x, ¬ r x x) {i j : V} (ij : i ≠ j) (allowed : ¬ r i j) :
    let s := fun x => x = i ∨ r i x ∨ r j x
    Upper r s ∧ s i ∧ Guard r i j s := by
  dsimp
  constructor
  · intro a b ha hab
    rcases ha with h | h | h
    · exact Or.inr (Or.inl (h ▸ hab))
    · exact Or.inr (Or.inl (tr h hab))
    · exact Or.inr (Or.inr (tr h hab))
  · refine ⟨Or.inl rfl,?_,fun x hx => Or.inr (Or.inl hx),fun x hx => Or.inr (Or.inr hx)⟩
    rintro (h | h | h)
    · exact ij h.symm
    · exact allowed h
    · exact irr _ h

end DirectedGossip
