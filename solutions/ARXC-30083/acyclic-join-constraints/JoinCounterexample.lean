import Mathlib.Data.Fin.Basic
import Mathlib.Tactic.FinCases

namespace AcyclicJoin

/-- Among three rows, two agree in both displayed attributes. -/
def RepeatPair {α β : Type*} (a b c : α) (x y z : β) : Prop :=
  (a = b ∧ x = y) ∨ (a = c ∧ x = z) ∨ (b = c ∧ y = z)

/-- The capacity-two triangle obstruction, uniformly over all data domains. -/
theorem triangle_two {α β γ : Type*} (a b c : α) (x y z : β) (u v w : γ)
    (zx : RepeatPair a b c x y z) (zy : RepeatPair a b c u v w)
    (xy : RepeatPair x y z u v w) :
    (a = b ∧ x = y ∧ u = v) ∨ (a = c ∧ x = z ∧ u = w) ∨
      (b = c ∧ y = z ∧ v = w) := by
  unfold RepeatPair at *
  grind

/-- If every pair of observed B values determining A agrees, the capped
B,Y projection induces a capped A,Y projection on the full join. -/
theorem transfer_repeat {α β γ ι : Type*} (A : ι → α) (B : ι → β) (Y : ι → γ)
    (fd : ∀ i j, B i = B j → A i = A j) (i j k : ι)
    (h : RepeatPair (B i) (B j) (B k) (Y i) (Y j) (Y k)) :
    RepeatPair (A i) (A j) (A k) (Y i) (Y j) (Y k) := by
  unfold RepeatPair at *
  rcases h with h | h | h
  · exact Or.inl ⟨fd _ _ h.1, h.2⟩
  · exact Or.inr (Or.inl ⟨fd _ _ h.1, h.2⟩)
  · exact Or.inr (Or.inr ⟨fd _ _ h.1, h.2⟩)

/-- At most two output rows for every instance with the two opposite FDs
and the three projection caps, expressed as the pigeonhole property. -/
theorem join_two {α β γ δ ι : Type*} (A : ι → α) (B : ι → β) (X : ι → γ) (Y : ι → δ)
    (idRows : ∀ i j, A i = A j → B i = B j → X i = X j → Y i = Y j → i = j)
    (ab : ∀ i j, A i = A j → B i = B j) (ba : ∀ i j, B i = B j → A i = A j)
    (rx : ∀ i j k, RepeatPair (A i) (A j) (A k) (X i) (X j) (X k))
    (sy : ∀ i j k, RepeatPair (B i) (B j) (B k) (Y i) (Y j) (Y k))
    (txy : ∀ i j k, RepeatPair (X i) (X j) (X k) (Y i) (Y j) (Y k))
    (i j k : ι) : i = j ∨ i = k ∨ j = k := by
  have two := triangle_two (A i) (A j) (A k) (X i) (X j) (X k) (Y i) (Y j) (Y k)
    (rx i j k) (transfer_repeat A B Y ba i j k (sy i j k)) (txy i j k)
  rcases two with h | h | h
  · exact Or.inl (idRows _ _ h.1 (ab _ _ h.1) h.2.1 h.2.2)
  · exact Or.inr (Or.inl (idRows _ _ h.1 (ab _ _ h.1) h.2.1 h.2.2))
  · exact Or.inr (Or.inr (idRows _ _ h.1 (ab _ _ h.1) h.2.1 h.2.2))

abbrev Grid := Bool × Bool

def data (forward : Bool) (r : Grid) : Bool × Bool × Bool × Bool :=
  if forward then (r.1,false,false,r.2) else (false,r.1,r.2,false)

def fits (forward : Bool) : Prop :=
  let A := fun r => (data forward r).1
  let B := fun r => (data forward r).2.1
  let X := fun r => (data forward r).2.2.1
  let Y := fun r => (data forward r).2.2.2
  (∀ i j : Grid, data forward i = data forward j → i = j) ∧
  (∀ i j : Grid, if forward then A i = A j → B i = B j else B i = B j → A i = A j) ∧
  (∀ i j k : Grid, RepeatPair (A i) (A j) (A k) (X i) (X j) (X k)) ∧
  (∀ i j k : Grid, RepeatPair (B i) (B j) (B k) (Y i) (Y j) (Y k)) ∧
  (∀ i j k : Grid, RepeatPair (X i) (X j) (X k) (Y i) (Y j) (Y k)) ∧
  (∀ i j k : Grid, RepeatPair (A i) (A j) (A k) (B i) (B j) (B k))

theorem four_after_either_deletion (forward : Bool) : fits forward := by
  cases forward <;> simp [fits, data, RepeatPair, Grid, Prod.forall, Bool.forall_bool]

end AcyclicJoin
