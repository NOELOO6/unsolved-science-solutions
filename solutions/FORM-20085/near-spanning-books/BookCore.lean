import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Union
import Lean.Elab.Tactic.Omega

namespace NearSpanningBook

variable {α β : Type*} [DecidableEq α] [DecidableEq β]

/-- Every surviving center is incident to an external surviving vertex, and the
union of the surviving centers and their pages (on disjoint sides) has size at
least m+1, for an arbitrary system of overlapping page sets. -/
theorem robustCover (Z DX : Finset α) (DY : Finset β) (N : α → Finset β) (m : ℕ)
    (hsub : DX ⊆ Z) (hdelete : DX.card + DY.card + 1 = Z.card)
    (hm : Z.card ≤ m) (hdeg : ∀ v ∈ Z, m ≤ (N v).card) :
    (∀ v ∈ Z \ DX, (N v \ DY).Nonempty) ∧
    m+1 ≤ (Z \ DX).card + ((Z \ DX).biUnion (fun v => N v \ DY)).card := by
  have hc := Finset.card_sdiff_add_card_eq_card hsub
  have hpos : 0 < (Z \ DX).card := by omega
  have hbound (v : α) (hv : v ∈ Z \ DX) : m ≤ (N v \ DY).card + DY.card := by
    exact (hdeg v (Finset.mem_sdiff.mp hv).1).trans Finset.card_le_card_sdiff_add_card
  constructor
  · intro v hv
    have := hbound v hv
    apply Finset.card_pos.mp
    omega
  · obtain ⟨v,hv⟩ := Finset.card_pos.mp hpos
    have h := hbound v hv
    have hinc : N v \ DY ⊆ (Z \ DX).biUnion (fun u => N u \ DY) := by
      intro y hy
      exact Finset.mem_biUnion.mpr ⟨v,hv,hy⟩
    have hcard := Finset.card_le_card hinc
    omega

/-- At slack one the contributions of leaves and of two full centers absorb
the cost of all the extra core vertices in the degree count. -/
theorem twoCenterBound (m h p centers leaves edges lowEdges : ℕ)
    (size : p=m+h+2) (high : 2 ≤ centers) (full : 2*h ≤ leaves)
    (count : edges + lowEdges + leaves + 2*centers = 2*p) :
    edges ≤ 2*m := by omega

theorem forestBound (m h components p edges : ℕ) (size : p=m+h+2)
    (twoStars : 2*(h+1) ≤ p) (many : 2 ≤ components)
    (forest : edges + components = p) : edges ≤ 2*m := by omega

theorem finiteKernel (m r affected others : ℕ) (few : others ≤ m+2)
    (touched : affected ≤ r*(m+r)+r) :
    affected+others ≤ r*(m+r+1)+m+2 := by
  simp only [Nat.mul_add, Nat.mul_one] at *
  omega

end NearSpanningBook
