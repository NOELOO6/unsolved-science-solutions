import Mathlib.Algebra.Group.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace CostasBounds

abbrev Dot := ℤ × ℤ

/-- Uniqueness of oriented displacement vectors, expressed without
choosing coordinates or an enumeration of the points. -/
def DistinctDifferences (S : Set Dot) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a ≠ b → a-b = c-d → a=c ∧ b=d

def Sidon (S : Set Dot) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ c ∈ S, ∀ d ∈ S,
    a+b = c+d → (a=c ∧ b=d) ∨ (a=d ∧ b=c)

private theorem swap_eq (a b c d : Dot) : a-b=c-d ↔ a+d=c+b := by
  constructor <;> intro e
  all_goals
    have ex := congrArg Prod.fst e
    have ey := congrArg Prod.snd e
    exact Prod.ext
      (by first | change a.1-b.1=c.1-d.1 at ex | change a.1+d.1=c.1+b.1 at ex
          first | change a.1+d.1=c.1+b.1 | change a.1-b.1=c.1-d.1
          omega)
      (by first | change a.2-b.2=c.2-d.2 at ey | change a.2+d.2=c.2+b.2 at ey
          first | change a.2+d.2=c.2+b.2 | change a.2-b.2=c.2-d.2
          omega)

theorem displacement_sidon (S : Set Dot) : DistinctDifferences S ↔ Sidon S := by
  constructor
  · intro hd a ha b hb c hc d hd' eq
    by_cases h : a=c
    · subst c
      have ex := congrArg Prod.fst eq
      have ey := congrArg Prod.snd eq
      exact Or.inl ⟨rfl, Prod.ext
        (by change a.1+b.1=a.1+d.1 at ex; omega)
        (by change a.2+b.2=a.2+d.2 at ey; omega)⟩
    · have swap : a-c = d-b := (swap_eq a c d b).2 (by simpa only [add_comm] using eq)
      obtain ⟨x,y⟩ := hd a ha c hc d hd' b hb h swap
      exact Or.inr ⟨x,y.symm⟩
  · intro hs a ha b hb c hc d hd' ne eq
    have swap : a+d=c+b := (swap_eq a b c d).1 eq
    rcases hs a ha d hd' c hc b hb swap with ⟨x,y⟩ | ⟨x,_⟩
    · exact ⟨x,y.symm⟩
    · exact (ne x).elim

/-- At heights at least the grid order, distinct horizontal lags causing
a collision must differ by one. -/
theorem adjacent_lags (n H k l v w : ℤ) (hn : 0<n) (hh : n≤H)
    (order : k<l) (hi : v<n) (lo : -n<w)
    (collision : H*k+v=H*l+w) : l=k+1 ∧ H=v-w := by
  have h : l≤k+1 := by
    by_contra! bad
    have prod := mul_nonneg (show 0≤H by omega) (show 0≤l-k-2 by omega)
    nlinarith
  have h1 : l=k+1 := by omega
  exact ⟨h1,by rw [h1] at collision; nlinarith⟩

/-- Collisions near maximal height involve only four boundary row indices
whose positive offsets sum to k+2. -/
theorem edge_offsets (n k a b c d : ℤ)
    (eq : (n+1-a-b)-(c-(n+1-d))=2*n-k) : a+b+c+d=k+2 := by omega

/-- Weighted inclusion-exclusion for two local difference deficits. -/
theorem common_weight (total a b both : ℝ) (u : a+b-both≤total) :
    a+b-total≤both := by linarith

end CostasBounds
