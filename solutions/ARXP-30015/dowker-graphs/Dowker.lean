import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace GraphDowker

variable {V : Type*}

def Separated (R : V → V → Prop) (L : Set V) : Prop :=
  ∀ x ∈ L, ∀ y ∈ L, x ≠ y → ¬ R x y

def Cover (R : V → V → Prop) (L : Set V) : Prop := ∀ v, ∃ x ∈ L, R v x

/-- Sparse covering sets are exactly maximal independent sets for the
symmetric reflexive threshold relation, even without finiteness. -/
theorem net_iff_maximal (R : V → V → Prop) (refl : ∀ x, R x x)
    (symm : ∀ x y, R x y → R y x) (L : Set V) :
    Separated R L ∧ Cover R L ↔
    Separated R L ∧ ∀ M, L ⊆ M → Separated R M → M ⊆ L := by
  classical
  constructor
  · rintro ⟨hs,hc⟩
    refine ⟨hs, ?_⟩
    intro M sub sep v hv
    by_contra hn
    obtain ⟨x,hx,he⟩ := hc v
    exact sep v hv x (sub hx) (fun e => hn (e ▸ hx)) he
  · rintro ⟨hs,hm⟩
    refine ⟨hs, ?_⟩
    intro v
    by_contra missing
    have absent : v ∉ L := fun h => missing ⟨v,h,refl v⟩
    have larger : Separated R (insert v L) := by
      intro a ha b hb hab edge
      rcases Set.mem_insert_iff.mp ha with rfl | ha
      · rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact hab rfl
        · exact missing ⟨b,hb,edge⟩
      · rcases Set.mem_insert_iff.mp hb with rfl | hb
        · exact missing ⟨a,ha,symm _ _ edge⟩
        · exact hs a ha b hb hab edge
    exact absent (hm (insert v L) (Set.subset_insert _ _) larger (Set.mem_insert _ _))

def Face {W L : Type*} (d : W → L → ℝ) (scale : ℝ) (simplex : Set L) : Prop :=
  ∃ w, ∀ l ∈ simplex, d w l ≤ scale

/-- A uniform one-sided perturbation transports every Dowker simplex. -/
theorem face_shift {W L : Type*} (d d' : W → L → ℝ) (e a : ℝ)
    (bound : ∀ w l, d' w l ≤ d w l + e) (s : Set L) :
    Face d a s → Face d' (a+e) s := by
  rintro ⟨w,hw⟩
  exact ⟨w, fun l hl => (bound w l).trans (add_le_add_right (hw l hl) e)⟩

/-- Neighborhood domination transfers all faces of the witness-side dual. -/
theorem dual_faces {W : Type*} (d : W → V → ℝ) (L M : Set V) (a : ℝ)
    (dom : ∀ l ∈ L, ∃ v ∈ M, ∀ w, d w l ≤ a → d w v ≤ a) (s : Set W) :
    (∃ l ∈ L, ∀ w ∈ s, d w l ≤ a) → ∃ v ∈ M, ∀ w ∈ s, d w v ≤ a := by
  rintro ⟨l,hl,h⟩
  obtain ⟨v,hv,e⟩ := dom l hl
  exact ⟨v,hv,fun w hw => e w (h w hw)⟩

/-- With all vertices as witnesses, an equilateral graph has only point
simplices below one and every simplex at scale one. This holds for every
landmark selection by restricting the simplex to the landmarks. -/
theorem equilateral_faces [Nonempty V] [DecidableEq V] (a : ℝ) (ha : 0 ≤ a) (s : Set V) :
    Face (fun w v : V => if w=v then 0 else 1) a s ↔
      1 ≤ a ∨ ∃ w : V, ∀ v ∈ s, v=w := by
  constructor
  · rintro ⟨w,hw⟩
    by_cases h : 1 ≤ a
    · exact Or.inl h
    · refine Or.inr ⟨w,?_⟩
      intro v hv
      by_contra ne
      have e := hw v hv
      simp [Ne.symm ne] at e
      exact h e
  · rintro (large | ⟨w,hw⟩)
    · refine ⟨Classical.choice (inferInstance : Nonempty V), ?_⟩
      intro v _
      split <;> assumption
    · refine ⟨w,?_⟩
      intro v hv
      rw [hw v hv, if_pos rfl]
      exact ha

end GraphDowker
