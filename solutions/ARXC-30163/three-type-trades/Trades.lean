import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace ThreeTypeTrades

structure Row where
  a : ℤ
  b : ℤ
  c : ℤ

def score (M : ℤ) (z : Row) : ℤ := M*z.a + z.b + z.c
def quota (A M : ℤ) : ℤ := (A+1)*M

def wins (A M : ℤ) (z : Row) : Prop :=
  quota A M < score M z ∨
    (score M z = quota A M ∧ z.a = A ∧ 1 ≤ z.b)

def basis (A M : ℤ) (z : Row) : Prop :=
  (0 ≤ z.a ∧ z.a < A ∧ z.b = (A-z.a)*M+1 ∧ z.c = M) ∨
  (z.a = A ∧ z.b = 1 ∧ z.c = M-1) ∨
  (z.a = A+1 ∧ z.b = 0 ∧ z.c = 1)

theorem basis_contact (A M : ℤ) (z : Row) (h : basis A M z) :
    quota A M ≤ score M z ∧ (score M z = quota A M → z.b = 1) := by
  unfold basis at h
  unfold score quota
  rcases h with ⟨_, _, hb, hc⟩ | ⟨ha,hb,hc⟩ | ⟨ha,hb,hc⟩
  · rw [hb,hc]; constructor
    · nlinarith
    · intro h; nlinarith
  · rw [ha,hb,hc]; constructor
    · nlinarith
    · intro h; nlinarith
  · rw [ha,hb,hc]; constructor
    · nlinarith
    · intro h; nlinarith

theorem losing_contact (A M : ℤ) (z : Row) (hM : 0 ≤ M)
    (hb : 0 ≤ z.b) (hc : 0 ≤ z.c) (cap : z.c ≤ M)
    (hl : ¬wins A M z) :
    score M z ≤ quota A M ∧ (score M z = quota A M → z.b = 0 ∨ M ≤ z.b) := by
  constructor
  · exact le_of_not_gt (fun h => hl (Or.inl h))
  · intro tie
    by_cases h : z.a < A
    · right
      have hx := mul_nonneg hM (show 0 ≤ A-z.a-1 by omega)
      unfold score quota at tie
      nlinarith
    · by_cases e : z.a = A
      · left
        have hn : ¬ 1 ≤ z.b := fun hp => hl (Or.inr ⟨tie,e,hp⟩)
        omega
      · left
        have hx := mul_nonneg hM (show 0 ≤ z.a-(A+1) by omega)
        unfold score quota at tie
        nlinarith

private theorem nonnegSum {α : Type} (l : List α) (f : α → ℤ)
    (h : ∀ z ∈ l, 0 ≤ f z) : 0 ≤ (l.map f).sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simpa using add_nonneg hz ht

private theorem allContact {α : Type} (l : List α) (f : α → ℤ)
    (h : ∀ z ∈ l, 0 ≤ f z) (zero : (l.map f).sum = 0) :
    ∀ z ∈ l, f z = 0 := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := h z (by simp)
    have ht : ∀ x ∈ l, 0 ≤ f x := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have hs := nonnegSum l f ht
    simp only [List.map_cons, List.sum_cons] at zero
    have z0 : f z = 0 := by omega
    have rest := ih ht (show (l.map f).sum = 0 by omega)
    intro x hx
    rcases List.mem_cons.mp hx with rfl | hm
    · exact z0
    · exact rest x hm

private theorem gapSum (l : List ℤ) (M : ℤ) (hm : 0 ≤ M)
    (hg : ∀ z ∈ l, z = 0 ∨ M ≤ z) : l.sum = 0 ∨ M ≤ l.sum := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := hg z (by simp)
    have ht := ih (fun x hx => hg x (List.mem_cons_of_mem _ hx))
    simp only [List.sum_cons]
    rcases hz with h | h <;> rcases ht with t | t <;> omega

private theorem ones {α : Type} (l : List α) (f : α → ℤ) (h : ∀ z ∈ l, f z = 1) :
    (l.map f).sum = (l.length : ℤ) := by
  induction l with
  | nil => simp
  | cons z l ih =>
    have hz := h z (by simp)
    have ht := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    simp [hz,ht,add_comm]

/-- Coordinate conservation implies score balance by linearity. On a list
of winner/loser pairs, score balance and middle-coordinate conservation
alone suffice for the sharp lower bound. -/
theorem invariant_trade_lower (A M : ℤ) (pairs : List (Row × Row))
    (hm : 0 ≤ M) (pos : 0 < pairs.length)
    (win : ∀ p ∈ pairs, basis A M p.1)
    (loss : ∀ p ∈ pairs, ¬wins A M p.2)
    (caps : ∀ p ∈ pairs, 0 ≤ p.2.b ∧ 0 ≤ p.2.c ∧ p.2.c ≤ M)
    (balanced : (pairs.map (fun p => score M p.1 - score M p.2)).sum = 0)
    (middle : (pairs.map (fun p => p.1.b)).sum = (pairs.map (fun p => p.2.b)).sum) :
    M ≤ (pairs.length : ℤ) := by
  have sides (p : Row × Row) (hp : p ∈ pairs) := basis_contact A M p.1 (win p hp)
  have other (p : Row × Row) (hp : p ∈ pairs) := losing_contact A M p.2 hm
    (caps p hp).1 (caps p hp).2.1 (caps p hp).2.2 (loss p hp)
  have touch := allContact pairs (fun p => score M p.1 - score M p.2)
    (fun p hp => sub_nonneg.mpr (le_trans (other p hp).1 (sides p hp).1)) balanced
  have eqs (p : Row × Row) (hp : p ∈ pairs) :
      score M p.1 = quota A M ∧ score M p.2 = quota A M := by
    have hw := (sides p hp).1
    have hl := (other p hp).1
    have hz := touch p hp
    dsimp at hz
    omega
  have count := ones pairs (fun p => p.1.b)
    (fun p hp => (sides p hp).2 (eqs p hp).1)
  have gap := gapSum (pairs.map (fun p => p.2.b)) M hm (by
    intro z hz
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
    exact (other p hp).2 (eqs p hp).2)
  omega

theorem attaining_trade (A M : ℤ) :
    M*A = (A+1)+(M-2)*A+(A-1) ∧
    M*1 = 0+(M-2)*0+M ∧ M*(M-1) = 0+(M-2)*M+M := by
  constructor
  · ring
  · constructor <;> ring

end ThreeTypeTrades
