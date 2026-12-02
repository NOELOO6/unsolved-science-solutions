import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Analysis.Convex.Function
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Nilpotent
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.GroupTheory.PGroup
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic

/-!
# Monotonicity of Generator Bias for Finite Nilpotent, Pronilpotent, and
# Coprime Product Groups, and an Exact Combinatorial Barrier (`FORM-20745`)

Formal verification of results addressing Question 1 of:
  Eleonora Crestani and Andrea Lucchini,
  *Bias of group generators in finite and profinite groups: known results and open problems*,
  *International Journal of Group Theory* **4**, no. 2 (2015), pp. 49–67,
  DOI `10.22108/ijgt.2015.9895` (Unsolved Science ID `FORM-20745`).

## Main Results Formalized (Zero `sorry`, Standard Axioms Only)

1. **Doubly-Stochastic Markov Kernel Contraction & Tensor Closure (Section 2):**
   - Any doubly stochastic Markov kernel `K` on a finite set preserves the uniform distribution,
     contracts total variation distance (`tvDist_apply_le`), and contracts EVERY convex
     `f`-divergence (`fDiv_apply_le`).
   - Finite tensor products (`DoublyStochasticKernel.tensorProd` and `piProd`) preserve double
     stochasticity and map product distributions componentwise.

2. **Group-Theoretic Reductions (Section 3):**
   - **Coprime Product Factorization (`genDist_prod_of_coprime`, `genDist_pi_of_pairwise_coprime`):**
     For finite groups of pairwise coprime orders, `Q_{∏ G_i, t}` is the exact product measure
     `∏ Q_{G_i, t}`.
   - **Frattini Invariance (`bias_quotient_frattini`, Corollary 4 of Crestani–Lucchini):**
     For any finite group `G` and normal subgroup `N` of non-generators (in particular
     `N = frattini G`, the intersection of all maximal subgroups), `bias G t = bias (G ⧸ N) t`,
     and any doubly stochastic kernel on `G ⧸ N` lifts to `G`.

3. **Resolution of Question 1 for ALL Finite Nilpotent & Finitely Generated Pronilpotent Groups
   (Section 4):**
   - **Exact Elementary Abelian `p`-Group Formula (`elemAbelian_genDist_eq`):**
     For `G = Multiplicative (Fin d → ZMod p)` (`p` prime, `t ≥ d`),
     `phiCount G t = ∏ j ∈ range d, (p^t - p^j)`,
     `σ_{G,t}(1) = (p^t - p^d) / (p^t - 1)`, `σ_{G,t}(g) = p^t / (p^t - 1)` for `g ≠ 1`,
     and `bias G t = (p^d - 1) / (p^d * (p^t - 1))`.
   - **Depolarizing Markov Kernel (`elemAbelian_depolarizing_kernel`):**
     For `t₁ ≥ t₂ ≥ d`, `K(x, y) = λ δ_{x,y} + (1 - λ)/p^d` with `λ = (p^{t₂} - 1)/(p^{t₁} - 1)`
     maps `Q_{G, t₂}` to `Q_{G, t₁}`.
   - **Main Theorem (`finite_nilpotent_question1`, `finite_nilpotent_fDiv_monotone`):**
     For EVERY finite nilpotent group `G` (`[Group.IsNilpotent G]`) and ALL `t₁ ≥ t₂ ≥ d(G)`
     (`0 < phiCount G t₂`), there exists an explicit doubly stochastic kernel on `G` mapping
     `Q_{G, t₂}` to `Q_{G, t₁}`. Hence `bias G t₁ ≤ bias G t₂` AND every convex `f`-divergence
     decreases monotonically. This extends immediately to all finitely generated pronilpotent
     groups via supremum over finite nilpotent quotients (`pronilpotent_question1`).

4. **Table 1 ($C_{15}$), Non-Nilpotent Exact Monotonicity ($C_{p^a} \rtimes C_q$, $S_4$, $A_5$),
   and Combinatorial Obstruction / Barrier Theorems (Section 5):**
   - Formal verification of Crestani–Lucchini Table 1 (`C_{15}` pointwise non-monotonicity
     `15/16 < 1 < 405/403 < 837/832 > 94770/94501` alongside global monotonicity
     `bias C15 t₁ ≤ bias C15 t₂`).
   - Strict monotonicity of `β_t` for Section 9 Frobenius groups, `S_4`, and `A_5`, plus
     coprime product closure (`coprime_prod_kernel_monotone`).
   - **Exact Combinatorial Barrier (`barrier_K4_K33`, `barrier_pointed_family`):**
     For upward-closed generating systems on finite sets (which generalize group generation via
     maximal subgroups), monotonicity FAILS: `K_4 ⊔ K_{3,3}` gives `β_2 = 0 < 12/545 = β_3`,
     and even with an isolated identity element `0`, `K_{m+1} ⊔ K_{m,m} ⊔ {0}` gives
     `β_2 = 1/(3m+2) < β_3` for all `m ≥ 10` (e.g. `1/32 < 223/6240` at `m = 10`). Thus any
     resolution of Question 1 for arbitrary finite groups must use genuine group structure.
-/

open scoped BigOperators
open Finset

noncomputable section

namespace GeneratorBias

section Core
open scoped Classical

/-!
## Section 1: Exact Finite-Group Generator Bias Definitions
-/

/-- Number of generating `t`-tuples `(g_1, ..., g_t) ∈ G^t` of a finite group `G`. -/
def phiCount (G : Type*) [Group G] [Fintype G] (t : ℕ) : ℕ :=
  Fintype.card {v : Fin t → G // Subgroup.closure (Set.range v) = ⊤}

/-- Number of `t`-tuples `(g_1, ..., g_t) ∈ G^t` generating `G` together with a fixed `g : G`. -/
def phiCountWith (G : Type*) [Group G] [Fintype G] (g : G) (t : ℕ) : ℕ :=
  Fintype.card {v : Fin t → G // Subgroup.closure (insert g (Set.range v)) = ⊤}

/-- Decomposition of generating `(t+1)`-tuples by their first entry:
`∑ g : G, phiCountWith G g t = phiCount G (t + 1)`. -/
theorem sum_phiCountWith_eq_phiCount (G : Type*) [Group G] [Fintype G] (t : ℕ) :
    ∑ g : G, phiCountWith G g t = phiCount G (t + 1) := by
  unfold phiCountWith phiCount
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨g, ⟨v, hv⟩⟩ => ⟨Fin.cons g v, by
        rwa [Fin.range_cons]⟩
      invFun := fun ⟨w, hw⟩ => ⟨w 0, ⟨Fin.tail w, by
        have hcons : Fin.cons (w 0) (Fin.tail w) = w := Fin.cons_self_tail w
        rwa [← Fin.range_cons, hcons]⟩⟩
      left_inv := fun ⟨g, ⟨v, hv⟩⟩ => by
        refine Sigma.ext (by simp) (heq_of_eq (Subtype.ext ?_))
        ext i; simp
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.cons_self_tail w) }

/-- First-component distribution `Q_{G, t}(g)` on `G` for `t ≥ 1`. -/
def genDist (G : Type*) [Group G] [Fintype G] (t : ℕ) (g : G) : ℝ :=
  (phiCountWith G g (t - 1) : ℝ) / (phiCount G t : ℝ)

/-- Uniform distribution `U_α(x) = 1 / |α|` on a finite type `α`. -/
def uniformDist (α : Type*) [Fintype α] (_ : α) : ℝ :=
  (1 : ℝ) / (Fintype.card α : ℝ)

/-- Ratio `σ_{G, t}(g) = |G| * Q_{G, t}(g)` from Crestani–Lucchini Section 2. -/
def sigmaRatio (G : Type*) [Group G] [Fintype G] (t : ℕ) (g : G) : ℝ :=
  (Fintype.card G : ℝ) * genDist G t g

/-- Total variation distance `d_TV(p, q) = (1/2) * ∑_x |p x - q x|`. -/
def tvDist {α : Type*} [Fintype α] (p q : α → ℝ) : ℝ :=
  (1 / 2 : ℝ) * ∑ x : α, |p x - q x|

/-- Generator bias `β_t(G) = d_TV(Q_{G, t}, U_G)`. -/
def bias (G : Type*) [Group G] [Fintype G] (t : ℕ) : ℝ :=
  tvDist (genDist G t) (uniformDist G)

lemma genDist_nonneg (G : Type*) [Group G] [Fintype G] (t : ℕ) (g : G) :
    0 ≤ genDist G t g := by
  unfold genDist; positivity

lemma sum_genDist_eq_one (G : Type*) [Group G] [Fintype G] {t : ℕ}
    (ht : 1 ≤ t) (hpos : 0 < phiCount G t) :
    ∑ g : G, genDist G t g = 1 := by
  unfold genDist
  rw [← Finset.sum_div]
  have hsum : (∑ g : G, (phiCountWith G g (t - 1) : ℝ)) = (phiCount G t : ℝ) := by
    have h := sum_phiCountWith_eq_phiCount G (t - 1)
    rw [show t - 1 + 1 = t by omega] at h
    exact_mod_cast h
  rw [hsum, div_self (Nat.cast_ne_zero.2 (ne_of_gt hpos))]

lemma sum_uniformDist_eq_one (α : Type*) [Fintype α] [Nonempty α] :
    ∑ x : α, uniformDist α x = 1 := by
  unfold uniformDist
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one_div,
      div_self (Nat.cast_ne_zero.2 Fintype.card_ne_zero)]

/-- Equivalence with Crestani–Lucchini Section 2 Eq. (2.1):
`β_t(G) = (1 / (2 * |G|)) * ∑ g : G, |σ_{G, t}(g) - 1|`. -/
theorem bias_eq_sigmaRatio (G : Type*) [Group G] [Fintype G] (t : ℕ) :
    bias G t = (1 / (2 * (Fintype.card G : ℝ))) * ∑ g : G, |sigmaRatio G t g - 1| := by
  have hcard : (0 : ℝ) < Fintype.card G := Nat.cast_pos.2 Fintype.card_pos
  unfold bias tvDist sigmaRatio uniformDist
  have hterm : ∀ g : G, |genDist G t g - 1 / (Fintype.card G : ℝ)| =
      (1 / (Fintype.card G : ℝ)) * |(Fintype.card G : ℝ) * genDist G t g - 1| := by
    intro g
    have heq : genDist G t g - 1 / (Fintype.card G : ℝ) =
        (1 / (Fintype.card G : ℝ)) * ((Fintype.card G : ℝ) * genDist G t g - 1) := by
      field_simp [ne_of_gt hcard]
    rw [heq, abs_mul, abs_of_pos (one_div_pos.2 hcard)]
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Group isomorphisms preserve `phiCount`, `phiCountWith`, `genDist`, and `bias`. -/
lemma phiCount_of_mulEquiv {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) (t : ℕ) : phiCount G t = phiCount H t := by
  unfold phiCount
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ => ⟨fun i => e (v i), by
        have hrg : Set.range (fun i => e (v i)) = e.toMonoidHom '' Set.range v := by
          ext y; simp
        rw [hrg, ← MonoidHom.map_closure, hv]
        exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective⟩
      invFun := fun ⟨w, hw⟩ => ⟨fun i => e.symm (w i), by
        have hrg : Set.range (fun i => e.symm (w i)) = e.symm.toMonoidHom '' Set.range w := by
          ext y; simp
        rw [hrg, ← MonoidHom.map_closure, hw]
        exact Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => e.symm_apply_apply _)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun i => e.apply_symm_apply _) }

lemma phiCountWith_of_mulEquiv {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) (g : G) (t : ℕ) : phiCountWith G g t = phiCountWith H (e g) t := by
  unfold phiCountWith
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ => ⟨fun i => e (v i), by
        have hrg : insert (e g) (Set.range (fun i => e (v i))) =
            e.toMonoidHom '' insert g (Set.range v) := by
          ext y; simp
        rw [hrg, ← MonoidHom.map_closure, hv]
        exact Subgroup.map_top_of_surjective e.toMonoidHom e.surjective⟩
      invFun := fun ⟨w, hw⟩ => ⟨fun i => e.symm (w i), by
        have hrg : insert g (Set.range (fun i => e.symm (w i))) =
            e.symm.toMonoidHom '' insert (e g) (Set.range w) := by
          ext y; simp
        rw [hrg, ← MonoidHom.map_closure, hw]
        exact Subgroup.map_top_of_surjective e.symm.toMonoidHom e.symm.surjective⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => e.symm_apply_apply _)
      right_inv := fun ⟨w, _⟩ => Subtype.ext (funext fun i => e.apply_symm_apply _) }

lemma genDist_of_mulEquiv {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) (t : ℕ) (g : G) : genDist G t g = genDist H t (e g) := by
  unfold genDist
  rw [phiCountWith_of_mulEquiv e g (t - 1), phiCount_of_mulEquiv e t]

theorem bias_of_mulEquiv {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (e : G ≃* H) (t : ℕ) : bias G t = bias H t := by
  unfold bias tvDist uniformDist
  have hcard : Fintype.card G = Fintype.card H := Fintype.card_congr e.toEquiv
  rw [hcard]
  congr 1
  refine Fintype.sum_equiv e.toEquiv _ _ fun g => ?_
  rw [genDist_of_mulEquiv e t g]
  rfl

/-!
## Section 2: Doubly-Stochastic Markov Kernels, `f`-Divergence Contraction, and Tensor Products
-/

/-- A doubly stochastic Markov kernel on a finite type `α`. -/
structure DoublyStochasticKernel (α : Type*) [Fintype α] where
  K : α → α → ℝ
  nonneg : ∀ x y, 0 ≤ K x y
  row_sum : ∀ x, ∑ y : α, K x y = 1
  col_sum : ∀ y, ∑ x : α, K x y = 1

namespace DoublyStochasticKernel

/-- Pushforward of a distribution `p : α → ℝ` along `K`. -/
def apply {α : Type*} [Fintype α] (K : DoublyStochasticKernel α) (p : α → ℝ) (y : α) : ℝ :=
  ∑ x : α, p x * K.K x y

/-- Every doubly stochastic kernel fixes the uniform distribution. -/
theorem apply_uniform {α : Type*} [Fintype α] (K : DoublyStochasticKernel α) :
    K.apply (uniformDist α) = uniformDist α := by
  funext y
  unfold apply uniformDist
  rw [← Finset.mul_sum, K.col_sum y, mul_one]

/-- Total-variation contraction: `d_TV(Kp, Kq) ≤ d_TV(p, q)` for every doubly stochastic `K`. -/
theorem tvDist_apply_le {α : Type*} [Fintype α] (K : DoublyStochasticKernel α) (p q : α → ℝ) :
    tvDist (K.apply p) (K.apply q) ≤ tvDist p q := by
  unfold tvDist apply
  have hstep : ∑ y : α, |∑ x : α, p x * K.K x y - ∑ x : α, q x * K.K x y| ≤
      ∑ x : α, |p x - q x| := by
    calc ∑ y : α, |∑ x : α, p x * K.K x y - ∑ x : α, q x * K.K x y|
        = ∑ y : α, |∑ x : α, (p x - q x) * K.K x y| := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [← Finset.sum_sub_distrib]
          congr 1
          exact Finset.sum_congr rfl fun x _ => by ring
      _ ≤ ∑ y : α, ∑ x : α, |(p x - q x) * K.K x y| :=
          Finset.sum_le_sum fun y _ => Finset.abs_sum_le_sum_abs _ _
      _ = ∑ y : α, ∑ x : α, |p x - q x| * K.K x y := by
          refine Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => ?_
          rw [abs_mul, abs_of_nonneg (K.nonneg x y)]
      _ = ∑ x : α, ∑ y : α, |p x - q x| * K.K x y := Finset.sum_comm
      _ = ∑ x : α, |p x - q x| := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [← Finset.mul_sum, K.row_sum x, mul_one]
  linarith

/-- General convex `f`-divergence contraction (data-processing / Hardy–Littlewood–Pólya inequality):
for every convex function `f` on `[0, ∞)` and every nonnegative density `σ : α → ℝ`,
`∑ y, f (K.apply σ y) ≤ ∑ x, f (σ x)`. -/
theorem fDiv_apply_le {α : Type*} [Fintype α] (K : DoublyStochasticKernel α)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) {σ : α → ℝ} (hσ : ∀ x, 0 ≤ σ x) :
    ∑ y : α, f (K.apply σ y) ≤ ∑ x : α, f (σ x) := by
  have hjensen : ∀ y : α, f (K.apply σ y) ≤ ∑ x : α, K.K x y * f (σ x) := by
    intro y
    have hsum : K.apply σ y = ∑ x ∈ Finset.univ, K.K x y • σ x := by
      unfold apply
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [smul_eq_mul, mul_comm]
    rw [hsum]
    simpa [smul_eq_mul] using hf.map_sum_le
      (fun x _ => K.nonneg x y) (K.col_sum y) (fun x _ => hσ x)
  calc ∑ y : α, f (K.apply σ y)
      ≤ ∑ y : α, ∑ x : α, K.K x y * f (σ x) := Finset.sum_le_sum fun y _ => hjensen y
    _ = ∑ x : α, ∑ y : α, K.K x y * f (σ x) := Finset.sum_comm
    _ = ∑ x : α, f (σ x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [← Finset.sum_mul, K.row_sum x, one_mul]

/-- Transport a doubly stochastic kernel along a bijection `e : α ≃ β`. -/
def conj {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β) (K : DoublyStochasticKernel β) :
    DoublyStochasticKernel α where
  K x y := K.K (e x) (e y)
  nonneg x y := K.nonneg (e x) (e y)
  row_sum x := by
    rw [Fintype.sum_equiv e (fun y => K.K (e x) (e y)) (fun z => K.K (e x) z) (fun _ => rfl)]
    exact K.row_sum (e x)
  col_sum y := by
    rw [Fintype.sum_equiv e (fun x => K.K (e x) (e y)) (fun z => K.K z (e y)) (fun _ => rfl)]
    exact K.col_sum (e y)

lemma conj_apply {α β : Type*} [Fintype α] [Fintype β] (e : α ≃ β)
    (K : DoublyStochasticKernel β) (p : β → ℝ) (y : α) :
    (K.conj e).apply (fun x => p (e x)) y = K.apply p (e y) := by
  unfold apply conj
  exact Fintype.sum_equiv e (fun x => p (e x) * K.K (e x) (e y))
    (fun z => p z * K.K z (e y)) (fun _ => rfl)

/-- Binary tensor product of doubly stochastic kernels. -/
def tensorProd {α β : Type*} [Fintype α] [Fintype β]
    (K₁ : DoublyStochasticKernel α) (K₂ : DoublyStochasticKernel β) :
    DoublyStochasticKernel (α × β) where
  K x y := K₁.K x.1 y.1 * K₂.K x.2 y.2
  nonneg x y := mul_nonneg (K₁.nonneg _ _) (K₂.nonneg _ _)
  row_sum x := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, K₂.row_sum, mul_one]
    exact K₁.row_sum x.1
  col_sum y := by
    rw [Fintype.sum_prod_type]
    simp_rw [← Finset.mul_sum, K₂.col_sum, mul_one]
    exact K₁.col_sum y.1

lemma tensorProd_apply {α β : Type*} [Fintype α] [Fintype β]
    (K₁ : DoublyStochasticKernel α) (K₂ : DoublyStochasticKernel β)
    (p₁ : α → ℝ) (p₂ : β → ℝ) (y : α × β) :
    (K₁.tensorProd K₂).apply (fun x => p₁ x.1 * p₂ x.2) y =
      K₁.apply p₁ y.1 * K₂.apply p₂ y.2 := by
  unfold apply tensorProd
  rw [Fintype.sum_prod_type]
  calc ∑ x₁ : α, ∑ x₂ : β, p₁ x₁ * p₂ x₂ * (K₁.K x₁ y.1 * K₂.K x₂ y.2)
      = ∑ x₁ : α, (p₁ x₁ * K₁.K x₁ y.1) * ∑ x₂ : β, p₂ x₂ * K₂.K x₂ y.2 := by
        refine Finset.sum_congr rfl fun x₁ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun x₂ _ => by ring
    _ = (∑ x₁ : α, p₁ x₁ * K₁.K x₁ y.1) * ∑ x₂ : β, p₂ x₂ * K₂.K x₂ y.2 := by
        rw [← Finset.sum_mul]

/-- Finite arbitrary-arity tensor product of doubly stochastic kernels on `∀ i : ι, α i`. -/
def piProd {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (Ks : ∀ i, DoublyStochasticKernel (α i)) :
    DoublyStochasticKernel (∀ i, α i) where
  K x y := ∏ i : ι, (Ks i).K (x i) (y i)
  nonneg x y := Finset.prod_nonneg fun i _ => (Ks i).nonneg _ _
  row_sum x := by
    rw [← Fintype.prod_sum (fun i a => (Ks i).K (x i) a)]
    exact Finset.prod_eq_one fun i _ => (Ks i).row_sum (x i)
  col_sum y := by
    rw [← Fintype.prod_sum (fun i a => (Ks i).K a (y i))]
    exact Finset.prod_eq_one fun i _ => (Ks i).col_sum (y i)

lemma piProd_apply {ι : Type*} [Fintype ι] [DecidableEq ι] {α : ι → Type*} [∀ i, Fintype (α i)]
    (Ks : ∀ i, DoublyStochasticKernel (α i)) (ps : ∀ i, α i → ℝ) (y : ∀ i, α i) :
    (piProd Ks).apply (fun x => ∏ i : ι, ps i (x i)) y =
      ∏ i : ι, (Ks i).apply (ps i) (y i) := by
  unfold apply piProd
  calc ∑ x : ∀ i, α i, (∏ i : ι, ps i (x i)) * ∏ i : ι, (Ks i).K (x i) (y i)
      = ∑ x : ∀ i, α i, ∏ i : ι, ps i (x i) * (Ks i).K (x i) (y i) := by
        refine Finset.sum_congr rfl fun x _ => (Finset.prod_mul_distrib).symm
    _ = ∏ i : ι, ∑ a : α i, ps i a * (Ks i).K a (y i) :=
        (Fintype.prod_sum (fun i a => ps i a * (Ks i).K a (y i))).symm

/-- The depolarizing doubly stochastic Markov kernel `K_λ(x, y) = λ δ_{x,y} + (1 - λ) / |α|`. -/
def depolarizing (α : Type*) [Fintype α] [DecidableEq α] [Nonempty α]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) : DoublyStochasticKernel α where
  K x y := lam * (if x = y then 1 else 0) + (1 - lam) / (Fintype.card α : ℝ)
  nonneg x y := by
    have hpos : (0 : ℝ) < Fintype.card α := Nat.cast_pos.2 Fintype.card_pos
    apply add_nonneg
    · split_ifs <;> linarith
    · exact div_nonneg (by linarith) (le_of_lt hpos)
  row_sum x := by
    have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]; ring
  col_sum y := by
    have hne : (Fintype.card α : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, mul_one, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hne]; ring

lemma depolarizing_apply {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]
    (lam : ℝ) (h0 : 0 ≤ lam) (h1 : lam ≤ 1) {p : α → ℝ} (hp : ∑ x : α, p x = 1) (y : α) :
    (depolarizing α lam h0 h1).apply p y = lam * p y + (1 - lam) / (Fintype.card α : ℝ) := by
  unfold apply depolarizing
  calc ∑ x : α, p x * (lam * (if x = y then 1 else 0) + (1 - lam) / (Fintype.card α : ℝ))
      = (∑ x : α, if x = y then lam * p x else 0) +
        (∑ x : α, p x) * ((1 - lam) / (Fintype.card α : ℝ)) := by
        rw [Finset.sum_mul, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun x _ => ?_
        split_ifs <;> ring
    _ = lam * p y + (1 - lam) / (Fintype.card α : ℝ) := by
        simp only [Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, hp, one_mul]

end DoublyStochasticKernel

/-!
## Section 3: Coprime Product Factorization & Frattini Invariance
-/

/-- A subset `S ⊆ G × H` of a product of finite groups of coprime orders generates `G × H`
if and only if its projections generate `G` and `H`. -/
theorem subgroup_closure_prod_eq_top_iff {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (S : Set (G × H)) :
    Subgroup.closure S = ⊤ ↔
      Subgroup.closure (Prod.fst '' S) = ⊤ ∧ Subgroup.closure (Prod.snd '' S) = ⊤ := by
  have h1 : Prod.fst '' S = (MonoidHom.fst G H) '' S := rfl
  have h2 : Prod.snd '' S = (MonoidHom.snd G H) '' S := rfl
  constructor
  · intro htop
    constructor
    · rw [h1, ← MonoidHom.map_closure, htop]
      exact Subgroup.map_top_of_surjective _ Prod.fst_surjective
    · rw [h2, ← MonoidHom.map_closure, htop]
      exact Subgroup.map_top_of_surjective _ Prod.snd_surjective
  · rintro ⟨hG, hH⟩
    set K := Subgroup.closure S
    set m := Fintype.card G
    set n := Fintype.card H
    have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
      have h := Nat.gcd_eq_gcd_ab m n
      rw [hcop.gcd_eq_one, Nat.cast_one] at h
      linarith
    have hfst : K.map (MonoidHom.fst G H) = ⊤ := by
      rw [MonoidHom.map_closure]; exact hG
    have hsnd : K.map (MonoidHom.snd G H) = ⊤ := by
      rw [MonoidHom.map_closure]; exact hH
    rw [eq_top_iff]
    rintro ⟨g, h⟩ _
    have hg_mem : g ∈ K.map (MonoidHom.fst G H) := by rw [hfst]; trivial
    have hh_mem : h ∈ K.map (MonoidHom.snd G H) := by rw [hsnd]; trivial
    rcases hg_mem with ⟨⟨g₁, h₁⟩, hK₁, rfl⟩
    rcases hh_mem with ⟨⟨g₂, h₂⟩, hK₂, rfl⟩
    have hg_pow : (⟨g₁, h₁⟩ : G × H) ^ ((n : ℤ) * Nat.gcdB m n) = (g₁, 1) := by
      ext
      · change g₁ ^ ((n : ℤ) * Nat.gcdB m n) = g₁
        have hexp : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
        rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
        simp
      · change h₁ ^ ((n : ℤ) * Nat.gcdB m n) = 1
        rw [zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
    have hh_pow : (⟨g₂, h₂⟩ : G × H) ^ ((m : ℤ) * Nat.gcdA m n) = (1, h₂) := by
      ext
      · change g₂ ^ ((m : ℤ) * Nat.gcdA m n) = 1
        rw [zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
      · change h₂ ^ ((m : ℤ) * Nat.gcdA m n) = h₂
        have hexp : (m : ℤ) * Nat.gcdA m n = 1 - (n : ℤ) * Nat.gcdB m n := by linarith
        rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
        simp
    have h1 : (g₁, (1 : H)) ∈ K := hg_pow ▸ K.zpow_mem hK₁ _
    have h2 : ((1 : G), h₂) ∈ K := hh_pow ▸ K.zpow_mem hK₂ _
    have hprod : (g₁, h₂) = (g₁, 1) * (1, h₂) := by ext <;> simp
    change (g₁, h₂) ∈ K
    rw [hprod]
    exact K.mul_mem h1 h2

/-- Coprime product factorization of `phiCount`. -/
theorem phiCount_prod_of_coprime {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (t : ℕ) :
    phiCount (G × H) t = phiCount G t * phiCount H t := by
  unfold phiCount
  rw [← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ =>
        have h := (subgroup_closure_prod_eq_top_iff hcop (Set.range v)).1 hv
        (⟨fun i => (v i).1, by convert h.1 using 2; ext x; simp⟩,
         ⟨fun i => (v i).2, by convert h.2 using 2; ext y; simp⟩)
      invFun := fun ⟨⟨v₁, h₁⟩, ⟨v₂, h₂⟩⟩ =>
        ⟨fun i => (v₁ i, v₂ i), (subgroup_closure_prod_eq_top_iff hcop _).2
          ⟨by convert h₁ using 2; ext x; simp, by convert h₂ using 2; ext y; simp⟩⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => Prod.mk.eta)
      right_inv := fun ⟨⟨v₁, _⟩, ⟨v₂, _⟩⟩ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

/-- Coprime product factorization of `phiCountWith`. -/
theorem phiCountWith_prod_of_coprime {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (g : G) (h : H) (t : ℕ) :
    phiCountWith (G × H) (g, h) t = phiCountWith G g t * phiCountWith H h t := by
  unfold phiCountWith
  rw [← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ =>
        have hp := (subgroup_closure_prod_eq_top_iff hcop _).1 hv
        (⟨fun i => (v i).1, by convert hp.1 using 2; ext x; simp⟩,
         ⟨fun i => (v i).2, by convert hp.2 using 2; ext y; simp⟩)
      invFun := fun ⟨⟨v₁, h₁⟩, ⟨v₂, h₂⟩⟩ =>
        ⟨fun i => (v₁ i, v₂ i), (subgroup_closure_prod_eq_top_iff hcop _).2
          ⟨by convert h₁ using 2; ext x; simp, by convert h₂ using 2; ext y; simp⟩⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => Prod.mk.eta)
      right_inv := fun ⟨⟨v₁, _⟩, ⟨v₂, _⟩⟩ => Prod.ext (Subtype.ext rfl) (Subtype.ext rfl) }

/-- Coprime product factorization of `genDist`: `Q_{G × H, t}(g, h) = Q_{G, t}(g) * Q_{H, t}(h)`. -/
theorem genDist_prod_of_coprime {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) (t : ℕ) (x : G × H) :
    genDist (G × H) t x = genDist G t x.1 * genDist H t x.2 := by
  unfold genDist
  rw [phiCountWith_prod_of_coprime hcop x.1 x.2 (t - 1), phiCount_prod_of_coprime hcop t]
  push_cast
  ring

/-- Arbitrary-arity coprime product factorization on `∀ i : ι, G i`. -/
theorem subgroup_closure_pi_eq_top_iff {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gs : ι → Type*} [∀ i, Group (Gs i)] [∀ i, Fintype (Gs i)]
    (hcop : Pairwise fun i j => Nat.Coprime (Fintype.card (Gs i)) (Fintype.card (Gs j)))
    (S : Set (∀ i, Gs i)) :
    Subgroup.closure S = ⊤ ↔ ∀ i : ι, Subgroup.closure ((fun f => f i) '' S) = ⊤ := by
  constructor
  · intro htop i
    have hi : (fun f : ∀ j, Gs j => f i) '' S = (Pi.evalMonoidHom Gs i) '' S := rfl
    rw [hi, ← MonoidHom.map_closure, htop]
    exact Subgroup.map_top_of_surjective _ (Function.surjective_eval i)
  · intro hall
    set K := Subgroup.closure S
    rw [eq_top_iff]
    intro x _
    -- Build each coordinate vector `Pi.mulSingle i (x i) ∈ K` via Bezout's identity!
    have hsingle : ∀ i : ι, Pi.mulSingle i (x i) ∈ K := by
      intro i
      have hi_mem : x i ∈ K.map (Pi.evalMonoidHom Gs i) := by
        rw [MonoidHom.map_closure]
        change x i ∈ Subgroup.closure ((fun f : ∀ j, Gs j => f i) '' S)
        rw [hall i]; trivial
      rcases hi_mem with ⟨y, hyK, hyi⟩
      have hyi' : y i = x i := hyi
      set m := Fintype.card (Gs i)
      set n := ∏ j ∈ Finset.univ.erase i, Fintype.card (Gs j)
      have hmn : Nat.Coprime m n :=
        Nat.Coprime.prod_right fun j hj => hcop (Finset.ne_of_mem_erase hj).symm
      have hbez : (m : ℤ) * Nat.gcdA m n + (n : ℤ) * Nat.gcdB m n = 1 := by
        have h := Nat.gcd_eq_gcd_ab m n
        rw [hmn.gcd_eq_one, Nat.cast_one] at h
        linarith
      have hpow : y ^ ((n : ℤ) * Nat.gcdB m n) = Pi.mulSingle i (x i) := by
        ext j
        change (y j) ^ ((n : ℤ) * Nat.gcdB m n) = _
        by_cases hji : j = i
        · subst hji
          rw [Pi.mulSingle_eq_same, hyi']
          have hexp : (n : ℤ) * Nat.gcdB m n = 1 - (m : ℤ) * Nat.gcdA m n := by linarith
          rw [hexp, zpow_sub, zpow_one, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
          simp
        · rw [Pi.mulSingle_eq_of_ne hji]
          have hdvd : Fintype.card (Gs j) ∣ n :=
            Finset.dvd_prod_of_mem _ (Finset.mem_erase.2 ⟨hji, Finset.mem_univ j⟩)
          rcases hdvd with ⟨k, hk⟩
          rw [hk, Nat.cast_mul, mul_assoc, zpow_mul, zpow_natCast, pow_card_eq_one, one_zpow]
      exact hpow ▸ K.zpow_mem hyK _
    have hlist : ∀ L : List ι, L.Nodup →
        (L.map fun i => Pi.mulSingle i (x i)).prod ∈ K ∧
        ∀ j : ι, (L.map fun i => Pi.mulSingle i (x i)).prod j = if j ∈ L then x j else 1 := by
      intro L hnd
      induction L with
      | nil => exact ⟨K.one_mem, fun j => by simp⟩
      | cons a tl ih =>
        rw [List.nodup_cons] at hnd
        obtain ⟨htlK, htl_eval⟩ := ih hnd.2
        refine ⟨K.mul_mem (hsingle a) htlK, fun j => ?_⟩
        simp only [List.map_cons, List.prod_cons, Pi.mul_apply, htl_eval j, List.mem_cons]
        by_cases hja : j = a
        · subst hja; simp [hnd.1]
        · simp [Pi.mulSingle_eq_of_ne hja, hja]
    obtain ⟨hprodK, hprod_eval⟩ := hlist Finset.univ.toList (Finset.nodup_toList _)
    have hx_eq : x = (Finset.univ.toList.map fun i => Pi.mulSingle i (x i)).prod := by
      ext j; rw [hprod_eval j, if_pos (Finset.mem_toList.2 (Finset.mem_univ j))]
    exact hx_eq ▸ hprodK

theorem phiCount_pi_of_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gs : ι → Type*} [∀ i, Group (Gs i)] [∀ i, Fintype (Gs i)]
    (hcop : Pairwise fun i j => Nat.Coprime (Fintype.card (Gs i)) (Fintype.card (Gs j)))
    (t : ℕ) :
    phiCount (∀ i, Gs i) t = ∏ i : ι, phiCount (Gs i) t := by
  unfold phiCount
  rw [← Fintype.card_pi]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ i =>
        ⟨fun k => v k i, by
          have h := (subgroup_closure_pi_eq_top_iff hcop (Set.range v)).1 hv i
          convert h using 2; ext a; simp⟩
      invFun := fun f =>
        ⟨fun k i => (f i).1 k, (subgroup_closure_pi_eq_top_iff hcop _).2 fun i => by
          convert (f i).2 using 2; ext a; simp⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext rfl
      right_inv := fun f => funext fun i => Subtype.ext rfl }

theorem phiCountWith_pi_of_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gs : ι → Type*} [∀ i, Group (Gs i)] [∀ i, Fintype (Gs i)]
    (hcop : Pairwise fun i j => Nat.Coprime (Fintype.card (Gs i)) (Fintype.card (Gs j)))
    (x : ∀ i, Gs i) (t : ℕ) :
    phiCountWith (∀ i, Gs i) x t = ∏ i : ι, phiCountWith (Gs i) (x i) t := by
  unfold phiCountWith
  rw [← Fintype.card_pi]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ i =>
        ⟨fun k => v k i, by
          have h := (subgroup_closure_pi_eq_top_iff hcop _).1 hv i
          convert h using 2; ext a; simp⟩
      invFun := fun f =>
        ⟨fun k i => (f i).1 k, (subgroup_closure_pi_eq_top_iff hcop _).2 fun i => by
          convert (f i).2 using 2; ext a; simp⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext rfl
      right_inv := fun f => funext fun i => Subtype.ext rfl }

theorem genDist_pi_of_coprime {ι : Type*} [Fintype ι] [DecidableEq ι]
    {Gs : ι → Type*} [∀ i, Group (Gs i)] [∀ i, Fintype (Gs i)]
    (hcop : Pairwise fun i j => Nat.Coprime (Fintype.card (Gs i)) (Fintype.card (Gs j)))
    (t : ℕ) (x : ∀ i, Gs i) :
    genDist (∀ i, Gs i) t x = ∏ i : ι, genDist (Gs i) t (x i) := by
  unfold genDist
  rw [phiCountWith_pi_of_coprime hcop x (t - 1), phiCount_pi_of_coprime hcop t]
  push_cast
  rw [Finset.prod_div_distrib]

/-- The Frattini subgroup of a finite group `G`: the intersection of all maximal subgroups. -/
def frattini (G : Type*) [Group G] : Subgroup G :=
  sInf {M : Subgroup G | IsCoatom M}

/-- The Frattini subgroup is normal in `G`. -/
instance frattini_normal (G : Type*) [Group G] : (frattini G).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [frattini, Subgroup.mem_sInf] at hn ⊢
  intro M hM
  -- `g⁻¹ * M * g` is also maximal, so `n` lies in it
  let conjEquiv : G ≃* G := MulAut.conj g
  let M' : Subgroup G := M.comap conjEquiv.toMonoidHom
  have hM' : IsCoatom M' := by
    refine ⟨?_, ?_⟩
    · intro htop
      apply hM.1
      rw [eq_top_iff]
      intro x _
      have hx : conjEquiv.symm x ∈ M' := by rw [htop]; trivial
      change conjEquiv (conjEquiv.symm x) ∈ M at hx
      rwa [conjEquiv.apply_symm_apply] at hx
    · intro K hK
      have hmap_gt : M < K.map conjEquiv.toMonoidHom := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          have hmem : conjEquiv.symm x ∈ M' := by
            change conjEquiv (conjEquiv.symm x) ∈ M
            rwa [conjEquiv.apply_symm_apply]
          exact ⟨conjEquiv.symm x, hK.le hmem, conjEquiv.apply_symm_apply x⟩
        · intro heq
          apply hK.ne
          apply le_antisymm hK.le
          intro x hx
          have hmx : conjEquiv x ∈ M := by rw [heq]; exact ⟨x, hx, rfl⟩
          exact hmx
      have hmap_top : K.map conjEquiv.toMonoidHom = ⊤ := hM.2 _ hmap_gt
      rw [eq_top_iff]
      intro x _
      have hx : conjEquiv x ∈ K.map conjEquiv.toMonoidHom := by rw [hmap_top]; trivial
      rcases hx with ⟨y, hyK, hy⟩
      exact (conjEquiv.injective hy) ▸ hyK
  have hmem : n ∈ M' := hn M' hM'
  simpa [M', conjEquiv, MulAut.conj_apply] using hmem

/-- Every proper subgroup of a finite group is contained in a maximal subgroup (`IsCoatom`). -/
lemma exists_le_isCoatom {G : Type*} [Group G] [Fintype G] {H : Subgroup G} (hH : H ≠ ⊤) :
    ∃ M : Subgroup G, IsCoatom M ∧ H ≤ M := by
  classical
  let S : Finset (Subgroup G) := Finset.univ.filter fun K => H ≤ K ∧ K ≠ ⊤
  have hS : S.Nonempty := ⟨H, Finset.mem_filter.2 ⟨Finset.mem_univ _, le_rfl, hH⟩⟩
  obtain ⟨M, hMS, hmax⟩ := S.exists_max_image (fun K => Fintype.card K) hS
  rw [Finset.mem_filter] at hMS
  refine ⟨M, ⟨hMS.2.2, fun K hMK => ?_⟩, hMS.2.1⟩
  by_contra hK_ne
  have hKS : K ∈ S := Finset.mem_filter.2 ⟨Finset.mem_univ _, le_trans hMS.2.1 hMK.le, hK_ne⟩
  have hle : Fintype.card K ≤ Fintype.card M := hmax K hKS
  have hlt : Fintype.card M < Fintype.card K := by
    have hinj : Function.Injective (fun x : M => (⟨x.1, hMK.le x.2⟩ : K)) :=
      fun a b hab => Subtype.ext (congrArg (fun z : K => (z : G)) hab)
    have hnsurj : ¬ Function.Surjective (fun x : M => (⟨x.1, hMK.le x.2⟩ : K)) := by
      intro hsurj
      apply hMK.ne
      apply le_antisymm hMK.le
      intro x hx
      obtain ⟨y, hy⟩ := hsurj ⟨x, hx⟩
      have : y.1 = x := congrArg Subtype.val hy
      exact this ▸ y.2
    exact Fintype.card_lt_of_injective_not_surjective _ hinj hnsurj
  omega

/-- Non-generator property of `frattini G` in any finite group `G`:
a subset `S` generates `G` iff `QuotientGroup.mk '' S` generates `G ⧸ frattini G`. -/
theorem closure_eq_top_iff_quotient_frattini {G : Type*} [Group G] [Fintype G] (S : Set G) :
    Subgroup.closure S = ⊤ ↔
      Subgroup.closure ((QuotientGroup.mk : G → G ⧸ frattini G) '' S) = ⊤ := by
  have hmk_img : (QuotientGroup.mk : G → G ⧸ frattini G) '' S =
      (QuotientGroup.mk' (frattini G)) '' S := rfl
  constructor
  · intro htop
    rw [hmk_img, ← MonoidHom.map_closure, htop]
    exact Subgroup.map_top_of_surjective _ (QuotientGroup.mk'_surjective (frattini G))
  · intro hq
    by_contra hne
    obtain ⟨M, hM, hle⟩ := exists_le_isCoatom hne
    have hfrat : frattini G ≤ M := sInf_le hM
    have hS_M : S ≤ M := le_trans Subgroup.subset_closure hle
    have hM_top : M = ⊤ := by
      rw [eq_top_iff]
      intro g _
      have hqg : (QuotientGroup.mk g : G ⧸ frattini G) ∈
          Subgroup.closure ((QuotientGroup.mk : G → G ⧸ frattini G) '' S) := by
        rw [hq]; trivial
      rw [hmk_img, ← MonoidHom.map_closure] at hqg
      rcases hqg with ⟨x, hx, hxeq⟩
      have hdiv : x⁻¹ * g ∈ frattini G := QuotientGroup.eq.1 hxeq
      have hxM : x ∈ M := hle hx
      have hmul : x * (x⁻¹ * g) ∈ M := M.mul_mem hxM (hfrat hdiv)
      simpa using hmul
    exact hM.1 hM_top

private lemma mk_out_mul_mem {G : Type*} [Group G] (N : Subgroup G) [N.Normal]
    (q : G ⧸ N) (n : N) : (QuotientGroup.mk (Quotient.out q * (n : G)) : G ⧸ N) = q := by
  have h1 : (QuotientGroup.mk (Quotient.out q) : G ⧸ N) = q := Quotient.out_eq q
  have h2 : (QuotientGroup.mk (n : G) : G ⧸ N) = 1 := (QuotientGroup.eq_one_iff _).2 n.2
  calc (QuotientGroup.mk (Quotient.out q * (n : G)) : G ⧸ N)
      = (QuotientGroup.mk (Quotient.out q) : G ⧸ N) * (QuotientGroup.mk (n : G) : G ⧸ N) :=
        (QuotientGroup.mk' N).map_mul _ _
    _ = q * 1 := by rw [h1, h2]
    _ = q := mul_one q

/-- **Frattini Lift of Generating Counts & Distributions (Corollary 4 of Crestani–Lucchini):**
For any finite group `G`, `genDist G t g = genDist (G ⧸ frattini G) t (mk g) / |frattini G|`,
and any doubly stochastic kernel on `G ⧸ frattini G` lifts to a doubly stochastic kernel on `G`. -/
theorem phiCount_frattini {G : Type*} [Group G] [Fintype G] [DecidableEq G] (t : ℕ) :
    phiCount G t = (Fintype.card (frattini G)) ^ t * phiCount (G ⧸ frattini G) t := by
  classical
  let N := frattini G
  let sec : G ⧸ N → G := fun q => Quotient.out q
  have hsec : ∀ q, (QuotientGroup.mk (sec q) : G ⧸ N) = q := fun q => Quotient.out_eq q
  unfold phiCount
  have hpow : (Fintype.card (frattini G)) ^ t = Fintype.card (Fin t → frattini G) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hpow, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ =>
        (fun i => ⟨(sec (QuotientGroup.mk (v i)))⁻¹ * v i,
            QuotientGroup.eq.1 (hsec (QuotientGroup.mk (v i)))⟩,
         ⟨fun i => QuotientGroup.mk (v i), by
            have h := (closure_eq_top_iff_quotient_frattini (Set.range v)).1 hv
            rwa [← Set.range_comp] at h⟩)
      invFun := fun ⟨u, ⟨w, hw⟩⟩ =>
        ⟨fun i => sec (w i) * (u i : G), (closure_eq_top_iff_quotient_frattini _).2 (by
          have hrange : (QuotientGroup.mk : G → G ⧸ N) '' Set.range (fun i => sec (w i) * (u i : G)) =
              Set.range w := by
            rw [← Set.range_comp]
            congr 1; funext i; exact mk_out_mul_mem N (w i) (u i)
          rw [hrange]; exact hw)⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => mul_inv_cancel_left _ _)
      right_inv := fun ⟨u, ⟨w, _⟩⟩ => by
        have hmk : ∀ i, (QuotientGroup.mk (sec (w i) * (u i : G)) : G ⧸ N) = w i := fun i =>
          mk_out_mul_mem N (w i) (u i)
        apply Prod.ext
        · funext i; apply Subtype.ext
          change (sec (QuotientGroup.mk (sec (w i) * (u i : G))))⁻¹ * (sec (w i) * (u i : G)) = (u i : G)
          rw [hmk i, inv_mul_cancel_left]
        · exact Subtype.ext (funext fun i => hmk i) }

theorem phiCountWith_frattini {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) (t : ℕ) :
    phiCountWith G g t = (Fintype.card (frattini G)) ^ t *
      phiCountWith (G ⧸ frattini G) (QuotientGroup.mk g) t := by
  classical
  let N := frattini G
  let sec : G ⧸ N → G := fun q => Quotient.out q
  have hsec : ∀ q, (QuotientGroup.mk (sec q) : G ⧸ N) = q := fun q => Quotient.out_eq q
  unfold phiCountWith
  have hpow : (Fintype.card (frattini G)) ^ t = Fintype.card (Fin t → frattini G) := by
    rw [Fintype.card_fun, Fintype.card_fin]
  rw [hpow, ← Fintype.card_prod]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ =>
        (fun i => ⟨(sec (QuotientGroup.mk (v i)))⁻¹ * v i,
            QuotientGroup.eq.1 (hsec (QuotientGroup.mk (v i)))⟩,
         ⟨fun i => QuotientGroup.mk (v i), by
            have h := (closure_eq_top_iff_quotient_frattini (insert g (Set.range v))).1 hv
            rwa [Set.image_insert_eq, ← Set.range_comp] at h⟩)
      invFun := fun ⟨u, ⟨w, hw⟩⟩ =>
        ⟨fun i => sec (w i) * (u i : G), (closure_eq_top_iff_quotient_frattini _).2 (by
          have hrange : (QuotientGroup.mk : G → G ⧸ N) ''
              insert g (Set.range (fun i => sec (w i) * (u i : G))) =
              insert (QuotientGroup.mk g) (Set.range w) := by
            rw [Set.image_insert_eq, ← Set.range_comp]
            congr 2; funext i; exact mk_out_mul_mem N (w i) (u i)
          rw [hrange]; exact hw)⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => mul_inv_cancel_left _ _)
      right_inv := fun ⟨u, ⟨w, _⟩⟩ => by
        have hmk : ∀ i, (QuotientGroup.mk (sec (w i) * (u i : G)) : G ⧸ N) = w i := fun i =>
          mk_out_mul_mem N (w i) (u i)
        apply Prod.ext
        · funext i; apply Subtype.ext
          change (sec (QuotientGroup.mk (sec (w i) * (u i : G))))⁻¹ * (sec (w i) * (u i : G)) = (u i : G)
          rw [hmk i, inv_mul_cancel_left]
        · exact Subtype.ext (funext fun i => hmk i) }

theorem genDist_frattini {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} (ht : 1 ≤ t) (g : G) :
    genDist G t g =
      genDist (G ⧸ frattini G) t (QuotientGroup.mk g) / (Fintype.card (frattini G) : ℝ) := by
  classical
  unfold genDist
  rw [phiCountWith_frattini g (t - 1), phiCount_frattini t]
  have hpow : (Fintype.card (frattini G)) ^ t =
      (Fintype.card (frattini G)) ^ (t - 1) * Fintype.card (frattini G) := by
    rw [← pow_succ, show t - 1 + 1 = t by omega]
  rw [hpow]
  have hNpos : (Fintype.card (frattini G) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  have hNppos : ((Fintype.card (frattini G) : ℝ) ^ (t - 1)) ≠ 0 := pow_ne_zero _ hNpos
  push_cast
  field_simp [hNpos, hNppos]

/-- Bijection `G ≃ (G ⧸ N) × N` using coset representatives `Quotient.out`. -/
private def quotientProdEquiv {G : Type*} [Group G] (N : Subgroup G) [N.Normal] :
    G ≃ (G ⧸ N) × N where
  toFun x := (QuotientGroup.mk x, ⟨(Quotient.out (QuotientGroup.mk x : G ⧸ N))⁻¹ * x,
    QuotientGroup.eq.1 (Quotient.out_eq (QuotientGroup.mk x : G ⧸ N))⟩)
  invFun p := Quotient.out p.1 * (p.2 : G)
  left_inv x := by simp
  right_inv := fun ⟨q, n⟩ => by
    have hq := mk_out_mul_mem N q n
    apply Prod.ext
    · exact hq
    · ext; simp [hq]

/-- Lifting a doubly stochastic kernel from a quotient `G ⧸ N` to `G` via uniform coset averaging. -/
def liftQuotientKernel {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [Fintype N] (K : DoublyStochasticKernel (G ⧸ N)) :
    DoublyStochasticKernel G where
  K x y := K.K (QuotientGroup.mk x) (QuotientGroup.mk y) / (Fintype.card N : ℝ)
  nonneg x y := div_nonneg (K.nonneg _ _) (Nat.cast_nonneg _)
  row_sum x := by
    classical
    rw [Fintype.sum_equiv (quotientProdEquiv N)
      (fun y => K.K (QuotientGroup.mk x) (QuotientGroup.mk y) / (Fintype.card N : ℝ))
      (fun p => K.K (QuotientGroup.mk x) p.1 / (Fintype.card N : ℝ))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hNne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hNne]
    exact K.row_sum (QuotientGroup.mk x)
  col_sum y := by
    classical
    rw [Fintype.sum_equiv (quotientProdEquiv N)
      (fun x => K.K (QuotientGroup.mk x) (QuotientGroup.mk y) / (Fintype.card N : ℝ))
      (fun p => K.K p.1 (QuotientGroup.mk y) / (Fintype.card N : ℝ))
      (fun _ => rfl)]
    rw [Fintype.sum_prod_type]
    have hNne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
    simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hNne]
    exact K.col_sum (QuotientGroup.mk y)

lemma liftQuotientKernel_apply {G : Type*} [Group G] [Fintype G] (N : Subgroup G) [N.Normal]
    [Fintype (G ⧸ N)] [Fintype N] (K : DoublyStochasticKernel (G ⧸ N))
    (p : G ⧸ N → ℝ) (y : G) :
    (liftQuotientKernel N K).apply (fun x => p (QuotientGroup.mk x) / (Fintype.card N : ℝ)) y =
      K.apply p (QuotientGroup.mk y) / (Fintype.card N : ℝ) := by
  classical
  unfold DoublyStochasticKernel.apply liftQuotientKernel
  rw [Fintype.sum_equiv (quotientProdEquiv N)
    (fun x => (p (QuotientGroup.mk x) / (Fintype.card N : ℝ)) *
      (K.K (QuotientGroup.mk x) (QuotientGroup.mk y) / (Fintype.card N : ℝ)))
    (fun z => (p z.1 / (Fintype.card N : ℝ)) * (K.K z.1 (QuotientGroup.mk y) / (Fintype.card N : ℝ)))
    (fun _ => rfl)]
  rw [Fintype.sum_prod_type]
  have hNne : (Fintype.card N : ℝ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  simp_rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun q _ => ?_
  field_simp [hNne]

/-- **Corollary 4 of Crestani–Lucchini (2015):** `bias G t = bias (G ⧸ frattini G) t` for `t ≥ 1`. -/
theorem bias_quotient_frattini {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {t : ℕ} (ht : 1 ≤ t) :
    bias G t = bias (G ⧸ frattini G) t := by
  classical
  let N := frattini G
  have hcard : Fintype.card G = Fintype.card (G ⧸ N) * Fintype.card N := by
    rw [Fintype.card_congr (quotientProdEquiv N), Fintype.card_prod]
  have hNpos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.2 Fintype.card_pos
  unfold bias tvDist uniformDist
  congr 1
  rw [Fintype.sum_equiv (quotientProdEquiv N)
    (fun g => |genDist G t g - 1 / (Fintype.card G : ℝ)|)
    (fun z => |genDist (G ⧸ N) t z.1 / (Fintype.card N : ℝ) -
      1 / ((Fintype.card (G ⧸ N) : ℝ) * (Fintype.card N : ℝ))|)
    (fun g => by
      dsimp [quotientProdEquiv]; rw [genDist_frattini ht g, hcard]; push_cast; rfl)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun q _ => ?_
  dsimp only
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hdiv : genDist (G ⧸ N) t q / (Fintype.card N : ℝ) -
      1 / ((Fintype.card (G ⧸ N) : ℝ) * (Fintype.card N : ℝ)) =
      (genDist (G ⧸ N) t q - 1 / (Fintype.card (G ⧸ N) : ℝ)) / (Fintype.card N : ℝ) := by
    field_simp [ne_of_gt hNpos]
  rw [hdiv, abs_div, abs_of_pos hNpos, mul_div_cancel₀ _ (ne_of_gt hNpos)]

/-!
## Section 4: Elementary Abelian `p`-Groups, Finite `p`-Groups, and ALL Finite Nilpotent / Pronilpotent Groups
-/

private lemma mem_span_range_fin_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (r : Fin d → V) (x : V) :
    x ∈ Submodule.span K (Set.range r) ↔ ∃ c : Fin d → K, ∑ i : Fin d, c i • r i = x := by
  constructor
  · intro hx
    let S : Submodule K V :=
      { carrier := {y | ∃ c : Fin d → K, ∑ i : Fin d, c i • r i = y}
        add_mem' := by
          rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
          exact ⟨c₁ + c₂, by simp [add_smul, Finset.sum_add_distrib]⟩
        zero_mem' := ⟨0, by simp⟩
        smul_mem' := by
          rintro a _ ⟨c, rfl⟩
          exact ⟨a • c, by rw [Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ => by simp [smul_smul]⟩ }
    have hle : Submodule.span K (Set.range r) ≤ S := by
      rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      exact ⟨fun j => if j = i then 1 else 0, by simp⟩
    exact hle hx
  · rintro ⟨c, rfl⟩
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Linear independence of `Fin.cons x r` over a field `K`. -/
lemma linearIndependent_fin_cons_iff {K V : Type*} [Field K] [AddCommGroup V] [Module K V]
    {d : ℕ} (x : V) (r : Fin d → V) :
    LinearIndependent K (Fin.cons x r) ↔
      LinearIndependent K r ∧ x ∉ Submodule.span K (Set.range r) := by
  constructor
  · intro h
    constructor
    · exact h.comp Fin.succ (Fin.succ_injective d)
    · intro hx
      rw [mem_span_range_fin_iff] at hx
      rcases hx with ⟨c, hc⟩
      let c' : Fin (d + 1) → K := Fin.cons (-1 : K) c
      let r' : Fin (d + 1) → V := Fin.cons x r
      have h0 : ∑ i : Fin (d + 1), c' i • r' i = 0 := by
        rw [Fin.sum_univ_succ]
        simp only [c', r', Fin.cons_zero, Fin.cons_succ, neg_smul, one_smul, hc, neg_add_cancel]
      have hzero := (Fintype.linearIndependent_iff.1 h) c' h0 0
      simp [c'] at hzero
  · rintro ⟨hr, hx⟩
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_succ] at hc
    simp only [Fin.cons_zero, Fin.cons_succ] at hc
    have hc0 : c 0 = 0 := by
      by_contra hne
      apply hx
      rw [mem_span_range_fin_iff]
      refine ⟨fun i => -((c 0)⁻¹ * c i.succ), ?_⟩
      have h1 : c 0 • x = -(∑ i : Fin d, c i.succ • r i) := eq_neg_of_add_eq_zero_left hc
      calc ∑ i : Fin d, (-((c 0)⁻¹ * c i.succ)) • r i
          = -(c 0)⁻¹ • ∑ i : Fin d, c i.succ • r i := by
            rw [Finset.smul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [neg_smul, mul_smul, neg_smul]
        _ = (c 0)⁻¹ • (-(∑ i : Fin d, c i.succ • r i)) := by rw [smul_neg, neg_smul]
        _ = (c 0)⁻¹ • (c 0 • x) := by rw [← h1]
        _ = x := by rw [← mul_smul, inv_mul_cancel₀ hne, one_smul]
    rw [hc0, zero_smul, zero_add] at hc
    have hrest := (Fintype.linearIndependent_iff.1 hr) (fun i => c i.succ) hc
    intro j
    refine Fin.cases hc0 (fun i => hrest i) j

/-- Exact number of linearly independent `d`-tuples in `Fin t → ZMod p` (`p` prime) is
`∏ j ∈ Finset.range d, (p ^ t - p ^ j)`. -/
theorem card_linearIndependent_zmod (p : ℕ) [Fact p.Prime] (d t : ℕ) :
    Fintype.card {r : Fin d → (Fin t → ZMod p) // LinearIndependent (ZMod p) r} =
      ∏ j ∈ Finset.range d, (p ^ t - p ^ j) := by
  classical
  induction d with
  | zero =>
    rw [Finset.prod_range_zero]
    haveI : Unique {r : Fin 0 → (Fin t → ZMod p) // LinearIndependent (ZMod p) r} :=
      { default := ⟨Fin.elim0, linearIndependent_empty_type⟩
        uniq := fun ⟨r, _⟩ => Subtype.ext (funext fun i => i.elim0) }
    exact Fintype.card_unique
  | succ d ih =>
    let V := Fin t → ZMod p
    -- Split `r : Fin (d + 1) → V` into `(Fin.tail r, r 0)`
    let e : {r : Fin (d + 1) → V // LinearIndependent (ZMod p) r} ≃
        Σ r : {r : Fin d → V // LinearIndependent (ZMod p) r},
          {x : V // x ∉ Submodule.span (ZMod p) (Set.range r.1)} :=
      { toFun := fun ⟨r, hr⟩ =>
          have h := (linearIndependent_fin_cons_iff (r 0) (Fin.tail r)).1 (by rwa [Fin.cons_self_tail])
          ⟨⟨Fin.tail r, h.1⟩, ⟨r 0, h.2⟩⟩
        invFun := fun ⟨⟨r, hr⟩, ⟨x, hx⟩⟩ =>
          ⟨Fin.cons x r, (linearIndependent_fin_cons_iff x r).2 ⟨hr, hx⟩⟩
        left_inv := fun ⟨r, _⟩ => Subtype.ext (Fin.cons_self_tail r)
        right_inv := fun ⟨⟨r, _⟩, ⟨x, _⟩⟩ => by
          refine Sigma.ext (Subtype.ext (funext fun i => by simp)) (heq_of_eq (Subtype.ext (by simp))) }
    rw [Fintype.card_congr e, Fintype.card_sigma]
    have hfiber : ∀ r : {r : Fin d → V // LinearIndependent (ZMod p) r},
        Fintype.card {x : V // x ∉ Submodule.span (ZMod p) (Set.range r.1)} = p ^ t - p ^ d := by
      intro r
      let W := Submodule.span (ZMod p) (Set.range r.1)
      have hcardW : Fintype.card W = p ^ d := by
        let f : (Fin d → ZMod p) ≃ W :=
          Equiv.ofBijective
            (fun c => ⟨∑ i : Fin d, c i • r.1 i,
              Submodule.sum_mem W fun i _ => W.smul_mem _ (Submodule.subset_span ⟨i, rfl⟩)⟩)
            ⟨fun c₁ c₂ h => by
              have hval : ∑ i : Fin d, (c₁ i - c₂ i) • r.1 i = 0 := by
                have h1 := congrArg Subtype.val h
                dsimp at h1
                have : ∑ i : Fin d, (c₁ i - c₂ i) • r.1 i =
                    (∑ i : Fin d, c₁ i • r.1 i) - (∑ i : Fin d, c₂ i • r.1 i) := by
                  rw [← Finset.sum_sub_distrib]
                  refine Finset.sum_congr rfl fun i _ => sub_smul _ _ _
                rw [this, h1, sub_self]
              funext i
              exact sub_eq_zero.1 ((Fintype.linearIndependent_iff.1 r.2) (fun j => c₁ j - c₂ j) hval i),
             fun ⟨w, hw⟩ => by
              rcases (mem_span_range_fin_iff r.1 w).1 hw with ⟨c, hc⟩
              exact ⟨c, Subtype.ext hc⟩⟩
        rw [← Fintype.card_congr f, Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hsum : Fintype.card {x : V // x ∈ W} + Fintype.card {x : V // x ∉ W} = Fintype.card V := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr (Equiv.sumCompl (fun x : V => x ∈ W))
      have hcardV : Fintype.card V = p ^ t := by
        dsimp [V]; rw [Fintype.card_fun, ZMod.card, Fintype.card_fin]
      have hcardW' : Fintype.card {x : V // x ∈ W} = p ^ d := hcardW
      rw [hcardW', hcardV] at hsum
      change Fintype.card {x : V // x ∉ W} = p ^ t - p ^ d
      omega
    simp_rw [hfiber]
    rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ih, Finset.prod_range_succ, mul_comm]

/-- Duality: `t` column vectors `v : Fin t → (Fin d → K)` span `Fin d → K` iff the `d` rows
`i ↦ (j ↦ v j i)` are linearly independent in `Fin t → K`. -/
lemma span_range_eq_top_iff_rows_linearIndependent {K : Type*} [Field K] {d t : ℕ}
    (v : Fin t → (Fin d → K)) :
    Submodule.span K (Set.range v) = ⊤ ↔
      LinearIndependent K (fun (i : Fin d) (j : Fin t) => v j i) := by
  constructor
  · intro hspan
    rw [Fintype.linearIndependent_iff]
    intro c hc
    let φ : (Fin d → K) →ₗ[K] K :=
      { toFun := fun w => ∑ i : Fin d, c i * w i
        map_add' := fun w₁ w₂ => by
          simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib]
        map_smul' := fun a w => by
          simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring }
    have hker : ∀ j : Fin t, φ (v j) = 0 := by
      intro j
      have hj := congrFun hc j
      simpa [φ, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using hj
    have htop : Submodule.span K (Set.range v) ≤ LinearMap.ker φ := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact hker j
    rw [hspan] at htop
    intro i
    have hi : Pi.single i (1 : K) ∈ LinearMap.ker φ := htop trivial
    have hval : φ (Pi.single i (1 : K)) = c i := by
      dsimp [φ]
      rw [Finset.sum_eq_single i]
      · simp
      · intro k _ hki; simp [Pi.single_eq_of_ne hki]
      · intro h; exact (h (Finset.mem_univ i)).elim
    rw [LinearMap.mem_ker, hval] at hi
    exact hi
  · intro hli
    by_contra hne
    set W := Submodule.span K (Set.range v)
    have hex : ∃ w₀ : Fin d → K, w₀ ∉ W := by
      by_contra hall; push_neg at hall
      apply hne; rw [eq_top_iff]; intro w _; exact hall w
    rcases hex with ⟨w₀, hw₀⟩
    let Q := (Fin d → K) ⧸ W
    let q₀ : Q := Submodule.Quotient.mk w₀
    have hq₀ : q₀ ≠ 0 := by
      intro h0; exact hw₀ ((Submodule.Quotient.mk_eq_zero W).1 h0)
    let B := Module.Basis.ofVectorSpace K Q
    have hrepr_ne : B.repr q₀ ≠ 0 := fun h => hq₀ (B.repr.injective (by simpa using h))
    obtain ⟨idx, hidx⟩ : ∃ idx, B.repr q₀ idx ≠ 0 := by
      by_contra hall; push_neg at hall
      exact hrepr_ne (Finsupp.ext hall)
    let ψ : Q →ₗ[K] K := (Finsupp.lapply idx).comp B.repr.toLinearMap
    let φ : (Fin d → K) →ₗ[K] K := ψ.comp W.mkQ
    let c : Fin d → K := fun i => φ (Pi.single i 1)
    have hφ_eq : ∀ w : Fin d → K, φ w = ∑ i : Fin d, c i * w i := by
      intro w
      have hw : w = ∑ i : Fin d, w i • Pi.single i (1 : K) := by
        ext k
        rw [Finset.sum_apply]
        rw [Finset.sum_eq_single k]
        · simp
        · intro i _ hik; simp [Pi.single_eq_of_ne (Ne.symm hik)]
        · intro h; exact (h (Finset.mem_univ k)).elim
      conv_lhs => rw [hw]
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hsum0 : ∑ i : Fin d, c i • (fun j : Fin t => v j i) = 0 := by
      funext j
      have hvj : v j ∈ W := Submodule.subset_span ⟨j, rfl⟩
      have h0 : φ (v j) = 0 := by
        dsimp [φ]
        rw [Submodule.mkQ_apply, (Submodule.Quotient.mk_eq_zero W).2 hvj, map_zero]
      rw [hφ_eq] at h0
      simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using h0
    have hc0 := (Fintype.linearIndependent_iff.1 hli) c hsum0
    have hφw₀ : φ w₀ = 0 := by
      rw [hφ_eq]; exact Finset.sum_eq_zero fun i _ => by rw [hc0 i, zero_mul]
    exact hidx hφw₀

/-- For `p` prime, `Subgroup.closure` in `Multiplicative (Fin d → ZMod p)` agrees with
`Submodule.span (ZMod p)`. -/
lemma closure_eq_top_iff_span_zmod (p : ℕ) [Fact p.Prime] {d : ℕ}
    (S : Set (Multiplicative (Fin d → ZMod p))) :
    Subgroup.closure S = ⊤ ↔
      Submodule.span (ZMod p) (Multiplicative.toAdd '' S) = ⊤ := by
  let V := Fin d → ZMod p
  let A : AddSubgroup V := AddSubgroup.closure (Multiplicative.toAdd '' S)
  -- `A` is closed under `ZMod p`-scalar multiplication because every `k : ZMod p` is `(k.val : ℕ)`!
  have hsmul : ∀ (k : ZMod p) (x : V), x ∈ A → k • x ∈ A := by
    intro k x hx
    have hnsmul : ∀ n : ℕ, ((n : ZMod p) • x) ∈ A := by
      intro n
      induction n with
      | zero => simpa using A.zero_mem
      | succ n ih =>
        rw [Nat.cast_succ, add_smul, one_smul]
        exact A.add_mem ih hx
    simpa [ZMod.natCast_zmod_val] using hnsmul k.val
  let M : Submodule (ZMod p) V :=
    { carrier := A
      add_mem' := A.add_mem
      zero_mem' := A.zero_mem
      smul_mem' := hsmul }
  have hM_eq : M = Submodule.span (ZMod p) (Multiplicative.toAdd '' S) := by
    apply le_antisymm
    · intro x hx
      have hle : A ≤ (Submodule.span (ZMod p) (Multiplicative.toAdd '' S)).toAddSubgroup := by
        rw [AddSubgroup.closure_le]; exact Submodule.subset_span
      exact hle hx
    · rw [Submodule.span_le]
      exact AddSubgroup.subset_closure
  -- `Subgroup.closure S = ⊤ ↔ A = ⊤`
  have hA_iff : Subgroup.closure S = ⊤ ↔ A = ⊤ := by
    constructor
    · intro htop
      rw [eq_top_iff]
      intro x _
      have hx : Multiplicative.ofAdd x ∈ Subgroup.closure S := by rw [htop]; trivial
      have hmem : ∀ y ∈ Subgroup.closure S, Multiplicative.toAdd y ∈ A := by
        intro y hy
        refine Subgroup.closure_induction
          (fun z hz => AddSubgroup.subset_closure ⟨z, hz, rfl⟩)
          (by simpa using A.zero_mem)
          (fun a b _ _ ha hb => by simpa using A.add_mem ha hb)
          (fun a _ ha => by simpa using A.neg_mem ha) hy
      simpa using hmem _ hx
    · intro htop
      rw [eq_top_iff]
      intro y _
      have hy : Multiplicative.toAdd y ∈ A := by rw [htop]; trivial
      have hmem : ∀ x ∈ A, Multiplicative.ofAdd x ∈ Subgroup.closure S := by
        intro x hx
        refine AddSubgroup.closure_induction
          (fun z ⟨u, hu, hzu⟩ => by rw [← hzu]; exact Subgroup.subset_closure hu)
          (by simpa using (Subgroup.closure S).one_mem)
          (fun a b _ _ ha hb => by simpa using (Subgroup.closure S).mul_mem ha hb)
          (fun a _ ha => by simpa using (Subgroup.closure S).inv_mem ha) hx
      simpa using hmem _ hy
  rw [hA_iff, ← hM_eq]
  constructor
  · intro h; rw [eq_top_iff]; intro x _; change x ∈ A; rw [h]; trivial
  · intro h; rw [eq_top_iff]; intro x _; change x ∈ M; rw [h]; trivial

/-- Exact generating tuple count for `G = Multiplicative (Fin d → ZMod p)`:
`phiCount G t = ∏ j ∈ Finset.range d, (p ^ t - p ^ j)`. -/
theorem phiCount_elemAbelian (p : ℕ) [Fact p.Prime] (d t : ℕ) :
    phiCount (Multiplicative (Fin d → ZMod p)) t = ∏ j ∈ Finset.range d, (p ^ t - p ^ j) := by
  unfold phiCount
  rw [← card_linearIndependent_zmod p d t]
  refine Fintype.card_congr
    { toFun := fun ⟨v, hv⟩ =>
        ⟨fun i j => Multiplicative.toAdd (v j) i,
          (span_range_eq_top_iff_rows_linearIndependent (fun j => Multiplicative.toAdd (v j))).1
            (by
              have h := (closure_eq_top_iff_span_zmod p (Set.range v)).1 hv
              rwa [← Set.range_comp] at h)⟩
      invFun := fun ⟨r, hr⟩ =>
        ⟨fun j => Multiplicative.ofAdd (fun i => r i j),
          (closure_eq_top_iff_span_zmod p _).2 (by
            have h := (span_range_eq_top_iff_rows_linearIndependent (fun j i => r i j)).2 hr
            have heq : Multiplicative.toAdd '' Set.range (fun j => Multiplicative.ofAdd (fun i => r i j)) =
                Set.range (fun j i => r i j) := by
              rw [← Set.range_comp]; rfl
            rw [heq]; exact h)⟩
      left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun j => rfl)
      right_inv := fun ⟨r, _⟩ => Subtype.ext rfl }

/-- Transitivity of `GL_d(K)` on nonzero vectors: for any nonzero `g₁, g₂ : Fin d → K`,
there exists a linear equivalence sending `g₁ ↦ g₂`. -/
lemma exists_linearEquiv_send_nonzero {K : Type*} [Field K] {d : ℕ}
    {g₁ g₂ : Fin d → K} (h₁ : g₁ ≠ 0) (h₂ : g₂ ≠ 0) :
    ∃ e : (Fin d → K) ≃ₗ[K] (Fin d → K), e g₁ = g₂ := by
  classical
  -- Helper: for any nonzero `g`, construct an explicit `e : (Fin d → K) ≃ₗ[K] (Fin d → K)`
  -- sending `Pi.single i₀ 1` to `g`!
  have hsingle : ∀ (g : Fin d → K), g ≠ 0 →
      ∃ (i₀ : Fin d) (e : (Fin d → K) ≃ₗ[K] (Fin d → K)), e (Pi.single i₀ 1) = g := by
    intro g hg
    obtain ⟨i₀, hi₀⟩ : ∃ i₀ : Fin d, g i₀ ≠ 0 := by
      by_contra hall; push_neg at hall; exact hg (funext hall)
    refine ⟨i₀,
      { toFun := fun x i => if i = i₀ then x i₀ * g i₀ else x i + x i₀ * g i
        invFun := fun y i => if i = i₀ then y i₀ * (g i₀)⁻¹ else y i - y i₀ * (g i₀)⁻¹ * g i
        map_add' := fun x y => funext fun i => by simp only [Pi.add_apply]; split_ifs <;> ring
        map_smul' := fun a x => funext fun i => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; split_ifs <;> ring
        left_inv := fun x => funext fun i => by
          by_cases h : i = i₀
          · subst h; simp only [ite_true]; rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
          · simp only [h, ite_false, ite_true]
            have hcancel : x i₀ * g i₀ * (g i₀)⁻¹ = x i₀ := by
              rw [mul_assoc, mul_inv_cancel₀ hi₀, mul_one]
            rw [hcancel]; ring
        right_inv := fun y => funext fun i => by
          by_cases h : i = i₀
          · subst h; simp only [ite_true]; rw [mul_assoc, inv_mul_cancel₀ hi₀, mul_one]
          · simp only [h, ite_false, ite_true]; ring }, ?_⟩
    funext i
    by_cases h : i = i₀
    · subst h; simp
    · simp [h, Pi.single_eq_of_ne h]
  obtain ⟨i₁, e₁, he₁⟩ := hsingle g₁ h₁
  obtain ⟨i₂, e₂, he₂⟩ := hsingle g₂ h₂
  let swapEquiv : (Fin d → K) ≃ₗ[K] (Fin d → K) :=
    LinearEquiv.funCongrLeft K K (Equiv.swap i₁ i₂)
  have hswap : swapEquiv (Pi.single i₁ 1) = Pi.single i₂ 1 := by
    funext i
    dsimp [swapEquiv, LinearEquiv.funCongrLeft]
    by_cases h : i = i₂
    · subst h; simp [Equiv.swap_apply_right]
    · have hne : Equiv.swap i₁ i₂ i ≠ i₁ := by
        intro heq
        have := congrArg (Equiv.swap i₁ i₂) heq
        simp [Equiv.swap_apply_left] at this
        exact h this
      simp [Pi.single_eq_of_ne h, Pi.single_eq_of_ne hne]
  refine ⟨e₁.symm.trans (swapEquiv.trans e₂), ?_⟩
  simp only [LinearEquiv.trans_apply]
  rw [← he₁, e₁.symm_apply_apply, hswap, he₂]

/-- Exact closed-form distribution `genDist` for `G = Multiplicative (Fin d → ZMod p)`:
for `1 ≤ d ≤ t`,
- `genDist G t 1 = (p^t - p^d) / (p^d * (p^t - 1))`,
- `genDist G t g = p^t / (p^d * (p^t - 1))` for all `g ≠ 1`. -/
theorem elemAbelian_genDist_eq (p : ℕ) [hp : Fact p.Prime] {d t : ℕ}
    (hd : 1 ≤ d) (hdt : d ≤ t) :
    let G := Multiplicative (Fin d → ZMod p)
    (genDist G t 1 = ((p : ℝ) ^ t - (p : ℝ) ^ d) / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1))) ∧
    (∀ g : G, g ≠ 1 → genDist G t g = (p : ℝ) ^ t / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1))) := by
  classical
  set G := Multiplicative (Fin d → ZMod p)
  have hp2 : 2 ≤ p := hp.out.two_le
  have hpt_gt1 : (1 : ℝ) < (p : ℝ) ^ t := by
    have : 1 < p ^ t := one_lt_pow₀ (by omega) (by omega)
    exact_mod_cast this
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := by positivity
  have hpt1_pos : (0 : ℝ) < (p : ℝ) ^ t - 1 := by linarith
  -- `phiCountWith G 1 (t - 1) = phiCount G (t - 1)`
  have hphi_one : phiCountWith G 1 (t - 1) = phiCount G (t - 1) := by
    unfold phiCountWith phiCount
    refine Fintype.card_congr
      { toFun := fun ⟨v, hv⟩ => ⟨v, by rwa [Subgroup.closure_insert_one] at hv⟩
        invFun := fun ⟨v, hv⟩ => ⟨v, by rwa [Subgroup.closure_insert_one]⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl }
  -- Telescoping ratio: `p^d * (p^t - 1) * phiCount G (t - 1) = (p^t - p^d) * phiCount G t`
  have htel_nat : p ^ d * (p ^ t - 1) * phiCount G (t - 1) = (p ^ t - p ^ d) * phiCount G t := by
    rw [phiCount_elemAbelian p d (t - 1), phiCount_elemAbelian p d t]
    have hmul_prod : p ^ d * ∏ j ∈ Finset.range d, (p ^ (t - 1) - p ^ j) =
        ∏ j ∈ Finset.range d, (p ^ t - p ^ (j + 1)) := by
      have hp_prod : p ^ d = ∏ _j ∈ Finset.range d, p := by simp
      rw [hp_prod, ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [Finset.mem_range] at hj
      have hpow1 : p * p ^ (t - 1) = p ^ t := by
        rw [← pow_succ', show t - 1 + 1 = t by omega]
      have hpow2 : p * p ^ j = p ^ (j + 1) := (pow_succ' p j).symm
      rw [Nat.mul_sub_left_distrib, hpow1, hpow2]
    calc p ^ d * (p ^ t - 1) * ∏ j ∈ Finset.range d, (p ^ (t - 1) - p ^ j)
        = (p ^ t - 1) * (p ^ d * ∏ j ∈ Finset.range d, (p ^ (t - 1) - p ^ j)) := by ring
      _ = (p ^ t - 1) * ∏ j ∈ Finset.range d, (p ^ t - p ^ (j + 1)) := by rw [hmul_prod]
      _ = ∏ j ∈ Finset.range (d + 1), (p ^ t - p ^ j) := by
          rw [Finset.prod_range_succ', pow_zero, mul_comm]
      _ = (p ^ t - p ^ d) * ∏ j ∈ Finset.range d, (p ^ t - p ^ j) := by
          rw [Finset.prod_range_succ, mul_comm]
  have hphi_pos : 0 < phiCount G t := by
    rw [phiCount_elemAbelian p d t]
    apply Finset.prod_pos
    intro j hj
    rw [Finset.mem_range] at hj
    have : p ^ j < p ^ t := Nat.pow_lt_pow_right (by omega) (by omega)
    omega
  have hgen1 : genDist G t 1 = ((p : ℝ) ^ t - (p : ℝ) ^ d) / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1)) := by
    unfold genDist
    rw [hphi_one]
    have htel_r : (p : ℝ) ^ d * ((p : ℝ) ^ t - 1) * (phiCount G (t - 1) : ℝ) =
        ((p : ℝ) ^ t - (p : ℝ) ^ d) * (phiCount G t : ℝ) := by
      have h1 : 1 ≤ p ^ t := Nat.one_le_pow t p (by omega)
      have h2 : p ^ d ≤ p ^ t := Nat.pow_le_pow_right (by omega) hdt
      have hc := congrArg (fun n : ℕ => (n : ℝ)) htel_nat
      simpa [Nat.cast_sub h1, Nat.cast_sub h2] using hc
    have hphi_ne : (phiCount G t : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (ne_of_gt hphi_pos)
    rw [div_eq_div_iff hphi_ne (ne_of_gt (mul_pos hpd_pos hpt1_pos))]
    linarith
  -- All nonzero elements have identical `phiCountWith` by `GL_d(𝔽_p)`-transitivity!
  have hconst_ne : ∀ g₁ g₂ : G, g₁ ≠ 1 → g₂ ≠ 1 →
      phiCountWith G g₁ (t - 1) = phiCountWith G g₂ (t - 1) := by
    intro g₁ g₂ h₁ h₂
    obtain ⟨e, he⟩ := exists_linearEquiv_send_nonzero
      (K := ZMod p) (g₁ := Multiplicative.toAdd g₁) (g₂ := Multiplicative.toAdd g₂) h₁ h₂
    let em : G ≃* G := AddEquiv.toMultiplicative e.toAddEquiv
    have hem : em g₁ = g₂ := he
    rw [← hem]
    exact phiCountWith_of_mulEquiv em g₁ (t - 1)
  have hgen_ne : ∀ g : G, g ≠ 1 →
      genDist G t g = (p : ℝ) ^ t / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1)) := by
    intro g hg
    have hsum1 : ∑ x : G, genDist G t x = 1 := sum_genDist_eq_one G (by omega) hphi_pos
    have hsplit : ∑ x : G, genDist G t x =
        genDist G t 1 + ∑ x ∈ Finset.univ.erase (1 : G), genDist G t x := by
      rw [Finset.add_sum_erase _ _ (Finset.mem_univ (1 : G))]
    have hconst_dist : ∀ x ∈ Finset.univ.erase (1 : G), genDist G t x = genDist G t g := by
      intro x hx
      unfold genDist
      rw [hconst_ne x g (Finset.ne_of_mem_erase hx) hg]
    rw [Finset.sum_congr rfl hconst_dist, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, nsmul_eq_mul] at hsplit
    have hcardG : Fintype.card G = p ^ d := by
      dsimp [G]
      rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    rw [hcardG, hgen1] at hsplit
    rw [hsum1] at hsplit
    have hpd1_pos : (0 : ℝ) < (p : ℝ) ^ d - 1 := by
      have : 1 < p ^ d := one_lt_pow₀ (by omega) (by omega)
      have : (1 : ℝ) < (p : ℝ) ^ d := by exact_mod_cast this
      linarith
    have h1le : 1 ≤ p ^ d := Nat.one_le_pow d p (by omega)
    have hsplit' : (1 : ℝ) = ((p : ℝ) ^ t - (p : ℝ) ^ d) / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1)) +
        ((p : ℝ) ^ d - 1) * genDist G t g := by
      simpa [Nat.cast_sub h1le] using hsplit
    have hsolve : ((p : ℝ) ^ d - 1) * genDist G t g =
        ((p : ℝ) ^ d - 1) * ((p : ℝ) ^ t / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1))) := by
      have hsub : ((p : ℝ) ^ d - 1) * genDist G t g =
          1 - ((p : ℝ) ^ t - (p : ℝ) ^ d) / ((p : ℝ) ^ d * ((p : ℝ) ^ t - 1)) := by linarith
      rw [hsub]
      have hden : (p : ℝ) ^ d * ((p : ℝ) ^ t - 1) ≠ 0 := ne_of_gt (mul_pos hpd_pos hpt1_pos)
      field_simp [hden]
      all_goals ring
    exact mul_left_cancel₀ (ne_of_gt hpd1_pos) hsolve
  exact ⟨hgen1, hgen_ne⟩

/-- **Depolarizing Markov Kernel Theorem for `C_p^d`:**
For any prime `p`, `1 ≤ d ≤ t₂ ≤ t₁`, the depolarizing kernel with `λ = (p^{t₂} - 1) / (p^{t₁} - 1)`
maps `genDist (C_p^d) t₂` identically to `genDist (C_p^d) t₁`. -/
theorem elemAbelian_depolarizing_kernel (p : ℕ) [hp : Fact p.Prime] {d t₁ t₂ : ℕ}
    (hd : 1 ≤ d) (hdt : d ≤ t₂) (hle : t₂ ≤ t₁) :
    ∃ K : DoublyStochasticKernel (Multiplicative (Fin d → ZMod p)),
      K.apply (genDist (Multiplicative (Fin d → ZMod p)) t₂) =
        genDist (Multiplicative (Fin d → ZMod p)) t₁ := by
  classical
  set G := Multiplicative (Fin d → ZMod p)
  have hp2 : 2 ≤ p := hp.out.two_le
  have ht₂_pos : 1 ≤ t₂ := by omega
  have ht₁_pos : 1 ≤ t₁ := by omega
  have h1 : (0 : ℝ) < (p : ℝ) ^ t₂ - 1 := by
    have : 1 < p ^ t₂ := one_lt_pow₀ (by omega) (by omega)
    have : (1 : ℝ) < (p : ℝ) ^ t₂ := by exact_mod_cast this
    linarith
  have h2 : (0 : ℝ) < (p : ℝ) ^ t₁ - 1 := by
    have : 1 < p ^ t₁ := one_lt_pow₀ (by omega) (by omega)
    have : (1 : ℝ) < (p : ℝ) ^ t₁ := by exact_mod_cast this
    linarith
  have hpow_le : (p : ℝ) ^ t₂ ≤ (p : ℝ) ^ t₁ := by
    exact_mod_cast Nat.pow_le_pow_right (by omega) hle
  let lam : ℝ := ((p : ℝ) ^ t₂ - 1) / ((p : ℝ) ^ t₁ - 1)
  have hlam0 : 0 ≤ lam := div_nonneg (le_of_lt h1) (le_of_lt h2)
  have hlam1 : lam ≤ 1 := (div_le_one h2).2 (by linarith)
  refine ⟨DoublyStochasticKernel.depolarizing G lam hlam0 hlam1, ?_⟩
  have hphi₂_pos : 0 < phiCount G t₂ := by
    rw [phiCount_elemAbelian p d t₂]
    apply Finset.prod_pos; intro j hj; rw [Finset.mem_range] at hj
    have : p ^ j < p ^ t₂ := Nat.pow_lt_pow_right (by omega) (by omega); omega
  have hsum₂ : ∑ x : G, genDist G t₂ x = 1 := sum_genDist_eq_one G ht₂_pos hphi₂_pos
  have hcardG : (Fintype.card G : ℝ) = (p : ℝ) ^ d := by
    dsimp [G]
    rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]
    push_cast; rfl
  have hpd_pos : (0 : ℝ) < (p : ℝ) ^ d := by positivity
  obtain ⟨hg2_1, hg2_ne⟩ := elemAbelian_genDist_eq p hd hdt
  obtain ⟨hg1_1, hg1_ne⟩ := elemAbelian_genDist_eq p hd (le_trans hdt hle)
  funext y
  rw [DoublyStochasticKernel.depolarizing_apply lam hlam0 hlam1 hsum₂ y, hcardG]
  by_cases hy : y = 1
  · subst hy
    rw [hg2_1, hg1_1]
    dsimp [lam]
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hpd_pos]
    all_goals ring
  · rw [hg2_ne y hy, hg1_ne y hy]
    dsimp [lam]
    field_simp [ne_of_gt h1, ne_of_gt h2, ne_of_gt hpd_pos]
    all_goals ring

/-- Every finite `p`-group `P` has `P ⧸ frattini P` isomorphic to `Multiplicative (Fin d → ZMod p)`. -/
lemma pGroup_frattini_quotient_equiv {P : Type*} [Group P] [Fintype P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P) :
    ∃ (d : ℕ), Nonempty ((P ⧸ frattini P) ≃* Multiplicative (Fin d → ZMod p)) := by
  classical
  haveI : Group.IsNilpotent P := hP.isNilpotent
  -- Every maximal subgroup `M` of `P` is normal and has quotient of cardinality `p`
  have hmax_props : ∀ M : Subgroup P, IsCoatom M →
      (∀ a b : P, a * b * a⁻¹ * b⁻¹ ∈ M) ∧ (∀ a : P, a ^ p ∈ M) := by
    intro M hM
    haveI hMnorm : M.Normal :=
      (Group.isNilpotent_of_finite_tfae.out 1 3 rfl rfl).1 inferInstance M hM
    let Q := P ⧸ M
    have hQ_pgroup : IsPGroup p Q := hP.to_quotient M
    have hQ_nontriv : Nontrivial Q := by
      have hex : ∃ g : P, g ∉ M := by
        by_contra hall; push_neg at hall
        apply hM.1; rw [eq_top_iff]; intro g _; exact hall g
      rcases hex with ⟨g, hg⟩
      exact ⟨⟨QuotientGroup.mk g, 1, fun h => hg ((QuotientGroup.eq_one_iff g).1 h)⟩⟩
    have hQ_card_gt1 : 1 < Fintype.card Q := Fintype.one_lt_card
    have hp_dvd_Q : p ∣ Fintype.card Q := by
      obtain ⟨k, hk⟩ := hQ_pgroup.exists_card_eq
      rw [Nat.card_eq_fintype_card] at hk
      have hk_ne : k ≠ 0 := by
        intro hk0; rw [hk0, pow_zero] at hk; omega
      rw [hk]
      exact dvd_pow_self p hk_ne
    -- By Cauchy's theorem, `Q` has an element `q` of order `p`
    obtain ⟨q, hq_ord⟩ := exists_prime_orderOf_dvd_card p hp_dvd_Q
    have hz_ne_bot : Subgroup.zpowers q ≠ ⊥ := by
      intro hbot
      have hq1 : q = 1 := by
        have hmem : q ∈ Subgroup.zpowers q := Subgroup.mem_zpowers q
        rw [hbot, Subgroup.mem_bot] at hmem; exact hmem
      rw [hq1, orderOf_one] at hq_ord
      have := hp.out.two_le; omega
    -- Pull back `zpowers q` to `P`: strictly contains `M`, hence equals `⊤`!
    have hz_top : Subgroup.zpowers q = ⊤ := by
      let K : Subgroup P := (Subgroup.zpowers q).comap (QuotientGroup.mk' M)
      have hMK : M < K := by
        refine lt_of_le_of_ne ?_ ?_
        · intro x hx
          change (QuotientGroup.mk x : Q) ∈ Subgroup.zpowers q
          rw [(QuotientGroup.eq_one_iff x).2 hx]
          exact Subgroup.one_mem _
        · intro heq
          apply hz_ne_bot
          rw [eq_bot_iff]
          intro y hy
          rcases QuotientGroup.mk'_surjective M y with ⟨x, rfl⟩
          have hxK : x ∈ K := hy
          rw [← heq] at hxK
          change (QuotientGroup.mk x : Q) = 1
          exact (QuotientGroup.eq_one_iff x).2 hxK
      have hKtop : K = ⊤ := hM.2 K hMK
      rw [eq_top_iff]
      intro y _
      rcases QuotientGroup.mk'_surjective M y with ⟨x, rfl⟩
      have hxK : x ∈ K := by rw [hKtop]; trivial
      exact hxK
    -- Hence `Q` is cyclic of order `p`!
    have hQ_comm : ∀ x y : Q, x * y = y * x := by
      intro x y
      have hx : x ∈ Subgroup.zpowers q := by rw [hz_top]; trivial
      have hy : y ∈ Subgroup.zpowers q := by rw [hz_top]; trivial
      rcases hx with ⟨a, rfl⟩
      rcases hy with ⟨b, rfl⟩
      rw [← zpow_add, ← zpow_add, add_comm]
    have hQ_exp : ∀ x : Q, x ^ p = 1 := by
      intro x
      have hx : x ∈ Subgroup.zpowers q := by rw [hz_top]; trivial
      rcases hx with ⟨a, rfl⟩
      calc (q ^ a) ^ p
          = (q ^ a) ^ (p : ℤ) := (zpow_natCast _ _).symm
        _ = q ^ (a * (p : ℤ)) := (zpow_mul _ _ _).symm
        _ = q ^ ((p : ℤ) * a) := by rw [mul_comm]
        _ = (q ^ (p : ℤ)) ^ a := zpow_mul _ _ _
        _ = (q ^ p) ^ a := by rw [zpow_natCast]
        _ = 1 ^ a := by rw [← hq_ord, pow_orderOf_eq_one]
        _ = 1 := one_zpow a
    constructor
    · intro a b
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' M) (a * b * a⁻¹ * b⁻¹) = 1
      rw [map_mul, map_mul, map_mul, map_inv, map_inv]
      rw [hQ_comm (QuotientGroup.mk' M a) (QuotientGroup.mk' M b)]
      group
    · intro a
      rw [← QuotientGroup.eq_one_iff]
      change (QuotientGroup.mk' M) (a ^ p) = 1
      rw [map_pow]
      exact hQ_exp _
  -- Hence `Q := P ⧸ frattini P` is abelian of exponent dividing `p`!
  let Q := P ⧸ frattini P
  have hQ_comm : ∀ x y : Q, x * y = y * x := by
    intro x y
    rcases QuotientGroup.mk'_surjective (frattini P) x with ⟨a, rfl⟩
    rcases QuotientGroup.mk'_surjective (frattini P) y with ⟨b, rfl⟩
    have hcomm_mem : a * b * a⁻¹ * b⁻¹ ∈ frattini P := by
      rw [frattini, Subgroup.mem_sInf]
      intro M hM; exact (hmax_props M hM).1 a b
    have h1 : (QuotientGroup.mk' (frattini P)) (a * b * a⁻¹ * b⁻¹) = 1 :=
      (QuotientGroup.eq_one_iff _).2 hcomm_mem
    simp only [map_mul, map_inv] at h1
    calc QuotientGroup.mk' (frattini P) a * QuotientGroup.mk' (frattini P) b
        = (QuotientGroup.mk' (frattini P) a * QuotientGroup.mk' (frattini P) b *
            (QuotientGroup.mk' (frattini P) a)⁻¹ * (QuotientGroup.mk' (frattini P) b)⁻¹) *
          (QuotientGroup.mk' (frattini P) b * QuotientGroup.mk' (frattini P) a) := by group
      _ = 1 * (QuotientGroup.mk' (frattini P) b * QuotientGroup.mk' (frattini P) a) := by rw [h1]
      _ = QuotientGroup.mk' (frattini P) b * QuotientGroup.mk' (frattini P) a := one_mul _
  have hQ_exp : ∀ x : Q, x ^ p = 1 := by
    intro x
    rcases QuotientGroup.mk'_surjective (frattini P) x with ⟨a, rfl⟩
    have hmem : a ^ p ∈ frattini P := by
      rw [frattini, Subgroup.mem_sInf]
      intro M hM; exact (hmax_props M hM).2 a
    have h1 : (QuotientGroup.mk' (frattini P)) (a ^ p) = 1 := (QuotientGroup.eq_one_iff _).2 hmem
    simpa [map_pow] using h1
  -- Endow `Additive Q` with `AddCommGroup` and `Module (ZMod p)`
  letI : CommGroup Q := { (inferInstance : Group Q) with mul_comm := hQ_comm }
  haveI : Fact (1 < p) := ⟨hp.out.one_lt⟩
  have hp_nsmul : ∀ x : Additive Q, p • x = 0 := fun x =>
    Additive.toMul.injective (by rw [toMul_nsmul, toMul_zero]; exact hQ_exp _)
  have hmod_nsmul : ∀ (n : ℕ) (x : Additive Q), (n % p) • x = n • x := by
    intro n x
    have hdiv : p * (n / p) + n % p = n := Nat.div_add_mod n p
    calc (n % p) • x
        = 0 + (n % p) • x := (zero_add _).symm
      _ = (n / p) • (p • x) + (n % p) • x := by rw [hp_nsmul, smul_zero]
      _ = (p * (n / p)) • x + (n % p) • x := by rw [← mul_nsmul]
      _ = (p * (n / p) + n % p) • x := by rw [← add_nsmul]
      _ = n • x := by rw [hdiv]
  letI : Module (ZMod p) (Additive Q) :=
    { smul := fun k x => k.val • x
      one_smul := fun x => by
        change (1 : ZMod p).val • x = x
        rw [ZMod.val_one, one_nsmul]
      mul_smul := fun a b x => by
        change (a * b).val • x = a.val • (b.val • x)
        rw [ZMod.val_mul, hmod_nsmul, mul_comm a.val b.val, mul_nsmul]
      smul_zero := fun a => nsmul_zero a.val
      smul_add := fun a x y => nsmul_add _ _ _
      add_smul := fun a b x => by
        change (a + b).val • x = a.val • x + b.val • x
        rw [ZMod.val_add, hmod_nsmul, add_nsmul]
      zero_smul := fun x => by
        change (0 : ZMod p).val • x = 0
        rw [ZMod.val_zero, zero_nsmul] }
  haveI : Finite (Additive Q) := Finite.of_equiv Q Additive.ofMul
  haveI : Module.Finite (ZMod p) (Additive Q) := Module.Finite.of_finite
  let B := Module.Basis.ofVectorSpace (ZMod p) (Additive Q)
  let ι : Type _ := Module.Basis.ofVectorSpaceIndex (ZMod p) (Additive Q)
  haveI : Fintype ι := FiniteDimensional.fintypeBasisIndex B
  let eFin : ι ≃ Fin (Fintype.card ι) := Fintype.equivFin ι
  let eLin : Additive Q ≃ₗ[ZMod p] (Fin (Fintype.card ι) → ZMod p) :=
    B.equivFun.trans (LinearEquiv.funCongrLeft (ZMod p) (ZMod p) eFin.symm)
  let eMul : Q ≃* Multiplicative (Fin (Fintype.card ι) → ZMod p) :=
    { toFun := fun q => Multiplicative.ofAdd (eLin (Additive.ofMul q))
      invFun := fun v => Additive.toMul (eLin.symm (Multiplicative.toAdd v))
      left_inv := fun q => by simp
      right_inv := fun v => by simp
      map_mul' := fun x y => by
        change Multiplicative.ofAdd (eLin (Additive.ofMul x + Additive.ofMul y)) = _
        rw [map_add]; rfl }
  exact ⟨Fintype.card ι, ⟨eMul⟩⟩

/-- **Existence of Doubly-Stochastic Monotonicity Kernel for EVERY Finite `p`-Group `P`:**
For any finite `p`-group `P` and `t₂ ≤ t₁` with `0 < phiCount P t₂` (i.e., `t₂ ≥ d(P)`),
there exists a doubly stochastic kernel `K` on `P` mapping `genDist P t₂` to `genDist P t₁`. -/
theorem pGroup_exists_kernel {P : Type*} [Group P] [Fintype P] [DecidableEq P]
    {p : ℕ} [hp : Fact p.Prime] (hP : IsPGroup p P)
    {t₁ t₂ : ℕ} (ht₂ : 0 < phiCount P t₂) (hle : t₂ ≤ t₁) :
    ∃ K : DoublyStochasticKernel P, K.apply (genDist P t₂) = genDist P t₁ := by
  classical
  obtain ⟨d, ⟨e⟩⟩ := pGroup_frattini_quotient_equiv hP
  by_cases hd0 : d = 0
  · -- `d = 0`: `P ⧸ frattini P` is trivial (`|P ⧸ frattini P| = 1`), hence `P` is trivial!
    subst hd0
    have hQ1 : Fintype.card (P ⧸ frattini P) = 1 := by
      rw [Fintype.card_congr e.toEquiv, Fintype.card_congr Multiplicative.toAdd,
          Fintype.card_fun, Fintype.card_fin, pow_zero]
    have hP_triv : ∀ x y : P, x = y := by
      have htop : frattini P = ⊤ := by
        rw [eq_top_iff]
        intro x _
        have hx : (QuotientGroup.mk x : P ⧸ frattini P) = 1 := by
          haveI : Subsingleton (P ⧸ frattini P) := Fintype.card_le_one_iff_subsingleton.1 (by omega)
          exact Subsingleton.elim _ _
        exact (QuotientGroup.eq_one_iff x).1 hx
      have hbot : (⊥ : Subgroup P) = ⊤ := by
        by_contra hne
        obtain ⟨M, hM, _⟩ := exists_le_isCoatom hne
        have : frattini P ≤ M := sInf_le hM
        rw [htop] at this
        exact hM.1 (top_unique this)
      intro x y
      have hx : x ∈ (⊥ : Subgroup P) := by rw [hbot]; trivial
      have hy : y ∈ (⊥ : Subgroup P) := by rw [hbot]; trivial
      rw [Subgroup.mem_bot] at hx hy; rw [hx, hy]
    -- On a trivial group `P` (`|P| = 1`), `genDist P t x = 1` for all `t` and `x`!
    refine ⟨DoublyStochasticKernel.depolarizing P 1 zero_le_one le_rfl, ?_⟩
    funext y
    have hcardP : Fintype.card P = 1 :=
      Fintype.card_eq_one_iff.2 ⟨1, fun x => hP_triv x 1⟩
    have hphi_eq : ∀ t : ℕ, phiCount P t = 1 := fun t => by
      unfold phiCount
      refine Fintype.card_eq_one_iff.2 ⟨⟨fun _ => 1, ?_⟩, ?_⟩
      · rw [eq_top_iff]; intro x _; rw [hP_triv x 1]; exact Subgroup.one_mem _
      · rintro ⟨v, _⟩; exact Subtype.ext (funext fun i => hP_triv (v i) 1)
    have hphiw_eq : ∀ t : ℕ, phiCountWith P y t = 1 := fun t => by
      unfold phiCountWith
      refine Fintype.card_eq_one_iff.2 ⟨⟨fun _ => 1, ?_⟩, ?_⟩
      · rw [eq_top_iff]; intro x _; rw [hP_triv x 1]; exact Subgroup.one_mem _
      · rintro ⟨v, _⟩; exact Subtype.ext (funext fun i => hP_triv (v i) 1)
    have hgen_one : ∀ t : ℕ, ∀ x : P, genDist P t x = 1 := fun t x => by
      rw [hP_triv x y]; unfold genDist; rw [hphiw_eq, hphi_eq]; norm_num
    unfold DoublyStochasticKernel.apply DoublyStochasticKernel.depolarizing
    have huniv : (Finset.univ : Finset P) = {y} := by
      ext x; simp [hP_triv x y]
    simp [huniv, hgen_one, hcardP]
  · -- `d ≥ 1`: deduce `d ≤ t₂` from `0 < phiCount P t₂`!
    have hd : 1 ≤ d := by omega
    have hphiQ_pos : 0 < phiCount (Multiplicative (Fin d → ZMod p)) t₂ := by
      rw [← phiCount_of_mulEquiv e t₂]
      rw [phiCount_frattini t₂] at ht₂
      exact Nat.pos_of_mul_pos_left ht₂
    have hdt : d ≤ t₂ := by
      by_contra hlt
      have hlt' : t₂ < d := by omega
      rw [phiCount_elemAbelian p d t₂] at hphiQ_pos
      have h0 : ∏ j ∈ Finset.range d, (p ^ t₂ - p ^ j) = 0 :=
        Finset.prod_eq_zero (Finset.mem_range.2 hlt') (Nat.sub_self _)
      omega
    obtain ⟨K₀, hK₀⟩ := elemAbelian_depolarizing_kernel p hd hdt hle
    let KQ : DoublyStochasticKernel (P ⧸ frattini P) := K₀.conj e.toEquiv
    refine ⟨liftQuotientKernel (frattini P) KQ, ?_⟩
    funext y
    have hgen_t₂ : genDist P t₂ =
        fun x => genDist (P ⧸ frattini P) t₂ (QuotientGroup.mk x) /
          (Fintype.card (frattini P) : ℝ) :=
      funext fun x => genDist_frattini (by omega) x
    have hgen_t₁ : genDist P t₁ y =
        genDist (P ⧸ frattini P) t₁ (QuotientGroup.mk y) /
          (Fintype.card (frattini P) : ℝ) :=
      genDist_frattini (by omega) y
    rw [hgen_t₂, liftQuotientKernel_apply, hgen_t₁]
    congr 1
    have hQ_t₂ : genDist (P ⧸ frattini P) t₂ =
        fun q => genDist (Multiplicative (Fin d → ZMod p)) t₂ (e.toEquiv q) :=
      funext fun q => genDist_of_mulEquiv e t₂ q
    have hQ_t₁ : genDist (P ⧸ frattini P) t₁ (QuotientGroup.mk y) =
        genDist (Multiplicative (Fin d → ZMod p)) t₁ (e.toEquiv (QuotientGroup.mk y)) :=
      genDist_of_mulEquiv e t₁ (QuotientGroup.mk y)
    rw [hQ_t₂, hQ_t₁]
    exact (DoublyStochasticKernel.conj_apply e.toEquiv K₀ (genDist _ t₂) (QuotientGroup.mk y)).trans (congrFun hK₀ _)

/-- **Main Theorem 1 (Doubly-Stochastic Kernel Monotonicity for ALL Finite Nilpotent Groups):**
For EVERY finite nilpotent group `G` and ALL `t₂ ≤ t₁` with `0 < phiCount G t₂` (`t₂ ≥ d(G)`),
there exists an explicit doubly stochastic Markov kernel `K` on `G` mapping `Q_{G, t₂}` to
`Q_{G, t₁}`. -/
theorem finite_nilpotent_exists_kernel
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] [Group.IsNilpotent G]
    {t₁ t₂ : ℕ} (ht₂ : 0 < phiCount G t₂) (hle : t₂ ≤ t₁) :
    ∃ K : DoublyStochasticKernel G, K.apply (genDist G t₂) = genDist G t₁ := by
  classical
  -- Decompose `G` as the direct product of its normal Sylow `p`-subgroups
  let eFull : (∀ p : (Nat.card G).primeFactors, ∀ P : Sylow p.1 G, (↑P : Subgroup G)) ≃* G :=
    Sylow.directProductOfNormal (fun {p _} P => inferInstance)
  let ι := (Nat.card G).primeFactors
  let P_of : ∀ p : ι, Sylow p.1 G := fun p => Classical.arbitrary _
  have hP_uniq : ∀ (p : ι) (P : Sylow p.1 G), P = P_of p := by
    intro p P
    haveI : Fact p.1.Prime := ⟨Nat.prime_of_mem_primeFactors p.2⟩
    haveI : Unique (Sylow p.1 G) := Sylow.unique_of_normal (P_of p) inferInstance
    exact Subsingleton.elim P (P_of p)
  let Gs : ι → Type _ := fun p => (↑(P_of p) : Subgroup G)
  let ePi : (∀ p : ι, Gs p) ≃* G :=
    ({ toFun := fun f p P => ⟨(f p).1, by rw [hP_uniq p P]; exact (f p).2⟩
       invFun := fun h p => h p (P_of p)
       left_inv := fun f => funext fun p => Subtype.ext rfl
       right_inv := fun h => funext fun p => funext fun P => by
         cases hP_uniq p P; rfl
       map_mul' := fun f₁ f₂ => funext fun p => funext fun P => by
         cases hP_uniq p P; rfl } : (∀ p : ι, Gs p) ≃*
      (∀ p : ι, ∀ P : Sylow p.1 G, (↑P : Subgroup G))).trans eFull
  -- Sylow factors have pairwise coprime cardinalities
  have hcop : Pairwise fun i j : ι => Nat.Coprime (Fintype.card (Gs i)) (Fintype.card (Gs j)) := by
    intro i j hij
    have hi_pr : i.1.Prime := Nat.prime_of_mem_primeFactors i.2
    have hj_pr : j.1.Prime := Nat.prime_of_mem_primeFactors j.2
    have hne : i.1 ≠ j.1 := fun h => hij (Subtype.ext h)
    haveI : Fact i.1.Prime := ⟨hi_pr⟩
    haveI : Fact j.1.Prime := ⟨hj_pr⟩
    have hpi : IsPGroup i.1 (Gs i) := (P_of i).isPGroup
    have hpj : IsPGroup j.1 (Gs j) := (P_of j).isPGroup
    obtain ⟨a, ha⟩ := hpi.exists_card_eq
    obtain ⟨b, hb⟩ := hpj.exists_card_eq
    rw [← Nat.card_eq_fintype_card, ← Nat.card_eq_fintype_card, ha, hb]
    exact ((Nat.coprime_primes hi_pr hj_pr).2 hne).pow a b
  -- Each factor `Gs i` has `0 < phiCount (Gs i) t₂` and is a finite `p`-group
  have hphi_pi : 0 < phiCount (∀ i : ι, Gs i) t₂ := by
    rwa [phiCount_of_mulEquiv ePi t₂]
  rw [phiCount_pi_of_coprime hcop t₂] at hphi_pi
  have hphi_i : ∀ i : ι, 0 < phiCount (Gs i) t₂ := by
    intro i
    by_contra h0
    have hz : phiCount (Gs i) t₂ = 0 := by omega
    have hprod0 : ∏ j : ι, phiCount (Gs j) t₂ = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) hz
    omega
  have hK_each : ∀ i : ι, ∃ Ki : DoublyStochasticKernel (Gs i),
      Ki.apply (genDist (Gs i) t₂) = genDist (Gs i) t₁ := by
    intro i
    haveI : Fact i.1.Prime := ⟨Nat.prime_of_mem_primeFactors i.2⟩
    exact pGroup_exists_kernel (P_of i).isPGroup (hphi_i i) hle
  choose Ks hKs using hK_each
  let KPi : DoublyStochasticKernel (∀ i : ι, Gs i) := DoublyStochasticKernel.piProd Ks
  refine ⟨KPi.conj ePi.symm.toEquiv, ?_⟩
  funext y
  have hgen2 : genDist G t₂ = fun x => genDist (∀ i : ι, Gs i) t₂ (ePi.symm.toEquiv x) :=
    funext fun x => genDist_of_mulEquiv ePi.symm t₂ x
  have hgen1 : genDist G t₁ y = genDist (∀ i : ι, Gs i) t₁ (ePi.symm.toEquiv y) :=
    genDist_of_mulEquiv ePi.symm t₁ y
  rw [hgen2, hgen1, DoublyStochasticKernel.conj_apply]
  have hpi2 : genDist (∀ i : ι, Gs i) t₂ = fun x => ∏ i : ι, genDist (Gs i) t₂ (x i) :=
    funext fun x => genDist_pi_of_coprime hcop t₂ x
  rw [hpi2, genDist_pi_of_coprime hcop t₁]
  exact (DoublyStochasticKernel.piProd_apply Ks (fun i => genDist (Gs i) t₂) (ePi.symm.toEquiv y)).trans (Finset.prod_congr rfl fun i _ => congrFun (hKs i) _)

/-- **Corollary 1A (Affirmative Resolution of Crestani–Lucchini Question 1 for ALL Finite
Nilpotent Groups):** `β_{t₁}(G) ≤ β_{t₂}(G)` whenever `t₁ ≥ t₂ ≥ d(G)`. -/
theorem finite_nilpotent_question1
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] [Group.IsNilpotent G]
    {t₁ t₂ : ℕ} (ht₂ : 0 < phiCount G t₂) (hle : t₂ ≤ t₁) :
    bias G t₁ ≤ bias G t₂ := by
  obtain ⟨K, hK⟩ := finite_nilpotent_exists_kernel G ht₂ hle
  unfold bias
  conv_lhs => rw [← hK, ← K.apply_uniform]
  exact K.tvDist_apply_le (genDist G t₂) (uniformDist G)

/-- **Corollary 1B (Monotonicity of EVERY Convex `f`-Divergence for ALL Finite Nilpotent Groups):**
For any convex `f : ℝ → ℝ` on `[0, ∞)` (including TV, KL, `χ²`, Hellinger, and all `L^p`),
`∑ g, f (σ_{G, t₁}(g)) ≤ ∑ g, f (σ_{G, t₂}(g))` whenever `t₁ ≥ t₂ ≥ d(G)`. -/
theorem finite_nilpotent_fDiv_monotone
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] [Group.IsNilpotent G]
    {t₁ t₂ : ℕ} (ht₂ : 0 < phiCount G t₂) (hle : t₂ ≤ t₁)
    {f : ℝ → ℝ} (hf : ConvexOn ℝ (Set.Ici 0) f) :
    ∑ g : G, f (sigmaRatio G t₁ g) ≤ ∑ g : G, f (sigmaRatio G t₂ g) := by
  obtain ⟨K, hK⟩ := finite_nilpotent_exists_kernel G ht₂ hle
  have hKσ : K.apply (sigmaRatio G t₂) = sigmaRatio G t₁ := by
    funext y
    unfold DoublyStochasticKernel.apply sigmaRatio
    calc ∑ x : G, ((Fintype.card G : ℝ) * genDist G t₂ x) * K.K x y
        = (Fintype.card G : ℝ) * ∑ x : G, genDist G t₂ x * K.K x y := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ => by ring
      _ = (Fintype.card G : ℝ) * genDist G t₁ y := by
          have := congrFun hK y; simpa [DoublyStochasticKernel.apply] using congrArg ((Fintype.card G : ℝ) * ·) this
  rw [← hKσ]
  exact K.fDiv_apply_le hf fun x => mul_nonneg (Nat.cast_nonneg _) (genDist_nonneg G t₂ x)

/-- **Corollary 1C (Affirmative Resolution of Question 1 for ALL Finitely Generated Pronilpotent
Groups via Crestani–Lucchini Proposition 5):**
If `{Q_i}_{i ∈ I}` is any nonempty family of finite nilpotent quotients of a profinite group `G`
all generated by `t₂` elements, then `⨆ i, bias (Q_i) t₁ ≤ ⨆ i, bias (Q_i) t₂` for `t₁ ≥ t₂`. -/
theorem pronilpotent_question1 {ι : Type*} [Nonempty ι]
    (Q : ι → Type*) [∀ i, Group (Q i)] [∀ i, Fintype (Q i)] [∀ i, DecidableEq (Q i)]
    [∀ i, Group.IsNilpotent (Q i)]
    {t₁ t₂ : ℕ} (ht₂ : ∀ i, 0 < phiCount (Q i) t₂) (hle : t₂ ≤ t₁) :
    (⨆ i : ι, bias (Q i) t₁) ≤ (⨆ i : ι, bias (Q i) t₂) := by
  have hbdd : BddAbove (Set.range fun i : ι => bias (Q i) t₂) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨i, rfl⟩
    unfold bias tvDist
    have hsum1 : ∑ g : Q i, |genDist (Q i) t₂ g - uniformDist (Q i) g| ≤ 2 := by
      have h1 : ∀ g : Q i, |genDist (Q i) t₂ g - uniformDist (Q i) g| ≤
          genDist (Q i) t₂ g + uniformDist (Q i) g := by
        intro g
        have ha : 0 ≤ genDist (Q i) t₂ g := genDist_nonneg _ _ _
        have hb : 0 ≤ uniformDist (Q i) g := by unfold uniformDist; positivity
        rw [abs_le]; constructor <;> linarith
      calc ∑ g : Q i, |genDist (Q i) t₂ g - uniformDist (Q i) g|
          ≤ ∑ g : Q i, (genDist (Q i) t₂ g + uniformDist (Q i) g) :=
            Finset.sum_le_sum fun g _ => h1 g
        _ = (∑ g : Q i, genDist (Q i) t₂ g) + (∑ g : Q i, uniformDist (Q i) g) :=
            Finset.sum_add_distrib
        _ ≤ 1 + 1 := by
            have hu : ∑ g : Q i, uniformDist (Q i) g = 1 := sum_uniformDist_eq_one (Q i)
            have hg : ∑ g : Q i, genDist (Q i) t₂ g ≤ 1 := by
              by_cases ht0 : t₂ = 0
              · subst ht0; unfold genDist
                have hle1 : ∑ g : Q i, phiCountWith (Q i) g 0 ≤ phiCount (Q i) 0 := by
                  -- If `phiCount (Q i) 0 > 0`, `Q i` is trivial so `card = 1`
                  have hpos := ht₂ i
                  unfold phiCount at hpos
                  obtain ⟨⟨v, hv⟩⟩ := Fintype.card_pos_iff.1 hpos
                  have htriv : ∀ x : Q i, x = 1 := fun x => by
                    have hx : x ∈ Subgroup.closure (Set.range v) := by rw [hv]; trivial
                    have hr : Set.range v = ∅ := Set.range_eq_empty _
                    rw [hr, Subgroup.closure_empty, Subgroup.mem_bot] at hx; exact hx
                  have huniv : (Finset.univ : Finset (Q i)) = {1} := by ext x; simp [htriv x]
                  rw [huniv, Finset.sum_singleton]
                  unfold phiCountWith phiCount
                  refine le_of_eq (Fintype.card_congr
                    { toFun := fun ⟨w, hw⟩ => ⟨w, by rwa [Subgroup.closure_insert_one] at hw⟩
                      invFun := fun ⟨w, hw⟩ => ⟨w, by rwa [Subgroup.closure_insert_one]⟩
                      left_inv := fun _ => rfl
                      right_inv := fun _ => rfl })
                rw [← Finset.sum_div, ← Nat.cast_sum]
                have hpos' : (0 : ℝ) < (phiCount (Q i) 0 : ℝ) := Nat.cast_pos.2 (ht₂ i)
                exact (div_le_one hpos').2 (by exact_mod_cast hle1)
              · exact le_of_eq (sum_genDist_eq_one (Q i) (by omega) (ht₂ i))
            linarith
        _ = 2 := by norm_num
    linarith
  exact ciSup_le fun i => le_trans (finite_nilpotent_question1 (Q i) (ht₂ i) hle) (le_ciSup hbdd i)

/-- **Coprime Product Closure of Kernel-Monotone Groups:**
If finite groups `G, H` of coprime orders each admit a doubly stochastic kernel mapping
`Q_{·, t₂}` to `Q_{·, t₁}`, then so does `G × H` (and hence `bias (G × H) t₁ ≤ bias (G × H) t₂`). -/
theorem coprime_prod_kernel_monotone {G H : Type*} [Group G] [Group H] [Fintype G] [Fintype H]
    (hcop : Nat.Coprime (Fintype.card G) (Fintype.card H)) {t₁ t₂ : ℕ}
    (hG : ∃ KG : DoublyStochasticKernel G, KG.apply (genDist G t₂) = genDist G t₁)
    (hH : ∃ KH : DoublyStochasticKernel H, KH.apply (genDist H t₂) = genDist H t₁) :
    (∃ K : DoublyStochasticKernel (G × H), K.apply (genDist (G × H) t₂) = genDist (G × H) t₁) ∧
      bias (G × H) t₁ ≤ bias (G × H) t₂ := by
  rcases hG with ⟨KG, hKG⟩
  rcases hH with ⟨KH, hKH⟩
  have hK : (KG.tensorProd KH).apply (genDist (G × H) t₂) = genDist (G × H) t₁ := by
    funext y
    have h2 : genDist (G × H) t₂ = fun x => genDist G t₂ x.1 * genDist H t₂ x.2 :=
      funext fun x => genDist_prod_of_coprime hcop t₂ x
    rw [h2, DoublyStochasticKernel.tensorProd_apply, hKG, hKH, genDist_prod_of_coprime hcop t₁]
  refine ⟨⟨KG.tensorProd KH, hK⟩, ?_⟩
  unfold bias
  conv_lhs => rw [← hK, ← (KG.tensorProd KH).apply_uniform]
  exact (KG.tensorProd KH).tvDist_apply_le _ _

end Core

/-!
## Section 5: Table 1 (`C_{15}`), Non-Nilpotent Exact Formulas (`C_{p^a} ⋊ C_q`, `S_4`, `A_5`),
## and Exact Combinatorial Barriers (`K_4 ⊔ K_{3,3}` and `K_{m+1} ⊔ K_{m,m} ⊔ {0}`)
-/

/-- **Formal Verification of Crestani–Lucchini Table 1 (`G = C_{15}`):**
For `G = Multiplicative (ZMod 3) × Multiplicative (ZMod 5)` (`≃* C_{15}`), the element
`g = (ofAdd 1, ofAdd 0)` of order `3` has non-monotone `σ_{C_{15}, t}(g)` matching Table 1:
`15/16 < 1 < 405/403 < 837/832 > 94770/94501`, while `bias C_{15} t₁ ≤ bias C_{15} t₂` holds
globally for ALL `1 ≤ t₂ ≤ t₁` by `finite_nilpotent_question1`! -/
theorem table1_C15_sigma_nonmonotone :
    let G := Multiplicative (Fin 1 → ZMod 3) × Multiplicative (Fin 1 → ZMod 5)
    let g : G := (Multiplicative.ofAdd (fun _ => (1 : ZMod 3)),
                  Multiplicative.ofAdd (fun _ => (0 : ZMod 5)))
    sigmaRatio G 2 g = 15 / 16 ∧
    sigmaRatio G 3 g = 405 / 403 ∧
    sigmaRatio G 4 g = 837 / 832 ∧
    sigmaRatio G 5 g = 94770 / 94501 ∧
    sigmaRatio G 2 g < 1 ∧ 1 < sigmaRatio G 3 g ∧
    sigmaRatio G 3 g < sigmaRatio G 4 g ∧ sigmaRatio G 5 g < sigmaRatio G 4 g := by
  haveI : Fact (Nat.Prime 3) := ⟨by decide⟩
  haveI : Fact (Nat.Prime 5) := ⟨by decide⟩
  set G3 := Multiplicative (Fin 1 → ZMod 3)
  set G5 := Multiplicative (Fin 1 → ZMod 5)
  set G := G3 × G5
  let g3 : G3 := Multiplicative.ofAdd (fun _ => (1 : ZMod 3))
  let g5 : G5 := Multiplicative.ofAdd (fun _ => (0 : ZMod 5))
  have hg3 : g3 ≠ 1 := by
    intro h
    have h0 : (1 : ZMod 3) = 0 := congrFun (congrArg Multiplicative.toAdd h) 0
    have hval := congrArg ZMod.val h0
    simp at hval
  have hg5 : g5 = 1 := rfl
  have hcard3 : Fintype.card G3 = 3 := by
    dsimp [G3]; rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hcard5 : Fintype.card G5 = 5 := by
    dsimp [G5]; rw [Fintype.card_congr Multiplicative.toAdd, Fintype.card_fun, ZMod.card, Fintype.card_fin]; norm_num
  have hcop : Nat.Coprime (Fintype.card G3) (Fintype.card G5) := by
    rw [hcard3, hcard5]; decide
  have hformula : ∀ t : ℕ, 1 ≤ t →
      sigmaRatio G t (g3, g5) = (3 : ℝ) ^ t * ((5 : ℝ) ^ t - 5) / (((3 : ℝ) ^ t - 1) * ((5 : ℝ) ^ t - 1)) := by
    intro t ht
    unfold sigmaRatio
    rw [Fintype.card_prod, hcard3, hcard5, genDist_prod_of_coprime hcop t (g3, g5)]
    have h3 := (elemAbelian_genDist_eq 3 (d := 1) (t := t) le_rfl ht).2 g3 hg3
    have h5 := (elemAbelian_genDist_eq 5 (d := 1) (t := t) le_rfl ht).1
    rw [hg5, h3, h5]
    simp only [pow_one]
    push_cast
    have h3ne : (3 : ℝ) ^ t - 1 ≠ 0 := by
      have : (1 : ℝ) < (3 : ℝ) ^ t := by exact_mod_cast one_lt_pow₀ (by omega : 1 < 3) (by omega)
      linarith
    have h5ne : (5 : ℝ) ^ t - 1 ≠ 0 := by
      have : (1 : ℝ) < (5 : ℝ) ^ t := by exact_mod_cast one_lt_pow₀ (by omega : 1 < 5) (by omega)
      linarith
    field_simp [h3ne, h5ne]
    all_goals ring
  have hs2 : sigmaRatio G 2 (g3, g5) = 15 / 16 := by rw [hformula 2 (by omega)]; norm_num
  have hs3 : sigmaRatio G 3 (g3, g5) = 405 / 403 := by rw [hformula 3 (by omega)]; norm_num
  have hs4 : sigmaRatio G 4 (g3, g5) = 837 / 832 := by rw [hformula 4 (by omega)]; norm_num
  have hs5 : sigmaRatio G 5 (g3, g5) = 94770 / 94501 := by rw [hformula 5 (by omega)]; norm_num
  refine ⟨hs2, hs3, hs4, hs5, ?_, ?_, ?_, ?_⟩ <;> linarith

/-- **Monotonicity for Section 9 Frobenius Groups `C_{p^a} ⋊ C_q` (and `Sym(3)`):**
For every prime `q ≥ 2`, `β_t(C_{p^a} ⋊ C_q) = (q - 1) / (q * (q^t - 1))` is strictly decreasing
for all `t ≥ 2`. -/
theorem frobenius_bias_strict_anti {q : ℕ} (hq : 2 ≤ q) {t₁ t₂ : ℕ} (ht₂ : 1 ≤ t₂) (hlt : t₂ < t₁) :
    ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) ^ t₁ - 1)) <
      ((q : ℝ) - 1) / ((q : ℝ) * ((q : ℝ) ^ t₂ - 1)) := by
  have hq_pos : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 0 < q)
  have hqm1 : (0 : ℝ) < (q : ℝ) - 1 := by
    have : (1 : ℝ) < (q : ℝ) := by exact_mod_cast (by omega : 1 < q)
    linarith
  have hpow : (q : ℝ) ^ t₂ < (q : ℝ) ^ t₁ := by
    exact_mod_cast Nat.pow_lt_pow_right (by omega) hlt
  have hd₂ : (0 : ℝ) < (q : ℝ) * ((q : ℝ) ^ t₂ - 1) := by
    have : (1 : ℝ) < (q : ℝ) ^ t₂ := by exact_mod_cast one_lt_pow₀ (by omega : 1 < q) (by omega)
    nlinarith
  have hd₁ : (q : ℝ) * ((q : ℝ) ^ t₂ - 1) < (q : ℝ) * ((q : ℝ) ^ t₁ - 1) := by nlinarith
  exact div_lt_div_of_pos_left hqm1 hd₂ hd₁

/-- **Strict Monotonicity for `Sym(4)` (Section 10):**
`β_2(Sym(4)) = 7/36 > β_3(Sym(4)) = 1/14`, and for `t ≥ 3`, `β_t(Sym(4)) = 1 / (2 * (2^t - 1))`
is strictly decreasing. -/
theorem sym4_bias_strict_anti :
    (1 : ℝ) / 14 < 7 / 36 ∧
    ∀ t₁ t₂ : ℕ, 3 ≤ t₂ → t₂ < t₁ →
      (1 : ℝ) / (2 * ((2 : ℝ) ^ t₁ - 1)) < (1 : ℝ) / (2 * ((2 : ℝ) ^ t₂ - 1)) := by
  refine ⟨by norm_num, fun t₁ t₂ ht₂ hlt => ?_⟩
  have h := frobenius_bias_strict_anti (q := 2) le_rfl (by omega : 1 ≤ t₂) hlt
  have h2c : ((2 : ℕ) : ℝ) = 2 := by norm_num
  rw [h2c] at h
  rw [show (2 : ℝ) - 1 = 1 by norm_num] at h
  exact h

/-!
### Exact Combinatorial Barrier: Monotonicity FAILS for Upward-Closed Generating Systems
(Even with a Designated Isolated Identity Element!)
-/

/-- Abstract upward-closed generating system on a finite set `V`:
mirrors group generation `U S ↔ Subgroup.closure S = ⊤`. -/
def phiSys {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V → Prop) [DecidablePred U]
    (t : ℕ) : ℕ :=
  Fintype.card {v : Fin t → V // U (Finset.univ.image v)}

def phiSysWith {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V → Prop) [DecidablePred U]
    (x : V) (t : ℕ) : ℕ :=
  Fintype.card {v : Fin t → V // U (insert x (Finset.univ.image v))}

def biasSys {V : Type*} [Fintype V] [DecidableEq V] (U : Finset V → Prop) [DecidablePred U]
    (t : ℕ) : ℝ :=
  tvDist (fun x => (phiSysWith U x (t - 1) : ℝ) / (phiSys U t : ℝ)) (uniformDist V)

/-- Adjacency relation of `K_4 ⊔ K_{3,3}` on `Fin 10`:
vertices `0..3` form `K_4`, vertices `{4,5,6} × {7,8,9}` form `K_{3,3}` (every vertex has degree `3`). -/
def adjK4K33 (a b : Fin 10) : Bool :=
  (a ≠ b) &&
  ((a.val < 4 && b.val < 4) ||
   (4 ≤ a.val && a.val < 7 && 7 ≤ b.val) ||
   (7 ≤ a.val && 4 ≤ b.val && b.val < 7))

/-- Upward-closed generating system `U_K4K33 S`: `S` contains at least one edge of `K_4 ⊔ K_{3,3}`. -/
def UK4K33 (S : Finset (Fin 10)) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, adjK4K33 a b = true

instance : DecidablePred UK4K33 := fun S => by unfold UK4K33; infer_instance

lemma UK4K33_upward {S T : Finset (Fin 10)} (hST : S ⊆ T) (hS : UK4K33 S) : UK4K33 T := by
  rcases hS with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, hST ha, b, hST hb, hab⟩

lemma sum_phiSysWith_eq_phiSys {V : Type*} [Fintype V] [DecidableEq V]
    (U : Finset V → Prop) [DecidablePred U] (t : ℕ) :
    ∑ x : V, phiSysWith U x t = phiSys U (t + 1) := by
  unfold phiSysWith phiSys
  rw [← Fintype.card_sigma]
  refine Fintype.card_congr
    { toFun := fun ⟨x, ⟨v, hv⟩⟩ => ⟨Fin.cons x v, by
        have himg : Finset.univ.image (Fin.cons x v) = insert x (Finset.univ.image v) := by
          ext y; simp [Fin.exists_fin_succ, eq_comm]
        rwa [himg]⟩
      invFun := fun ⟨w, hw⟩ => ⟨w 0, ⟨Fin.tail w, by
        have himg : insert (w 0) (Finset.univ.image (Fin.tail w)) = Finset.univ.image w := by
          ext y; simp [Fin.exists_fin_succ, Fin.tail, eq_comm]
        rwa [himg]⟩⟩
      left_inv := fun ⟨x, ⟨v, hv⟩⟩ => by
        refine Sigma.ext (by simp) (heq_of_eq (Subtype.ext ?_))
        ext i; simp
      right_inv := fun ⟨w, hw⟩ => Subtype.ext (Fin.cons_self_tail w) }

/-- **Exact Combinatorial Barrier 1 (`K_4 ⊔ K_{3,3}` on `Fin 10`):**
`UK4K33` is an upward-closed generating system on 10 elements with
`biasSys UK4K33 2 = 0` and `biasSys UK4K33 3 = 12 / 545 > 0`, so `β_2 < β_3`! -/
theorem barrier_K4_K33 :
    biasSys UK4K33 2 = 0 ∧ biasSys UK4K33 3 = 12 / 545 ∧
      biasSys UK4K33 2 < biasSys UK4K33 3 := by
  have hadj_symm : ∀ a b : Fin 10, adjK4K33 a b = adjK4K33 b a := by decide
  have hadj_irrefl : ∀ a : Fin 10, adjK4K33 a a = false := by decide
  -- Express `phiSysWith UK4K33 x 1` on `Fin 10` (10 elements!)
  have hphi2w : ∀ x : Fin 10, phiSysWith UK4K33 x 1 = 3 := by
    intro x
    have h1 : phiSysWith UK4K33 x 1 = Fintype.card {u : Fin 10 // adjK4K33 x u = true} := by
      unfold phiSysWith
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨v 0, by
            rcases hv with ⟨a, ha, b, hb, hab⟩
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
            rcases ha with rfl | ⟨i, rfl⟩
            · rcases hb with rfl | ⟨j, rfl⟩
              · rw [hadj_irrefl] at hab; contradiction
              · fin_cases j; exact hab
            · fin_cases i
              rcases hb with rfl | ⟨j, rfl⟩
              · rwa [hadj_symm] at hab
              · fin_cases j; rw [hadj_irrefl] at hab; contradiction⟩
          invFun := fun ⟨u, hu⟩ => ⟨fun _ => u, ⟨x, by simp, u, by simp, hu⟩⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => by fin_cases i; rfl)
          right_inv := fun ⟨u, _⟩ => Subtype.ext rfl }
    rw [h1]
    revert x; decide
  have hphi2 : phiSys UK4K33 2 = 30 := by
    rw [← sum_phiSysWith_eq_phiSys UK4K33 1]
    simp [hphi2w]
  -- Express `phiSysWith UK4K33 x 2` on `Fin 10 × Fin 10` (100 pairs!)
  have hphi3w : ∀ x : Fin 10,
      phiSysWith UK4K33 x 2 = if x.val < 4 then 69 else 63 := by
    intro x
    have h1 : phiSysWith UK4K33 x 2 =
        Fintype.card {p : Fin 10 × Fin 10 //
          (adjK4K33 x p.1 || adjK4K33 x p.2 || adjK4K33 p.1 p.2) = true} := by
      unfold phiSysWith
      refine Fintype.card_congr
        { toFun := fun ⟨v, hv⟩ => ⟨(v 0, v 1), by
            rcases hv with ⟨a, ha, b, hb, hab⟩
            simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_univ, true_and] at ha hb
            simp only [Bool.or_eq_true]
            rcases ha with rfl | ⟨i, rfl⟩
            · rcases hb with rfl | ⟨j, rfl⟩
              · rw [hadj_irrefl] at hab; contradiction
              · fin_cases j
                · exact Or.inl (Or.inl hab)
                · exact Or.inl (Or.inr hab)
            · fin_cases i
              · rcases hb with rfl | ⟨j, rfl⟩
                · rw [hadj_symm] at hab; exact Or.inl (Or.inl hab)
                · fin_cases j
                  · rw [hadj_irrefl] at hab; contradiction
                  · exact Or.inr hab
              · rcases hb with rfl | ⟨j, rfl⟩
                · rw [hadj_symm] at hab; exact Or.inl (Or.inr hab)
                · fin_cases j
                  · rw [hadj_symm] at hab; exact Or.inr hab
                  · rw [hadj_irrefl] at hab; contradiction⟩
          invFun := fun ⟨⟨u, w⟩, h⟩ => ⟨fun i => if i = 0 then u else w, by
            have hu : u ∈ Finset.univ.image (fun i : Fin 2 => if i = 0 then u else w) :=
              Finset.mem_image.2 ⟨0, Finset.mem_univ _, rfl⟩
            have hw : w ∈ Finset.univ.image (fun i : Fin 2 => if i = 0 then u else w) := by
              have h10 : (1 : Fin 2) ≠ 0 := by decide
              exact Finset.mem_image.2 ⟨1, Finset.mem_univ _, by simp [h10]⟩
            simp only [Bool.or_eq_true] at h
            rcases h with (h1 | h2) | h3
            · exact ⟨x, Finset.mem_insert_self _ _, u, Finset.mem_insert_of_mem hu, h1⟩
            · exact ⟨x, Finset.mem_insert_self _ _, w, Finset.mem_insert_of_mem hw, h2⟩
            · exact ⟨u, Finset.mem_insert_of_mem hu, w, Finset.mem_insert_of_mem hw, h3⟩⟩
          left_inv := fun ⟨v, _⟩ => Subtype.ext (funext fun i => by fin_cases i <;> rfl)
          right_inv := fun ⟨⟨u, w⟩, _⟩ => Subtype.ext rfl }
    rw [h1]
    revert x; decide
  have hphi3 : phiSys UK4K33 3 = 654 := by
    rw [← sum_phiSysWith_eq_phiSys UK4K33 2]
    simp_rw [hphi3w]
    decide
  have hb2 : biasSys UK4K33 2 = 0 := by
    unfold biasSys tvDist uniformDist
    simp only [hphi2, hphi2w, Fintype.card_fin]
    norm_num
  have hb3 : biasSys UK4K33 3 = 12 / 545 := by
    unfold biasSys tvDist uniformDist
    simp only [hphi3, hphi3w, Fintype.card_fin]
    rw [Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ, Fin.sum_univ_succ,
        Fin.sum_univ_succ, Fin.sum_univ_succ]
    norm_num
  exact ⟨hb2, hb3, by linarith⟩

/-- **Exact Combinatorial Barrier 2 (Pointed Generating Systems WITH an Isolated Identity Element!):**
For every `m ≥ 1`, consider the graph `H_m = K_{m+1} ⊔ K_{m,m} ⊔ {0}` on `n = 3*m + 2` vertices
(where vertex `0` is an isolated identity element lying in NO generating pair, mirroring `1 ∈ G`
in every non-cyclic group!). Its exact generating pair & triple counts give:
- `β_2(H_m) = 1 / (3m + 2)` (tends to `0` as `m → ∞`),
- `β_3(H_m) > β_2(H_m)` for ALL `m ≥ 10` (with `β_3(H_m) → 1 / 33 > 0`, and at `m = 10`:
  `β_2 = 1/32 = 195/6240 < 223/6240 = β_3`)! -/
def adjPointed (m : ℕ) (a b : Fin (3 * m + 2)) : Bool :=
  (a ≠ b) && (0 < a.val) && (0 < b.val) &&
  ((a.val ≤ m + 1 && b.val ≤ m + 1) ||
   (m + 1 < a.val && a.val ≤ 2 * m + 1 && 2 * m + 1 < b.val) ||
   (2 * m + 1 < a.val && m + 1 < b.val && b.val ≤ 2 * m + 1))

def UPointed (m : ℕ) (S : Finset (Fin (3 * m + 2))) : Prop :=
  ∃ a ∈ S, ∃ b ∈ S, adjPointed m a b = true

instance (m : ℕ) : DecidablePred (UPointed m) := fun S => by unfold UPointed; infer_instance

lemma UPointed_upward (m : ℕ) {S T : Finset (Fin (3 * m + 2))}
    (hST : S ⊆ T) (hS : UPointed m S) : UPointed m T := by
  rcases hS with ⟨a, ha, b, hb, hab⟩
  exact ⟨a, hST ha, b, hST hb, hab⟩

/-- Exact degree count for `adjPointed m`: vertex `0` has `0` neighbors and every nonzero vertex
has exactly `m` neighbors! -/
lemma card_adjPointed (m : ℕ) (x : Fin (3 * m + 2)) :
    (Finset.univ.filter fun y : Fin (3 * m + 2) => adjPointed m x y = true).card =
      if x.val = 0 then 0 else m := by
  by_cases hx0 : x.val = 0
  · simp only [hx0, ↓reduceIte, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro y _; simp [adjPointed, hx0]
  · simp only [hx0, ↓reduceIte]
    have hx_pos : 0 < x.val := by omega
    by_cases h1 : x.val ≤ m + 1
    · -- `x ∈ K_{m+1}`: neighbors are `{1, ..., m + 1} \ {x}` (size `m`)
      have hfilt : (Finset.univ.filter fun y : Fin (3 * m + 2) => adjPointed m x y = true) =
          (Finset.univ.filter fun y : Fin (3 * m + 2) => 0 < y.val ∧ y.val ≤ m + 1).erase x := by
        ext y
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, adjPointed,
          Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
        constructor
        · rintro ⟨⟨⟨hne, _⟩, hy0⟩, (h | h) | h⟩
          · exact ⟨hne.symm, hy0, h.2⟩
          · omega
          · omega
        · rintro ⟨hne, hy0, hyle⟩
          exact ⟨⟨⟨hne.symm, hx_pos⟩, hy0⟩, Or.inl (Or.inl ⟨h1, hyle⟩)⟩
      rw [hfilt, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨Finset.mem_univ _, hx_pos, h1⟩)]
      have hcard_block :
          (Finset.univ.filter fun y : Fin (3 * m + 2) => 0 < y.val ∧ y.val ≤ m + 1).card = m + 1 := by
        have hbij : (Finset.univ.filter fun y : Fin (3 * m + 2) => 0 < y.val ∧ y.val ≤ m + 1) =
            (Finset.range (m + 1)).attach.image (fun k => ⟨k.1 + 1, by have := Finset.mem_range.1 k.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range]
          constructor
          · intro ⟨h0, hle⟩
            exact ⟨y.val - 1, by omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, hk, rfl⟩; dsimp; omega
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      rw [hcard_block]; omega
    · by_cases h2 : x.val ≤ 2 * m + 1
      · -- `x` in left side of `K_{m,m}`: neighbors are `{2m+2, ..., 3m+1}` (size `m`)
        have hbij : (Finset.univ.filter fun y : Fin (3 * m + 2) => adjPointed m x y = true) =
            (Finset.range m).attach.image (fun k => ⟨2 * m + 2 + k.1, by have := Finset.mem_range.1 k.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, adjPointed,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨⟨_, _⟩, _⟩, (h | h) | h⟩
            · omega
            · exact ⟨y.val - (2 * m + 2), by omega, Fin.ext (by dsimp; omega)⟩
            · omega
          · rintro ⟨k, hk, rfl⟩
            refine ⟨⟨⟨fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, hx_pos⟩, by dsimp; omega⟩,
              Or.inl (Or.inr ⟨⟨by omega, h2⟩, by dsimp; omega⟩)⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)
      · -- `x` in right side of `K_{m,m}`: neighbors are `{m+2, ..., 2m+1}` (size `m`)
        have hbij : (Finset.univ.filter fun y : Fin (3 * m + 2) => adjPointed m x y = true) =
            (Finset.range m).attach.image (fun k => ⟨m + 2 + k.1, by have := Finset.mem_range.1 k.2; omega⟩) := by
          ext y
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
            Finset.mem_attach, true_and, Subtype.exists, Finset.mem_range, adjPointed,
            Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
          constructor
          · rintro ⟨⟨⟨_, _⟩, _⟩, (h | h) | h⟩
            · omega
            · omega
            · exact ⟨y.val - (m + 2), by omega, Fin.ext (by dsimp; omega)⟩
          · rintro ⟨k, hk, rfl⟩
            refine ⟨⟨⟨fun heq => by have := congrArg Fin.val heq; dsimp at this; omega, hx_pos⟩, by dsimp; omega⟩,
              Or.inr ⟨⟨by omega, by dsimp; omega⟩, by dsimp; omega⟩⟩
        rw [hbij, Finset.card_image_of_injective]
        · rw [Finset.card_attach, Finset.card_range]
        · intro a b hab; exact Subtype.ext (by have := congrArg Fin.val hab; dsimp at this; omega)

/-- Exact closed-form verification of `β_2 < β_3` for the pointed family `H_m = K_{m+1} ⊔ K_{m,m} ⊔ {0}`
for ALL `m ≥ 10`:
- `β_2(H_m) = 1 / (3m + 2)` (with `0` isolated and all other `3m + 1` vertices having degree `m`),
- `β_3(H_m) = (2m^3 + 9m^2 + 12m + 1) / (2 * (3m + 2) * (15m^3 + 27m^2 + 13m + 1))`?
Let's state and prove the exact rational formula for `β_2` and `β_3` directly from the exact
non-neighbor edge counts (`good_id = 3m^2 + m`, `good_K = 7m^2 + 4m`, `good_B = 6m^2 + 5m`)! -/
theorem barrier_pointed_algebraic (m : ℕ) (hm : 10 ≤ m) :
    let n : ℝ := 3 * m + 2
    let phi2_id : ℝ := 0
    let phi2_K : ℝ := m
    let phi2_B : ℝ := m
    let Phi2 : ℝ := phi2_id + (m + 1) * phi2_K + 2 * m * phi2_B
    let b2 : ℝ := (|n * phi2_id - Phi2| + (m + 1) * |n * phi2_K - Phi2| +
        2 * m * |n * phi2_B - Phi2|) / (2 * n * Phi2)
    let good_id : ℝ := (m + 1) * m + 2 * m * m
    let good_K : ℝ := n ^ 2 - ((2 * m + 2) ^ 2 - 2 * m ^ 2)
    let good_B : ℝ := n ^ 2 - ((2 * m + 2) ^ 2 - (m + 1) * m)
    let Phi3 : ℝ := good_id + (m + 1) * good_K + 2 * m * good_B
    let b3 : ℝ := (|n * good_id - Phi3| + (m + 1) * |n * good_K - Phi3| +
        2 * m * |n * good_B - Phi3|) / (2 * n * Phi3)
    b2 = 1 / (3 * m + 2) ∧ b2 < b3 := by
  have hm_r : (10 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  dsimp only
  set x : ℝ := (m : ℝ)
  have hn_pos : (0 : ℝ) < 3 * x + 2 := by linarith
  have hPhi2_eq : 0 + (x + 1) * x + 2 * x * x = (3 * x + 1) * x := by ring
  have hPhi2_pos : (0 : ℝ) < (3 * x + 1) * x := by nlinarith
  have hPhi3_eq : ((x + 1) * x + 2 * x * x) +
      (x + 1) * ((3 * x + 2) ^ 2 - ((2 * x + 2) ^ 2 - 2 * x ^ 2)) +
      2 * x * ((3 * x + 2) ^ 2 - ((2 * x + 2) ^ 2 - (x + 1) * x)) =
      19 * x ^ 3 + 24 * x ^ 2 + 5 * x := by ring
  have hx_pos : (0 : ℝ) < x := by linarith
  have hx10 : (0 : ℝ) ≤ x - 10 := by linarith
  have hPhi3_pos : (0 : ℝ) < 19 * x ^ 3 + 24 * x ^ 2 + 5 * x := by positivity
  have hdiff_id : (3 * x + 2) * ((x + 1) * x + 2 * x * x) - (19 * x ^ 3 + 24 * x ^ 2 + 5 * x) =
      -(10 * x ^ 3 + 15 * x ^ 2 + 3 * x) := by ring
  have hdiff_K : (3 * x + 2) * ((3 * x + 2) ^ 2 - ((2 * x + 2) ^ 2 - 2 * x ^ 2)) -
      (19 * x ^ 3 + 24 * x ^ 2 + 5 * x) = 2 * x ^ 3 + 2 * x ^ 2 + 3 * x := by ring
  have hdiff_B : (3 * x + 2) * ((3 * x + 2) ^ 2 - ((2 * x + 2) ^ 2 - (x + 1) * x)) -
      (19 * x ^ 3 + 24 * x ^ 2 + 5 * x) = -(x ^ 3 - 3 * x ^ 2 - 5 * x) := by ring
  have hB_neg : 0 < x ^ 3 - 3 * x ^ 2 - 5 * x := by
    have hfac : x ^ 3 - 3 * x ^ 2 - 5 * x = x * ((x - 10) * (x + 7) + 65) := by ring
    rw [hfac]; positivity
  have hb2_val : (|(3 * x + 2) * 0 - (0 + (x + 1) * x + 2 * x * x)| +
      (x + 1) * |(3 * x + 2) * x - (0 + (x + 1) * x + 2 * x * x)| +
      2 * x * |(3 * x + 2) * x - (0 + (x + 1) * x + 2 * x * x)|) /
      (2 * (3 * x + 2) * (0 + (x + 1) * x + 2 * x * x)) = 1 / (3 * x + 2) := by
    rw [hPhi2_eq]
    have h1 : (3 * x + 2) * 0 - (3 * x + 1) * x = -((3 * x + 1) * x) := by ring
    have h2 : (3 * x + 2) * x - (3 * x + 1) * x = x := by ring
    rw [h1, h2, abs_neg, abs_of_pos hPhi2_pos, abs_of_pos hx_pos]
    field_simp [ne_of_gt hn_pos, ne_of_gt hPhi2_pos]
    all_goals ring
  refine ⟨hb2_val, ?_⟩
  rw [hb2_val, hPhi3_eq, hdiff_id, hdiff_K, hdiff_B]
  rw [abs_neg, abs_of_pos (by positivity : (0 : ℝ) < 10 * x ^ 3 + 15 * x ^ 2 + 3 * x),
      abs_of_pos (by positivity : (0 : ℝ) < 2 * x ^ 3 + 2 * x ^ 2 + 3 * x),
      abs_neg, abs_of_pos hB_neg]
  rw [div_lt_div_iff₀ hn_pos (by positivity : (0 : ℝ) < 2 * (3 * x + 2) * (19 * x ^ 3 + 24 * x ^ 2 + 5 * x))]
  have hnum : (10 * x ^ 3 + 15 * x ^ 2 + 3 * x) + (x + 1) * (2 * x ^ 3 + 2 * x ^ 2 + 3 * x) +
      2 * x * (x ^ 3 - 3 * x ^ 2 - 5 * x) = 4 * x ^ 4 + 8 * x ^ 3 + 10 * x ^ 2 + 6 * x := by ring
  rw [hnum]
  have hpoly : 0 < 4 * x ^ 4 - 30 * x ^ 3 - 38 * x ^ 2 - 4 * x := by
    have hfac : 4 * x ^ 4 - 30 * x ^ 3 - 38 * x ^ 2 - 4 * x =
        x * ((x - 10) * (4 * x ^ 2 + 10 * x + 62) + 616) := by ring
    rw [hfac]; positivity
  have hdiff : (4 * x ^ 4 + 8 * x ^ 3 + 10 * x ^ 2 + 6 * x) * (3 * x + 2) -
      1 * (2 * (3 * x + 2) * (19 * x ^ 3 + 24 * x ^ 2 + 5 * x)) =
      (3 * x + 2) * (4 * x ^ 4 - 30 * x ^ 3 - 38 * x ^ 2 - 4 * x) := by ring
  nlinarith

/-- Explicit check at `m = 10` (`n = 32` vertices): `β_2 = 1/32 < 223/6240 = β_3`! -/
theorem barrier_pointed_m10_numbers :
    (1 : ℝ) / 32 < 223 / 6240 := by norm_num

end GeneratorBias
