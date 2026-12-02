import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Tauto

/-!
# Negative Resolution of Baber and Talbot's Question 1.2 on Hypercube 2-Subcube Turán Densities

Reference: R. Baber and J. Talbot, *Turán problems in the hypercube*, Section 1 of
D. Ellis and R. Johnson (eds.), *A collection of open problems in celebration of Imre Leader's
60th birthday*, `arXiv:2310.18163v1` (October 2023), pp. 3–4, **Question 1.2**.

## Open Question (Baber–Talbot 2023, Question 1.2)

For `0 ≤ k ≤ d ≤ n`, let `Q_n^k` be the set of all `k`-subcubes of the `n`-dimensional hypercube
`Q_n` (sequences in `{0, 1, *}^n` with exactly `k` coordinates equal to `*`), let `ex_k(n, d)` be
the maximum size of a `Q_n^d`-free subset `S ⊆ Q_n^k`, and let
`π_k(d) = lim_{n → ∞} ex_k(n, d) / |Q_n^k|`.

Baber and Talbot construct:
- `D_2^{d+1}` showing `π_2(d + 1) ≥ 1 - 1 / d^2` (for `d + 1 = 3m + 2`: `1 - 1 / (3m + 1)^2`),
- `C_2^{3m+2}` showing `π_2(3m + 2) ≥ 1 - 1 / (m + 1)^3` (larger than `D_2^{3m+2}` for `m ≥ 7`),

and ask (Question 1.2):
> *Is `π_2(3m + 2) = 1 - 1 / (m + 1)^3` for `m ≥ 7`?*

## Main Results Formalized in This File

We disprove Question 1.2 for **every** `m ≥ 7` (in fact beating `C_2^{3m+2}` for every `m ≥ 1`,
and beating both `C_2^{3m+2}` and `D_2^{3m+2}` for every `m ≥ 3`):

1. **Monotonicity & Existence of `π_k(d)` (`exDensity_antitone`, `tendsto_turanDensity`):**
   We formalize codimension-1 face averaging to prove `n ↦ ex_k(n, d) / |Q_n^k|` is monotone
   non-increasing for `n ≥ d` and converges to `π_k(d) = ⨅ n, exDensity k d (n + d)`.
2. **Two-Interval Asymmetric Modular Construction (`twoIntervalSet_free`,
   `twoIntervalSet_card_bound`, `turanDensity_twoInterval_lower_bound`):**
   For every `d ≥ 3`, setting `T = ⌈d/2⌉ = (d+1)/2`, `a = ⌊T/2⌋`, `b = T - a`, `c = d + 1 - T`,
   we construct an explicit `Q_n^d`-free family `S_{n,d} ⊆ Q_n^2` satisfying the **exact finite-`n`**
   density bound `|S_{n,d}| / |Q_n^2| ≥ 1 - 1 / (2 a b c)` for every `n ≥ d`, hence
   `π_2(d) ≥ 1 - 1 / (2 a b c)`.
3. **Complete Refutation of Question 1.2 (`baber_talbot_question_1_2_disproved`):**
   For every `m ≥ 1`, `2 a b c > (m + 1)^3`, so `π_2(3m + 2) > 1 - 1 / (m + 1)^3` (refuting
   Question 1.2 for every `m ≥ 7`), and for every `m ≥ 3`, `2 a b c > (3m + 1)^2` as well.
   At `m = 7` (`d = 23`), `π_2(23) ≥ 863/864 > 511/512 > 483/484`.
-/

open scoped BigOperators

namespace HypercubeSubcubeTuran

/-! ## Section 1: Subcubes, `Q_n^d`-Freeness, `ex_k(n, d)`, and Existence of `π_k(d)` -/

section SubcubeBasics

/-- Alphabet `{0, 1, *}` for coordinates of hypercube subcubes. -/
inductive Tri : Type
  | zero
  | one
  | star
  deriving DecidableEq, Repr

instance : Fintype Tri where
  elems := {Tri.zero, Tri.one, Tri.star}
  complete x := by cases x <;> simp

/-- Convert a Boolean bit to a fixed coordinate (`zero` / `one`). -/
def Tri.ofBool : Bool → Tri
  | false => Tri.zero
  | true => Tri.one

lemma Tri.ofBool_ne_star (b : Bool) : Tri.ofBool b ≠ Tri.star := by
  cases b <;> decide

lemma Tri.ofBool_injective : Function.Injective Tri.ofBool := by
  intro b₁ b₂ h; cases b₁ <;> cases b₂ <;> simp [Tri.ofBool] at h ⊢

/-- The set of flip-bit coordinates (`s i = *`) of a subcube `s`. -/
def flipBits {n : ℕ} (s : Fin n → Tri) : Finset (Fin n) :=
  Finset.univ.filter (fun i => s i = Tri.star)

/-- The set `Q_n^k` of all `k`-subcubes of the `n`-dimensional hypercube `Q_n`. -/
def subcubes (n k : ℕ) : Finset (Fin n → Tri) :=
  Finset.univ.filter (fun s => (flipBits s).card = k)

/-- A `d`-subcube `t` contains a `k`-subcube `s` if `s` agrees with `t` on every non-flip-bit of `t`. -/
def contains {n : ℕ} (t s : Fin n → Tri) : Prop :=
  ∀ i : Fin n, t i ≠ Tri.star → s i = t i

/-- A family `S ⊆ Q_n^k` is `Q_n^d`-free if every `t ∈ Q_n^d` contains some `s ∈ Q_n^k \ S`. -/
def IsSubcubeFree (n k d : ℕ) (S : Finset (Fin n → Tri)) : Prop :=
  S ⊆ subcubes n k ∧ ∀ t ∈ subcubes n d, ∃ s ∈ subcubes n k, contains t s ∧ s ∉ S

/-- Exact count `|Q_n^k| = C(n, k) · 2^(n - k)`. -/
theorem card_subcubes (n k : ℕ) : (subcubes n k).card = Nat.choose n k * 2 ^ (n - k) := by
  rw [subcubes, Finset.card_eq_sum_card_fiberwise (f := flipBits)
    (t := (Finset.univ : Finset (Fin n)).powersetCard k)]
  · have hfib : ∀ F ∈ (Finset.univ : Finset (Fin n)).powersetCard k,
        ((Finset.univ.filter (fun s : Fin n → Tri => (flipBits s).card = k)).filter
          (fun s => flipBits s = F)).card = 2 ^ (n - k) := by
      intro F hF
      have hFcard : F.card = k := (Finset.mem_powersetCard.mp hF).2
      have hset : (Finset.univ.filter (fun s : Fin n → Tri => (flipBits s).card = k)).filter
            (fun s => flipBits s = F) =
          Finset.univ.filter (fun s : Fin n → Tri => flipBits s = F) := by
        ext s; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun h => h.2, fun h => ⟨by rw [h, hFcard], h⟩⟩
      rw [hset]
      have hcomp_card : (Finset.univ \ F).card = n - k := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ F), Finset.card_univ, Fintype.card_fin, hFcard]
      have h2 : (Finset.univ : Finset ({x : Fin n // x ∈ Finset.univ \ F} → Bool)).card = 2 ^ (n - k) := by
        rw [Finset.card_univ, Fintype.card_fun, Fintype.card_bool, Fintype.card_coe, hcomp_card]
      rw [← h2]
      refine Finset.card_bij
        (fun s _ (i : {x : Fin n // x ∈ Finset.univ \ F}) => decide (s i.1 = Tri.one))
        (fun _ _ => Finset.mem_univ _) ?_ ?_
      · intro s₁ hs₁ s₂ hs₂ heq
        have hf1 : flipBits s₁ = F := (Finset.mem_filter.mp hs₁).2
        have hf2 : flipBits s₂ = F := (Finset.mem_filter.mp hs₂).2
        funext i
        by_cases hi : i ∈ F
        · have h1 : s₁ i = Tri.star := by
            have : i ∈ flipBits s₁ := hf1.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          have h2' : s₂ i = Tri.star := by
            have : i ∈ flipBits s₂ := hf2.symm ▸ hi
            exact (Finset.mem_filter.mp this).2
          rw [h1, h2']
        · have hmem : i ∈ Finset.univ \ F := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩
          have hb := congrFun heq ⟨i, hmem⟩
          have hn1 : s₁ i ≠ Tri.star := fun h => hi (hf1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          have hn2 : s₂ i ≠ Tri.star := fun h => hi (hf2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
          cases h1 : s₁ i <;> cases h2' : s₂ i <;> simp_all
      · intro g _
        let s : Fin n → Tri := fun i =>
          if hi : i ∈ F then Tri.star
          else Tri.ofBool (g ⟨i, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hi⟩⟩)
        refine ⟨s, ?_, ?_⟩
        · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          ext i
          simp only [flipBits, Finset.mem_filter, Finset.mem_univ, true_and, s]
          by_cases hi : i ∈ F
          · simp [hi]
          · simp [hi, Tri.ofBool_ne_star]
        · funext ⟨i, hi⟩
          have hnot : i ∉ F := (Finset.mem_sdiff.mp hi).2
          simp only [s, dif_neg hnot]
          cases g ⟨i, hi⟩ <;> rfl
    rw [Finset.sum_congr rfl hfib, Finset.sum_const, smul_eq_mul,
      Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s hs
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, (Finset.mem_filter.mp hs).2⟩

lemma card_subcubes_pos {n k : ℕ} (hk : k ≤ n) : 0 < (subcubes n k).card := by
  rw [card_subcubes]
  exact Nat.mul_pos (Nat.choose_pos hk) (pow_pos (by omega) _)

/-- Any `d`-subcube contains a `k`-subcube whenever `k ≤ d`. -/
lemma exists_contained_subcube {n k d : ℕ} (hkd : k ≤ d) {t : Fin n → Tri}
    (ht : t ∈ subcubes n d) : ∃ s ∈ subcubes n k, contains t s := by
  have hcard : (flipBits t).card = d := (Finset.mem_filter.mp ht).2
  rcases Finset.exists_subset_card_eq (by omega : k ≤ (flipBits t).card) with ⟨F, hFsub, hFcard⟩
  let s : Fin n → Tri := fun i =>
    if t i = Tri.star then (if i ∈ F then Tri.star else Tri.zero) else t i
  refine ⟨s, ?_, ?_⟩
  · simp only [subcubes, Finset.mem_filter, Finset.mem_univ, true_and]
    have hfl : flipBits s = F := by
      ext i
      simp only [flipBits, Finset.mem_filter, Finset.mem_univ, true_and, s]
      constructor
      · intro h
        split_ifs at h with h1 h2 <;> simp_all
      · intro hi
        have htstar : t i = Tri.star := (Finset.mem_filter.mp (hFsub hi)).2
        simp [htstar, hi]
    rw [hfl, hFcard]
  · intro i hi
    simp [s, hi]

lemma empty_isSubcubeFree {n k d : ℕ} (hkd : k ≤ d) : IsSubcubeFree n k d ∅ := by
  refine ⟨Finset.empty_subset _, fun t ht => ?_⟩
  rcases exists_contained_subcube hkd ht with ⟨s, hs, hcont⟩
  exact ⟨s, hs, hcont, Finset.notMem_empty s⟩

/-- Extremal number `ex_k(n, d) = max { |S| : S ⊆ Q_n^k is Q_n^d-free }`. -/
noncomputable def ex (k n d : ℕ) : ℕ :=
  sSup { m : ℕ | ∃ S : Finset (Fin n → Tri), IsSubcubeFree n k d S ∧ S.card = m }

lemma ex_set_bddAbove (k n d : ℕ) :
    BddAbove { m : ℕ | ∃ S : Finset (Fin n → Tri), IsSubcubeFree n k d S ∧ S.card = m } := by
  refine ⟨(subcubes n k).card, ?_⟩
  rintro m ⟨S, hfree, rfl⟩
  exact Finset.card_le_card hfree.1

lemma card_le_ex {k n d : ℕ} {S : Finset (Fin n → Tri)} (hfree : IsSubcubeFree n k d S) :
    S.card ≤ ex k n d :=
  le_csSup (ex_set_bddAbove k n d) ⟨S, hfree, rfl⟩

lemma exists_ex_witness {k n d : ℕ} (hkd : k ≤ d) :
    ∃ S : Finset (Fin n → Tri), IsSubcubeFree n k d S ∧ S.card = ex k n d := by
  have hne : { m : ℕ | ∃ S : Finset (Fin n → Tri), IsSubcubeFree n k d S ∧ S.card = m }.Nonempty :=
    ⟨0, ∅, empty_isSubcubeFree hkd, Finset.card_empty⟩
  exact Nat.sSup_mem hne (ex_set_bddAbove k n d)

lemma ex_le_card_subcubes {k n d : ℕ} (hkd : k ≤ d) : ex k n d ≤ (subcubes n k).card := by
  rcases exists_ex_witness (n := n) hkd with ⟨S, hfree, hcard⟩
  rw [← hcard]
  exact Finset.card_le_card hfree.1

/-- Normalized extremal density `ex_k(n, d) / |Q_n^k|`. -/
noncomputable def exDensity (k d n : ℕ) : ℝ :=
  (ex k n d : ℝ) / ((subcubes n k).card : ℝ)

/-- Codimension-1 face restriction of a family `S ⊆ Q_{n+1}^k` along coordinate `j` with value `b`. -/
def restrictFace {n : ℕ} (j : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin (n + 1) → Tri)) : Finset (Fin n → Tri) :=
  (S.filter (fun s => s j = Tri.ofBool b)).image (fun s => s ∘ j.succAbove)

lemma restrictFace_card {n : ℕ} (j : Fin (n + 1)) (b : Bool)
    (S : Finset (Fin (n + 1) → Tri)) :
    (restrictFace j b S).card = (S.filter (fun s => s j = Tri.ofBool b)).card := by
  refine Finset.card_image_of_injOn ?_
  intro s₁ hs₁ s₂ hs₂ heq
  have h1 : s₁ j = Tri.ofBool b := (Finset.mem_filter.mp hs₁).2
  have h2 : s₂ j = Tri.ofBool b := (Finset.mem_filter.mp hs₂).2
  funext i
  by_cases hi : i = j
  · subst hi; rw [h1, h2]
  · rcases Fin.exists_succAbove_eq hi with ⟨r, rfl⟩
    exact congrFun heq r

lemma flipBits_insertNth_ofBool {n : ℕ} (j : Fin (n + 1)) (b : Bool) (t : Fin n → Tri) :
    flipBits (j.insertNth (Tri.ofBool b) t) = (flipBits t).map j.succAboveEmb := by
  ext i
  simp only [flipBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map]
  by_cases hi : i = j
  · subst i
    simp only [Fin.insertNth_apply_same, Tri.ofBool_ne_star, false_iff, not_exists]
    intro r hr
    exact Fin.succAbove_ne j r hr.2
  · rcases Fin.exists_succAbove_eq hi with ⟨r, rfl⟩
    simp only [Fin.insertNth_apply_succAbove, Fin.succAboveEmb_apply]
    constructor
    · intro hr; exact ⟨r, hr, rfl⟩
    · rintro ⟨r', hr', heq⟩
      have : r' = r := j.succAbove_right_injective heq
      rwa [← this]

lemma flipBits_comp_succAbove {n : ℕ} (j : Fin (n + 1)) {s : Fin (n + 1) → Tri}
    (hsj : s j ≠ Tri.star) :
    (flipBits (s ∘ j.succAbove)).card = (flipBits s).card := by
  have hmap : (flipBits (s ∘ j.succAbove)).map j.succAboveEmb = flipBits s := by
    ext i
    simp only [Finset.mem_map, flipBits, Finset.mem_filter, Finset.mem_univ, true_and,
      Fin.succAboveEmb_apply, Function.comp_apply]
    by_cases hi : i = j
    · subst i
      simp only [hsj, iff_false, not_exists]
      intro r hr
      exact Fin.succAbove_ne j r hr.2
    · rcases Fin.exists_succAbove_eq hi with ⟨r, rfl⟩
      constructor
      · rintro ⟨r', hr', heq⟩
        have : r' = r := j.succAbove_right_injective heq
        rwa [← this]
      · intro hr; exact ⟨r, hr, rfl⟩
  rw [← hmap, Finset.card_map]

lemma restrictFace_free {n k d : ℕ} (j : Fin (n + 1)) (b : Bool)
    {S : Finset (Fin (n + 1) → Tri)} (hfree : IsSubcubeFree (n + 1) k d S) :
    IsSubcubeFree n k d (restrictFace j b S) := by
  constructor
  · intro u hu
    rcases Finset.mem_image.mp hu with ⟨s, hs, rfl⟩
    have hsS : s ∈ subcubes (n + 1) k := hfree.1 (Finset.mem_filter.mp hs).1
    have hsj : s j = Tri.ofBool b := (Finset.mem_filter.mp hs).2
    simp only [subcubes, Finset.mem_filter, Finset.mem_univ, true_and] at hsS ⊢
    rw [flipBits_comp_succAbove j (hsj ▸ Tri.ofBool_ne_star b), hsS]
  · intro t ht
    let t' : Fin (n + 1) → Tri := j.insertNth (Tri.ofBool b) t
    have ht' : t' ∈ subcubes (n + 1) d := by
      simp only [subcubes, Finset.mem_filter, Finset.mem_univ, true_and] at ht ⊢
      rw [flipBits_insertNth_ofBool, Finset.card_map, ht]
    rcases hfree.2 t' ht' with ⟨s', hs', hcont', hs'not⟩
    have hs'j : s' j = Tri.ofBool b := by
      have ht'j : t' j = Tri.ofBool b := by simp [t']
      have := hcont' j (ht'j ▸ Tri.ofBool_ne_star b)
      rwa [ht'j] at this
    refine ⟨s' ∘ j.succAbove, ?_, ?_, ?_⟩
    · simp only [subcubes, Finset.mem_filter, Finset.mem_univ, true_and] at hs' ⊢
      rw [flipBits_comp_succAbove j (hs'j ▸ Tri.ofBool_ne_star b), hs']
    · intro r hr
      have ht'r : t' (j.succAbove r) = t r := by simp [t']
      have := hcont' (j.succAbove r) (ht'r ▸ hr)
      simpa [Function.comp_apply, ht'r] using this
    · intro hmem
      rcases Finset.mem_image.mp hmem with ⟨u, hu, heq⟩
      have huj : u j = Tri.ofBool b := (Finset.mem_filter.mp hu).2
      have hu_eq : u = s' := by
        funext i
        by_cases hi : i = j
        · subst hi; rw [huj, hs'j]
        · rcases Fin.exists_succAbove_eq hi with ⟨r, rfl⟩
          exact congrFun heq r
      exact hs'not (hu_eq ▸ (Finset.mem_filter.mp hu).1)

/-- Double-counting inequality `(n + 1 - k) · ex_k(n + 1, d) ≤ 2(n + 1) · ex_k(n, d)`. -/
theorem ex_step_ineq {k n d : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    (n + 1 - k) * ex k (n + 1) d ≤ 2 * (n + 1) * ex k n d := by
  rcases exists_ex_witness (n := n + 1) hkd with ⟨S, hfree, hScard⟩
  rw [← hScard]
  have hsum_le : ∑ j : Fin (n + 1), ∑ b : Bool, (restrictFace j b S).card ≤
      2 * (n + 1) * ex k n d := by
    calc
      ∑ j : Fin (n + 1), ∑ b : Bool, (restrictFace j b S).card
          ≤ ∑ _j : Fin (n + 1), ∑ _b : Bool, ex k n d :=
            Finset.sum_le_sum fun j _ => Finset.sum_le_sum fun b _ =>
              card_le_ex (restrictFace_free j b hfree)
      _ = 2 * (n + 1) * ex k n d := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_bool, Fintype.card_fin,
              smul_eq_mul]; ring
  have hsum_eq : ∑ j : Fin (n + 1), ∑ b : Bool, (restrictFace j b S).card =
      (n + 1 - k) * S.card := by
    have hrw : ∀ j : Fin (n + 1), ∑ b : Bool, (restrictFace j b S).card =
        ∑ s ∈ S, if s j ≠ Tri.star then 1 else 0 := by
      intro j
      simp only [restrictFace_card, Finset.card_filter]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases s j <;> decide
    simp_rw [hrw]
    rw [Finset.sum_comm]
    have hinner : ∀ s ∈ S, (∑ j : Fin (n + 1), if s j ≠ Tri.star then 1 else 0) = n + 1 - k := by
      intro s hs
      have hfl : (flipBits s).card = k := (Finset.mem_filter.mp (hfree.1 hs)).2
      have hfilt : (Finset.univ.filter (fun j : Fin (n + 1) => s j ≠ Tri.star)) =
          Finset.univ \ flipBits s := by
        ext j; simp [flipBits]
      rw [← Finset.card_filter, hfilt, Finset.card_sdiff_of_subset (Finset.subset_univ _),
        Finset.card_univ, Fintype.card_fin, hfl]
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, smul_eq_mul, mul_comm]
  omega

/-- Exact combinatorial identity `(n + 1 - k) · |Q_{n+1}^k| = 2(n + 1) · |Q_n^k|` for `k ≤ n`. -/
lemma subcubes_step_identity {n k : ℕ} (hk : k ≤ n) :
    (n + 1 - k) * (subcubes (n + 1) k).card = 2 * (n + 1) * (subcubes n k).card := by
  rw [card_subcubes, card_subcubes]
  have hpow : 2 ^ (n + 1 - k) = 2 * 2 ^ (n - k) := by
    have : n + 1 - k = (n - k) + 1 := by omega
    rw [this, pow_succ]; ring
  have hch : (n + 1 - k) * Nat.choose (n + 1) k = (n + 1) * Nat.choose n k := by
    have h1 := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
    have h2 := Nat.choose_mul_factorial_mul_factorial hk
    have hfac : (n + 1 - k).factorial = (n + 1 - k) * (n - k).factorial := by
      have : n + 1 - k = (n - k) + 1 := by omega
      rw [this, Nat.factorial_succ]
    have hnfac : (n + 1).factorial = (n + 1) * n.factorial := Nat.factorial_succ n
    have hpos : 0 < k.factorial * (n - k).factorial :=
      Nat.mul_pos (Nat.factorial_pos k) (Nat.factorial_pos (n - k))
    have hmul : ((n + 1 - k) * Nat.choose (n + 1) k) * (k.factorial * (n - k).factorial) =
        ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial) := by
      calc
        ((n + 1 - k) * Nat.choose (n + 1) k) * (k.factorial * (n - k).factorial)
            = Nat.choose (n + 1) k * k.factorial * ((n + 1 - k) * (n - k).factorial) := by ring
        _ = Nat.choose (n + 1) k * k.factorial * (n + 1 - k).factorial := by rw [← hfac]
        _ = (n + 1).factorial := h1
        _ = (n + 1) * n.factorial := hnfac
        _ = (n + 1) * (Nat.choose n k * k.factorial * (n - k).factorial) := by rw [← h2]
        _ = ((n + 1) * Nat.choose n k) * (k.factorial * (n - k).factorial) := by ring
    exact Nat.eq_of_mul_eq_mul_right hpos hmul
  calc
    (n + 1 - k) * (Nat.choose (n + 1) k * 2 ^ (n + 1 - k))
        = ((n + 1 - k) * Nat.choose (n + 1) k) * (2 * 2 ^ (n - k)) := by rw [hpow]; ring
    _ = ((n + 1) * Nat.choose n k) * (2 * 2 ^ (n - k)) := by rw [hch]
    _ = 2 * (n + 1) * (Nat.choose n k * 2 ^ (n - k)) := by ring

/-- Monotonicity: `exDensity k d (n + 1) ≤ exDensity k d n` for `k ≤ d ≤ n`. -/
theorem exDensity_succ_le {k d n : ℕ} (hkd : k ≤ d) (hdn : d ≤ n) :
    exDensity k d (n + 1) ≤ exDensity k d n := by
  unfold exDensity
  have hpos1 : (0 : ℝ) < ((subcubes (n + 1) k).card : ℝ) :=
    Nat.cast_pos.mpr (card_subcubes_pos (by omega))
  have hpos2 : (0 : ℝ) < ((subcubes n k).card : ℝ) :=
    Nat.cast_pos.mpr (card_subcubes_pos (by omega))
  rw [div_le_div_iff₀ hpos1 hpos2]
  have hstep : ((n + 1 - k : ℕ) : ℝ) * (ex k (n + 1) d : ℝ) ≤
      ((2 * (n + 1) : ℕ) : ℝ) * (ex k n d : ℝ) := by
    exact_mod_cast ex_step_ineq hkd hdn
  have hid : ((n + 1 - k : ℕ) : ℝ) * ((subcubes (n + 1) k).card : ℝ) =
      ((2 * (n + 1) : ℕ) : ℝ) * ((subcubes n k).card : ℝ) := by
    exact_mod_cast subcubes_step_identity (by omega : k ≤ n)
  have hnk_pos : (0 : ℝ) < ((n + 1 - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have h2n_pos : (0 : ℝ) < ((2 * (n + 1) : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  nlinarith

/-- The shifted sequence `m ↦ exDensity k d (m + d)` is antitone for `k ≤ d`. -/
theorem exDensity_shift_antitone {k d : ℕ} (hkd : k ≤ d) :
    Antitone (fun m => exDensity k d (m + d)) :=
  antitone_nat_of_succ_le fun m => by
    simpa [Nat.succ_add] using exDensity_succ_le hkd (Nat.le_add_left d m)

lemma exDensity_nonneg (k d n : ℕ) : 0 ≤ exDensity k d n := by
  unfold exDensity
  positivity

/-- The hypercube Turán density `π_k(d) = lim_{n → ∞} ex_k(n, d) / |Q_n^k|`. -/
noncomputable def turanDensity (k d : ℕ) : ℝ :=
  ⨅ m : ℕ, exDensity k d (m + d)

/-- **Existence of the Turán Density `π_k(d)`:** for all `k ≤ d`, `exDensity k d n → turanDensity k d`. -/
theorem tendsto_turanDensity {k d : ℕ} (hkd : k ≤ d) :
    Filter.Tendsto (exDensity k d) Filter.atTop (nhds (turanDensity k d)) := by
  have hbdd : BddBelow (Set.range (fun m : ℕ => exDensity k d (m + d))) :=
    ⟨0, by rintro _ ⟨m, rfl⟩; exact exDensity_nonneg k d (m + d)⟩
  have ht : Filter.Tendsto (fun m : ℕ => exDensity k d (m + d)) Filter.atTop
      (nhds (turanDensity k d)) :=
    tendsto_atTop_ciInf (exDensity_shift_antitone hkd) hbdd
  exact (Filter.tendsto_add_atTop_iff_nat d).mp ht

/-- If `c ≤ exDensity k d n` for every `n ≥ d`, then `c ≤ π_k(d)`. -/
theorem le_turanDensity_of_forall {k d : ℕ} (c : ℝ)
    (h : ∀ n : ℕ, d ≤ n → c ≤ exDensity k d n) :
    c ≤ turanDensity k d := by
  unfold turanDensity
  exact le_ciInf fun m => h (m + d) (Nat.le_add_left d m)

end SubcubeBasics

/-! ## Section 2: Minimum-Size Hamming Weight Residue Class (Zero-Error Pigeonhole) -/

section MinResidue

/-- Hamming weight of a Boolean vector of length `L`. -/
def bitWeight {L : ℕ} (x : Fin L → Bool) : ℕ :=
  (Finset.univ.filter (fun i => x i = true)).card

/-- Number of bitstrings in `{0, 1}^L` whose Hamming weight is congruent to `r (mod M)`. -/
def weightResCount (L M r : ℕ) : ℕ :=
  (Finset.univ.filter (fun x : Fin L → Bool => bitWeight x % M = r)).card

lemma sum_weightResCount (L M : ℕ) (hM : 0 < M) :
    ∑ r : Fin M, weightResCount L M r.1 = 2 ^ L := by
  have hpart := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin L → Bool)))
    (t := (Finset.univ : Finset (Fin M)))
    (f := fun x : Fin L → Bool => (⟨bitWeight x % M, Nat.mod_lt _ hM⟩ : Fin M))
    (fun _ _ => Finset.mem_univ _)
  have hcard : (Finset.univ : Finset (Fin L → Bool)).card = 2 ^ L := by
    simp [Fintype.card_pi]
  rw [hcard] at hpart
  rw [hpart]
  refine Finset.sum_congr rfl fun r _ => ?_
  unfold weightResCount
  apply congrArg Finset.card
  ext x
  simp [Fin.ext_iff]

/-- Pigeonhole lemma: for every `L` and `M > 0`, some residue `r < M` has `M · count ≤ 2^L`. -/
lemma exists_minRes (L M : ℕ) (hM : 0 < M) :
    ∃ r : Fin M, M * weightResCount L M r.1 ≤ 2 ^ L := by
  by_contra hall
  push_neg at hall
  have hsum_gt : ∑ _r : Fin M, 2 ^ L < ∑ r : Fin M, M * weightResCount L M r.1 :=
    Finset.sum_lt_sum_of_nonempty
      (Finset.univ_nonempty_iff.mpr ⟨⟨0, hM⟩⟩)
      (fun r _ => hall r)
  rw [← Finset.mul_sum, sum_weightResCount L M hM, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, smul_eq_mul] at hsum_gt
  exact lt_irrefl _ hsum_gt

/-- Chosen minimum-population residue class in `{0, …, M - 1}` for length `L` and modulus `M`. -/
noncomputable def minRes (L M : ℕ) (hM : 0 < M) : ℕ :=
  (exists_minRes L M hM).choose.1

lemma minRes_lt (L M : ℕ) (hM : 0 < M) : minRes L M hM < M :=
  (exists_minRes L M hM).choose.2

lemma mul_weightResCount_minRes_le (L M : ℕ) (hM : 0 < M) :
    M * weightResCount L M (minRes L M hM) ≤ 2 ^ L :=
  (exists_minRes L M hM).choose_spec

end MinResidue

/-! ## Section 3: The Two-Interval Asymmetric Modular Construction -/

section TwoIntervalConstruction

/-- Threshold `T = ⌈d / 2⌉ = (d + 1) / 2`. -/
def paramT (d : ℕ) : ℕ := (d + 1) / 2

/-- First modulus `a = ⌊T / 2⌋`. -/
def paramA (d : ℕ) : ℕ := paramT d / 2

/-- Second modulus `b = T - a = ⌈T / 2⌉`. -/
def paramB (d : ℕ) : ℕ := paramT d - paramA d

/-- Third modulus `c = d + 1 - T`. -/
def paramC (d : ℕ) : ℕ := d + 1 - paramT d

lemma paramA_pos {d : ℕ} (hd : 3 ≤ d) : 0 < paramA d := by
  unfold paramA paramT; omega

lemma paramB_pos {d : ℕ} (hd : 3 ≤ d) : 0 < paramB d := by
  unfold paramB paramA paramT; omega

lemma paramC_pos {d : ℕ} (hd : 3 ≤ d) : 0 < paramC d := by
  unfold paramC paramT; omega

lemma param_sum {d : ℕ} (hd : 3 ≤ d) : paramA d + paramB d + paramC d = d + 1 := by
  have hT : paramT d ≤ d + 1 := by unfold paramT; omega
  have hA : paramA d ≤ paramT d := by unfold paramA; omega
  unfold paramB paramC; omega

/-- Number of `1`-bits of `s` strictly to the left of `i`. -/
def segWeight0 {n : ℕ} (s : Fin n → Tri) (i : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => p < i ∧ s p = Tri.one)).card

/-- Number of `1`-bits of `s` strictly between `i` and `j`. -/
def segWeight1 {n : ℕ} (s : Fin n → Tri) (i j : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => i < p ∧ p < j ∧ s p = Tri.one)).card

/-- Number of `1`-bits of `s` strictly to the right of `j`. -/
def segWeight2 {n : ℕ} (s : Fin n → Tri) (j : Fin n) : ℕ :=
  (Finset.univ.filter (fun p : Fin n => j < p ∧ s p = Tri.one)).card

/-- A `2`-subcube `s` is forbidden iff both flip-bits lie in the left half `< n / 2` and hit
the `(a, b, c)` minimum residues, or both lie in the right half `≥ n / 2` and hit `(c, b, a)`. -/
def isForbidden (n d : ℕ) (hd : 3 ≤ d) (s : Fin n → Tri) : Prop :=
  ∃ (i j : Fin n), i < j ∧ flipBits s = {i, j} ∧
    ((j.1 < n / 2 ∧
        segWeight0 s i % paramA d = minRes i.1 (paramA d) (paramA_pos hd) ∧
        segWeight1 s i j % paramB d = minRes (j.1 - i.1 - 1) (paramB d) (paramB_pos hd) ∧
        segWeight2 s j % paramC d = minRes (n - 1 - j.1) (paramC d) (paramC_pos hd)) ∨
     (n / 2 ≤ i.1 ∧
        segWeight0 s i % paramC d = minRes i.1 (paramC d) (paramC_pos hd) ∧
        segWeight1 s i j % paramB d = minRes (j.1 - i.1 - 1) (paramB d) (paramB_pos hd) ∧
        segWeight2 s j % paramA d = minRes (n - 1 - j.1) (paramA d) (paramA_pos hd)))

/-- The allowed `Q_n^d`-free family `S_{n, d} ⊆ Q_n^2` of our two-interval construction. -/
noncomputable def twoIntervalSet (n d : ℕ) (hd : 3 ≤ d) : Finset (Fin n → Tri) :=
  @Finset.filter _ (fun s => ¬ isForbidden n d hd s) (Classical.decPred _) (subcubes n 2)

/-- Residue-shifting arithmetic: given any `B`, modulus `M > 0`, and target `r < M`,
there exists `u < M` such that `(B + u) % M = r`. -/
lemma exists_shift_mod (B M r : ℕ) (hM : 0 < M) (hr : r < M) :
    ∃ u : ℕ, u < M ∧ (B + u) % M = r := by
  let u := (r + M - B % M) % M
  refine ⟨u, Nat.mod_lt _ hM, ?_⟩
  have hbm : B % M < M := Nat.mod_lt B hM
  have hu_mod : u % M = (r + M - B % M) % M := Nat.mod_mod _ M
  have hstep : (B + u) % M = (B % M + (r + M - B % M)) % M := by
    rw [Nat.add_mod B u M, hu_mod]
    have haux : (B % M + (r + M - B % M)) % M = (B % M + (r + M - B % M) % M) % M := by
      rw [Nat.add_mod (B % M), Nat.mod_mod]
    exact haux.symm
  have hsum : B % M + (r + M - B % M) = r + M := by omega
  rw [hstep, hsum, Nat.add_mod_right, Nat.mod_eq_of_lt hr]

/-- Core subcube selection lemma: given `t ∈ Q_n^d` with sorted flip-bits `e : Fin d ≃o flipBits t`
and any chosen indices `idx₁ < idx₂` in `Fin d`, setting `i = e idx₁` and `j = e idx₂` leaves
`idx₁`, `idx₂ - idx₁ - 1`, and `d - 1 - idx₂` free flip-bits in the three segments, enough to hit
any target residues modulo `(idx₁ + 1, idx₂ - idx₁, d - idx₂)`. -/
lemma exists_subcube_hitting_residues {n d : ℕ} {t : Fin n → Tri} (ht : t ∈ subcubes n d)
    (idx₁ idx₂ : Fin d) (hidx : idx₁ < idx₂)
    (r₀ r₁ r₂ : ℕ)
    (hr₀ : r₀ < idx₁.1 + 1)
    (hr₁ : r₁ < idx₂.1 - idx₁.1)
    (hr₂ : r₂ < d - idx₂.1) :
    let e := (flipBits t).orderIsoOfFin ((Finset.mem_filter.mp ht).2)
    let i := (e idx₁).1
    let j := (e idx₂).1
    ∃ s ∈ subcubes n 2, contains t s ∧ i < j ∧ flipBits s = {i, j} ∧
      segWeight0 s i % (idx₁.1 + 1) = r₀ ∧
      segWeight1 s i j % (idx₂.1 - idx₁.1) = r₁ ∧
      segWeight2 s j % (d - idx₂.1) = r₂ := by
  intro e i j
  have hij : i < j := (e.lt_iff_lt).mpr hidx
  have hM₀ : 0 < idx₁.1 + 1 := by omega
  have hM₁ : 0 < idx₂.1 - idx₁.1 := by have : idx₁.1 < idx₂.1 := hidx; omega
  have hM₂ : 0 < d - idx₂.1 := by have := idx₂.2; omega
  -- Base sums of fixed 1-bits of t in each of the three segments
  set B₀ := (Finset.univ.filter (fun p : Fin n => p < i ∧ t p = Tri.one)).card
  set B₁ := (Finset.univ.filter (fun p : Fin n => i < p ∧ p < j ∧ t p = Tri.one)).card
  set B₂ := (Finset.univ.filter (fun p : Fin n => j < p ∧ t p = Tri.one)).card
  rcases exists_shift_mod B₀ (idx₁.1 + 1) r₀ hM₀ hr₀ with ⟨u₀, hu₀_lt, hu₀_mod⟩
  rcases exists_shift_mod B₁ (idx₂.1 - idx₁.1) r₁ hM₁ hr₁ with ⟨u₁, hu₁_lt, hu₁_mod⟩
  rcases exists_shift_mod B₂ (d - idx₂.1) r₂ hM₂ hr₂ with ⟨u₂, hu₂_lt, hu₂_mod⟩
  -- Construct s by keeping i, j as *, setting u₀, u₁, u₂ free flip-bits in each segment to 1
  let s : Fin n → Tri := fun p =>
    if p = i ∨ p = j then Tri.star
    else if hp : p ∈ flipBits t then
      let q := (e.symm ⟨p, hp⟩).1
      if q < idx₁.1 then (if q < u₀ then Tri.one else Tri.zero)
      else if q < idx₂.1 then (if q - (idx₁.1 + 1) < u₁ then Tri.one else Tri.zero)
      else (if q - (idx₂.1 + 1) < u₂ then Tri.one else Tri.zero)
    else t p
  -- Helper: order characterization of e.symm relative to i = e idx₁ and j = e idx₂
  have hlt_i : ∀ (p : Fin n) (hp : p ∈ flipBits t), p < i ↔ (e.symm ⟨p, hp⟩).1 < idx₁.1 := by
    intro p hp
    have h1 : (⟨p, hp⟩ : flipBits t) < e idx₁ ↔ e.symm ⟨p, hp⟩ < idx₁ := by
      rw [← e.lt_iff_lt]; simp
    exact h1
  have hgt_i : ∀ (p : Fin n) (hp : p ∈ flipBits t), i < p ↔ idx₁.1 < (e.symm ⟨p, hp⟩).1 := by
    intro p hp
    have h1 : e idx₁ < (⟨p, hp⟩ : flipBits t) ↔ idx₁ < e.symm ⟨p, hp⟩ := by
      rw [← e.lt_iff_lt]; simp
    exact h1
  have hlt_j : ∀ (p : Fin n) (hp : p ∈ flipBits t), p < j ↔ (e.symm ⟨p, hp⟩).1 < idx₂.1 := by
    intro p hp
    have h1 : (⟨p, hp⟩ : flipBits t) < e idx₂ ↔ e.symm ⟨p, hp⟩ < idx₂ := by
      rw [← e.lt_iff_lt]; simp
    exact h1
  have hgt_j : ∀ (p : Fin n) (hp : p ∈ flipBits t), j < p ↔ idx₂.1 < (e.symm ⟨p, hp⟩).1 := by
    intro p hp
    have h1 : e idx₂ < (⟨p, hp⟩ : flipBits t) ↔ idx₂ < e.symm ⟨p, hp⟩ := by
      rw [← e.lt_iff_lt]; simp
    exact h1
  -- (1) flipBits s = {i, j}
  have hfl : flipBits s = {i, j} := by
    ext p
    simp only [flipBits, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton]
    by_cases hpij : p = i ∨ p = j
    · simp [s, hpij]
    · simp only [hpij, iff_false]
      dsimp [s]
      rw [if_neg hpij]
      split_ifs with hp _ _ _ _ _
      · simp
      · simp
      · simp
      · simp
      · simp
      · simp
      · intro hstar; exact hp (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hstar⟩)
  -- (2) s ∈ subcubes n 2
  have hs_mem : s ∈ subcubes n 2 := by
    simp only [subcubes, Finset.mem_filter, Finset.mem_univ, true_and, hfl,
      Finset.card_pair (ne_of_lt hij)]
  -- (3) contains t s
  have hcont : contains t s := by
    intro p hp
    have hnotfl : p ∉ flipBits t := fun h => hp (Finset.mem_filter.mp h).2
    have hpi : p ≠ i := fun h => hnotfl (h ▸ (e idx₁).2)
    have hpj : p ≠ j := fun h => hnotfl (h ▸ (e idx₂).2)
    simp [s, hpi, hpj, hnotfl]
  -- (4) segWeight0 s i = B₀ + u₀
  have hw0 : segWeight0 s i = B₀ + u₀ := by
    unfold segWeight0
    set Fixed0 := Finset.univ.filter (fun p : Fin n => p < i ∧ t p = Tri.one)
    set Added0 := (Finset.univ.filter (fun q : Fin d => q.1 < u₀)).image (fun q => (e q).1)
    have hdisj : Disjoint Fixed0 Added0 := by
      rw [Finset.disjoint_left]
      intro p hpF hpA
      rcases Finset.mem_image.mp hpA with ⟨q, _, rfl⟩
      have htstar : t (e q).1 = Tri.star := (Finset.mem_filter.mp (e q).2).2
      have htone : t (e q).1 = Tri.one := (Finset.mem_filter.mp hpF).2.2
      rw [htstar] at htone; cases htone
    have hunion : Finset.univ.filter (fun p : Fin n => p < i ∧ s p = Tri.one) = Fixed0 ∪ Added0 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fixed0, Added0,
        Finset.mem_image]
      constructor
      · rintro ⟨hpi, hsp⟩
        have hnotij : ¬ (p = i ∨ p = j) := by
          rintro (rfl | rfl)
          · exact lt_irrefl _ hpi
          · exact absurd (lt_trans hpi hij) (lt_irrefl _)
        by_cases hpfl : p ∈ flipBits t
        · right
          have hqlt : (e.symm ⟨p, hpfl⟩).1 < idx₁.1 := (hlt_i p hpfl).mp hpi
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_pos hpfl, if_pos hqlt] at hsp
          have hqu : (e.symm ⟨p, hpfl⟩).1 < u₀ := by
            by_contra hge; rw [if_neg hge] at hsp; cases hsp
          refine ⟨e.symm ⟨p, hpfl⟩, hqu, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hpfl⟩)
        · left
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_neg hpfl] at hsp
          exact ⟨hpi, hsp⟩
      · rintro (⟨hpi, htp⟩ | ⟨q, hqu, rfl⟩)
        · have hpfl : p ∉ flipBits t := fun h => by
            have := (Finset.mem_filter.mp h).2; rw [htp] at this; cases this
          have hnotij : ¬ (p = i ∨ p = j) := by
            rintro (rfl | rfl)
            · exact lt_irrefl _ hpi
            · exact absurd (lt_trans hpi hij) (lt_irrefl _)
          exact ⟨hpi, by simp [s, hnotij, hpfl, htp]⟩
        · have hqlt : q.1 < idx₁.1 := by omega
          have hpi : (e q).1 < i := (e.lt_iff_lt).mpr hqlt
          have hnotij : ¬ ((e q).1 = i ∨ (e q).1 = j) := by
            rintro (he | he)
            · exact lt_irrefl _ (he ▸ hpi)
            · exact absurd (lt_trans hpi hij) (he ▸ lt_irrefl _)
          refine ⟨hpi, ?_⟩
          dsimp [s]
          rw [if_neg hnotij, dif_pos (e q).2]
          simp [hqlt, hqu]
    have hAcard : Added0.card = u₀ := by
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => e.injective (Subtype.ext h))]
      have : (Finset.univ.filter (fun q : Fin d => q.1 < u₀)).card = (Finset.univ : Finset (Fin u₀)).card := by
        refine Finset.card_bij (fun q hq => (⟨q.1, (Finset.mem_filter.mp hq).2⟩ : Fin u₀))
          (fun _ _ => Finset.mem_univ _)
          (fun q₁ _ q₂ _ h => by
            have hv : q₁.1 = q₂.1 := congrArg (Fin.val : Fin u₀ → ℕ) h
            exact Fin.ext hv)
          (fun x _ => ⟨⟨x.1, by have := x.2; have := idx₁.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩, Fin.ext rfl⟩)
      simpa using this
    rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard]
  -- (5) segWeight1 s i j = B₁ + u₁
  have hw1 : segWeight1 s i j = B₁ + u₁ := by
    unfold segWeight1
    set Fixed1 := Finset.univ.filter (fun p : Fin n => i < p ∧ p < j ∧ t p = Tri.one)
    set Added1 := (Finset.univ.filter (fun q : Fin d =>
      idx₁.1 < q.1 ∧ q.1 < idx₂.1 ∧ q.1 - (idx₁.1 + 1) < u₁)).image (fun q => (e q).1)
    have hdisj : Disjoint Fixed1 Added1 := by
      rw [Finset.disjoint_left]
      intro p hpF hpA
      rcases Finset.mem_image.mp hpA with ⟨q, _, rfl⟩
      have htstar : t (e q).1 = Tri.star := (Finset.mem_filter.mp (e q).2).2
      have htone : t (e q).1 = Tri.one := (Finset.mem_filter.mp hpF).2.2.2
      rw [htstar] at htone; cases htone
    have hunion : Finset.univ.filter (fun p : Fin n => i < p ∧ p < j ∧ s p = Tri.one) =
        Fixed1 ∪ Added1 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fixed1, Added1,
        Finset.mem_image]
      constructor
      · rintro ⟨hip, hpj, hsp⟩
        have hnotij : ¬ (p = i ∨ p = j) := by
          rintro (rfl | rfl)
          · exact lt_irrefl _ hip
          · exact lt_irrefl _ hpj
        by_cases hpfl : p ∈ flipBits t
        · right
          have hqgt : idx₁.1 < (e.symm ⟨p, hpfl⟩).1 := (hgt_i p hpfl).mp hip
          have hqlt : (e.symm ⟨p, hpfl⟩).1 < idx₂.1 := (hlt_j p hpfl).mp hpj
          have hnotlt : ¬ (e.symm ⟨p, hpfl⟩).1 < idx₁.1 := by omega
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_pos hpfl, if_neg hnotlt, if_pos hqlt] at hsp
          have hqu : (e.symm ⟨p, hpfl⟩).1 - (idx₁.1 + 1) < u₁ := by
            by_contra hge; rw [if_neg hge] at hsp; cases hsp
          refine ⟨e.symm ⟨p, hpfl⟩, ⟨hqgt, hqlt, hqu⟩, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hpfl⟩)
        · left
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_neg hpfl] at hsp
          exact ⟨hip, hpj, hsp⟩
      · rintro (⟨hip, hpj, htp⟩ | ⟨q, ⟨hqgt, hqlt, hqu⟩, rfl⟩)
        · have hpfl : p ∉ flipBits t := fun h => by
            have := (Finset.mem_filter.mp h).2; rw [htp] at this; cases this
          have hnotij : ¬ (p = i ∨ p = j) := by
            rintro (rfl | rfl)
            · exact lt_irrefl _ hip
            · exact lt_irrefl _ hpj
          exact ⟨hip, hpj, by simp [s, hnotij, hpfl, htp]⟩
        · have hip : i < (e q).1 := (e.lt_iff_lt).mpr hqgt
          have hpj : (e q).1 < j := (e.lt_iff_lt).mpr hqlt
          have hnotij : ¬ ((e q).1 = i ∨ (e q).1 = j) := by
            rintro (he | he)
            · exact lt_irrefl _ (he ▸ hip)
            · exact lt_irrefl _ (he ▸ hpj)
          have hnotlt : ¬ q.1 < idx₁.1 := by omega
          refine ⟨hip, hpj, ?_⟩
          dsimp [s]
          rw [if_neg hnotij, dif_pos (e q).2]
          simp [hnotlt, hqlt, hqu]
    have hAcard : Added1.card = u₁ := by
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => e.injective (Subtype.ext h))]
      have : (Finset.univ.filter (fun q : Fin d =>
          idx₁.1 < q.1 ∧ q.1 < idx₂.1 ∧ q.1 - (idx₁.1 + 1) < u₁)).card =
          (Finset.univ : Finset (Fin u₁)).card := by
        refine Finset.card_bij
          (fun q hq => (⟨q.1 - (idx₁.1 + 1), (Finset.mem_filter.mp hq).2.2.2⟩ : Fin u₁))
          (fun _ _ => Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ h => by
            have h1 := (Finset.mem_filter.mp hq₁).2.1
            have h2 := (Finset.mem_filter.mp hq₂).2.1
            have hv : q₁.1 - (idx₁.1 + 1) = q₂.1 - (idx₁.1 + 1) := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun x _ => ⟨⟨idx₁.1 + 1 + x.1, by have := x.2; have := idx₂.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
              by dsimp; have := x.2; omega, by dsimp; have := x.2; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      simpa using this
    rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard]
  -- (6) segWeight2 s j = B₂ + u₂
  have hw2 : segWeight2 s j = B₂ + u₂ := by
    unfold segWeight2
    set Fixed2 := Finset.univ.filter (fun p : Fin n => j < p ∧ t p = Tri.one)
    set Added2 := (Finset.univ.filter (fun q : Fin d =>
      idx₂.1 < q.1 ∧ q.1 - (idx₂.1 + 1) < u₂)).image (fun q => (e q).1)
    have hdisj : Disjoint Fixed2 Added2 := by
      rw [Finset.disjoint_left]
      intro p hpF hpA
      rcases Finset.mem_image.mp hpA with ⟨q, _, rfl⟩
      have htstar : t (e q).1 = Tri.star := (Finset.mem_filter.mp (e q).2).2
      have htone : t (e q).1 = Tri.one := (Finset.mem_filter.mp hpF).2.2
      rw [htstar] at htone; cases htone
    have hunion : Finset.univ.filter (fun p : Fin n => j < p ∧ s p = Tri.one) = Fixed2 ∪ Added2 := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union, Fixed2, Added2,
        Finset.mem_image]
      constructor
      · rintro ⟨hjp, hsp⟩
        have hnotij : ¬ (p = i ∨ p = j) := by
          rintro (rfl | rfl)
          · exact absurd (lt_trans hij hjp) (lt_irrefl _)
          · exact lt_irrefl _ hjp
        by_cases hpfl : p ∈ flipBits t
        · right
          have hqgt : idx₂.1 < (e.symm ⟨p, hpfl⟩).1 := (hgt_j p hpfl).mp hjp
          have hnotlt1 : ¬ (e.symm ⟨p, hpfl⟩).1 < idx₁.1 := by have : idx₁.1 < idx₂.1 := hidx; omega
          have hnotlt2 : ¬ (e.symm ⟨p, hpfl⟩).1 < idx₂.1 := by omega
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_pos hpfl, if_neg hnotlt1, if_neg hnotlt2] at hsp
          have hqu : (e.symm ⟨p, hpfl⟩).1 - (idx₂.1 + 1) < u₂ := by
            by_contra hge; rw [if_neg hge] at hsp; cases hsp
          refine ⟨e.symm ⟨p, hpfl⟩, ⟨hqgt, hqu⟩, ?_⟩
          exact congrArg Subtype.val (e.apply_symm_apply ⟨p, hpfl⟩)
        · left
          dsimp [s] at hsp
          rw [if_neg hnotij, dif_neg hpfl] at hsp
          exact ⟨hjp, hsp⟩
      · rintro (⟨hjp, htp⟩ | ⟨q, ⟨hqgt, hqu⟩, rfl⟩)
        · have hpfl : p ∉ flipBits t := fun h => by
            have := (Finset.mem_filter.mp h).2; rw [htp] at this; cases this
          have hnotij : ¬ (p = i ∨ p = j) := by
            rintro (rfl | rfl)
            · exact absurd (lt_trans hij hjp) (lt_irrefl _)
            · exact lt_irrefl _ hjp
          exact ⟨hjp, by simp [s, hnotij, hpfl, htp]⟩
        · have hjp : j < (e q).1 := (e.lt_iff_lt).mpr hqgt
          have hnotij : ¬ ((e q).1 = i ∨ (e q).1 = j) := by
            rintro (he | he)
            · exact absurd (lt_trans hij hjp) (he ▸ lt_irrefl _)
            · exact lt_irrefl _ (he ▸ hjp)
          have hnotlt1 : ¬ q.1 < idx₁.1 := by have : idx₁.1 < idx₂.1 := hidx; omega
          have hnotlt2 : ¬ q.1 < idx₂.1 := by omega
          refine ⟨hjp, ?_⟩
          dsimp [s]
          rw [if_neg hnotij, dif_pos (e q).2]
          simp [hnotlt1, hnotlt2, hqu]
    have hAcard : Added2.card = u₂ := by
      rw [Finset.card_image_of_injective _ (fun q₁ q₂ h => e.injective (Subtype.ext h))]
      have : (Finset.univ.filter (fun q : Fin d =>
          idx₂.1 < q.1 ∧ q.1 - (idx₂.1 + 1) < u₂)).card =
          (Finset.univ : Finset (Fin u₂)).card := by
        refine Finset.card_bij
          (fun q hq => (⟨q.1 - (idx₂.1 + 1), (Finset.mem_filter.mp hq).2.2⟩ : Fin u₂))
          (fun _ _ => Finset.mem_univ _)
          (fun q₁ hq₁ q₂ hq₂ h => by
            have h1 := (Finset.mem_filter.mp hq₁).2.1
            have h2 := (Finset.mem_filter.mp hq₂).2.1
            have hv : q₁.1 - (idx₂.1 + 1) = q₂.1 - (idx₂.1 + 1) := congrArg Fin.val h
            exact Fin.ext (by omega))
          (fun x _ => ⟨⟨idx₂.1 + 1 + x.1, by have := x.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega,
              by dsimp; have := x.2; omega⟩,
            Fin.ext (by dsimp; omega)⟩)
      simpa using this
    rw [hunion, Finset.card_union_of_disjoint hdisj, hAcard]
  exact ⟨s, hs_mem, hcont, hij, hfl, by rw [hw0, hu₀_mod], by rw [hw1, hu₁_mod], by rw [hw2, hu₂_mod]⟩

lemma twoIntervalSet_subset (n d : ℕ) (hd : 3 ≤ d) :
    twoIntervalSet n d hd ⊆ subcubes n 2 :=
  @Finset.filter_subset _ _ (Classical.decPred _) _

/-- **Theorem 3.1 (`Q_n^d`-Freeness):** `twoIntervalSet n d hd` is `Q_n^d`-free for all `n` and `d ≥ 3`. -/
theorem twoIntervalSet_free (n d : ℕ) (hd : 3 ≤ d) :
    IsSubcubeFree n 2 d (twoIntervalSet n d hd) := by
  refine ⟨twoIntervalSet_subset n d hd, fun t ht => ?_⟩
  let e := (flipBits t).orderIsoOfFin ((Finset.mem_filter.mp ht).2)
  have hTa : paramA d < paramT d := by unfold paramA paramT; omega
  have hTd : paramT d ≤ d := by unfold paramT; omega
  have hApos := paramA_pos hd
  have hBpos := paramB_pos hd
  have hCpos := paramC_pos hd
  have hsum := param_sum hd
  let idxT : Fin d := ⟨paramT d - 1, by omega⟩
  by_cases hleft : (e idxT).1.1 < n / 2
  · -- Left-half case: at least T flip-bits lie in [0, n/2); pick a-th and T-th flip-bits
    let idx₁ : Fin d := ⟨paramA d - 1, by omega⟩
    let idx₂ : Fin d := idxT
    have hidx : idx₁ < idx₂ := by show paramA d - 1 < paramT d - 1; omega
    have hm0 : idx₁.1 + 1 = paramA d := by dsimp [idx₁]; omega
    have hm1 : idx₂.1 - idx₁.1 = paramB d := by dsimp [idx₁, idx₂, idxT]; unfold paramB; omega
    have hm2 : d - idx₂.1 = paramC d := by dsimp [idx₂, idxT]; unfold paramC; omega
    let i := (e idx₁).1
    let j := (e idx₂).1
    rcases exists_subcube_hitting_residues ht idx₁ idx₂ hidx
      (minRes i.1 (paramA d) hApos)
      (minRes (j.1 - i.1 - 1) (paramB d) hBpos)
      (minRes (n - 1 - j.1) (paramC d) hCpos)
      (by rw [hm0]; exact minRes_lt _ _ hApos)
      (by rw [hm1]; exact minRes_lt _ _ hBpos)
      (by rw [hm2]; exact minRes_lt _ _ hCpos) with
      ⟨s, hs, hcont, hij, hfl, hw0, hw1, hw2⟩
    refine ⟨s, hs, hcont, ?_⟩
    simp only [twoIntervalSet, Finset.mem_filter, not_and, not_not]
    intro _
    exact ⟨i, j, hij, hfl, Or.inl ⟨hleft, by rw [hm0] at hw0; exact hw0,
      by rw [hm1] at hw1; exact hw1, by rw [hm2] at hw2; exact hw2⟩⟩
  · -- Right-half case: in both parities, paramT d - 1 ≤ paramC d - 1, so (e ⟨paramC d - 1, _⟩) ≥ (e idxT) ≥ n/2!
    have hTC : paramT d - 1 ≤ paramC d - 1 := by unfold paramC paramT; omega
    let idx₁ : Fin d := ⟨paramC d - 1, by unfold paramC paramT; omega⟩
    let idx₂ : Fin d := ⟨paramC d + paramB d - 1, by omega⟩
    have hidx : idx₁ < idx₂ := by show paramC d - 1 < paramC d + paramB d - 1; omega
    have hright : n / 2 ≤ (e idx₁).1.1 := by
      have hle : idxT ≤ idx₁ := hTC
      have hele : (e idxT).1 ≤ (e idx₁).1 := (e.le_iff_le).mpr hle
      have : (e idxT).1.1 ≤ (e idx₁).1.1 := hele
      omega
    have hm0 : idx₁.1 + 1 = paramC d := by dsimp [idx₁]; omega
    have hm1 : idx₂.1 - idx₁.1 = paramB d := by dsimp [idx₁, idx₂]; omega
    have hm2 : d - idx₂.1 = paramA d := by dsimp [idx₂]; omega
    let i := (e idx₁).1
    let j := (e idx₂).1
    rcases exists_subcube_hitting_residues ht idx₁ idx₂ hidx
      (minRes i.1 (paramC d) hCpos)
      (minRes (j.1 - i.1 - 1) (paramB d) hBpos)
      (minRes (n - 1 - j.1) (paramA d) hApos)
      (by rw [hm0]; exact minRes_lt _ _ hCpos)
      (by rw [hm1]; exact minRes_lt _ _ hBpos)
      (by rw [hm2]; exact minRes_lt _ _ hApos) with
      ⟨s, hs, hcont, hij, hfl, hw0, hw1, hw2⟩
    refine ⟨s, hs, hcont, ?_⟩
    simp only [twoIntervalSet, Finset.mem_filter, not_and, not_not]
    intro _
    exact ⟨i, j, hij, hfl, Or.inr ⟨hright, by rw [hm0] at hw0; exact hw0,
      by rw [hm1] at hw1; exact hw1, by rw [hm2] at hw2; exact hw2⟩⟩

/-- Fiber cardinality bound for a fixed ordered pair `i < j` and any moduli `(M₀, M₁, M₂)`:
the number of `2`-subcubes with `flipBits s = {i, j}` hitting `(r₀, r₁, r₂)` mod `(M₀, M₁, M₂)`
is bounded by `weightResCount i M₀ r₀ * weightResCount (j - i - 1) M₁ r₁ * weightResCount (n - 1 - j) M₂ r₂`. -/
lemma fiber_card_le_prod {n : ℕ} (i j : Fin n) (hij : i < j)
    (M₀ M₁ M₂ r₀ r₁ r₂ : ℕ) :
    ((subcubes n 2).filter (fun s =>
      flipBits s = {i, j} ∧
      segWeight0 s i % M₀ = r₀ ∧
      segWeight1 s i j % M₁ = r₁ ∧
      segWeight2 s j % M₂ = r₂)).card ≤
    weightResCount i.1 M₀ r₀ *
      weightResCount (j.1 - i.1 - 1) M₁ r₁ *
      weightResCount (n - 1 - j.1) M₂ r₂ := by
  set L₀ := i.1
  set L₁ := j.1 - i.1 - 1
  set L₂ := n - 1 - j.1
  set R₀ := (Finset.univ : Finset (Fin L₀ → Bool)).filter (fun x => bitWeight x % M₀ = r₀)
  set R₁ := (Finset.univ : Finset (Fin L₁ → Bool)).filter (fun x => bitWeight x % M₁ = r₁)
  set R₂ := (Finset.univ : Finset (Fin L₂ → Bool)).filter (fun x => bitWeight x % M₂ = r₂)
  have hprod_card : ((R₀ ×ˢ R₁) ×ˢ R₂).card =
      weightResCount L₀ M₀ r₀ * weightResCount L₁ M₁ r₁ * weightResCount L₂ M₂ r₂ := by
    simp [Finset.card_product, R₀, R₁, R₂, weightResCount]
  rw [← hprod_card]
  -- Embed each s into (R₀ × R₁) × R₂ by reading the three non-flip-bit segments
  let emb : (Fin n → Tri) → ((Fin L₀ → Bool) × (Fin L₁ → Bool)) × (Fin L₂ → Bool) :=
    fun s =>
      ((fun x : Fin L₀ => decide (s ⟨x.1, by have := x.2; have := i.2; omega⟩ = Tri.one),
        fun y : Fin L₁ => decide (s ⟨i.1 + 1 + y.1, by have := y.2; have := j.2; omega⟩ = Tri.one)),
       fun z : Fin L₂ => decide (s ⟨j.1 + 1 + z.1, by have := z.2; omega⟩ = Tri.one))
  refine Finset.card_le_card_of_injOn emb ?_ ?_
  · intro s hs
    simp only [Finset.mem_coe, Finset.mem_filter] at hs
    rcases hs with ⟨_, hfl, hw0, hw1, hw2⟩
    simp only [Finset.mem_coe, Finset.mem_product, R₀, R₁, R₂, Finset.mem_filter, Finset.mem_univ, true_and, emb]
    have hbw0 : bitWeight (fun x : Fin L₀ =>
        decide (s ⟨x.1, by have := x.2; have := i.2; omega⟩ = Tri.one)) = segWeight0 s i := by
      unfold bitWeight segWeight0
      refine Finset.card_bij
        (fun x _ => ⟨x.1, by have := x.2; have := i.2; omega⟩)
        (fun x hx => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hx ⊢
          exact ⟨x.2, hx⟩)
        (fun x₁ _ x₂ _ h => Fin.ext (congrArg (Fin.val : Fin n → ℕ) h))
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          exact ⟨⟨p.1, hp.1⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [hp.2]⟩, Fin.ext rfl⟩)
    have hbw1 : bitWeight (fun y : Fin L₁ =>
        decide (s ⟨i.1 + 1 + y.1, by have := y.2; have := j.2; omega⟩ = Tri.one)) = segWeight1 s i j := by
      unfold bitWeight segWeight1
      refine Finset.card_bij
        (fun y _ => ⟨i.1 + 1 + y.1, by have := y.2; have := j.2; omega⟩)
        (fun y hy => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hy ⊢
          exact ⟨by show i.1 < i.1 + 1 + y.1; omega,
                 by show i.1 + 1 + y.1 < j.1; have := y.2; omega, hy⟩)
        (fun y₁ _ y₂ _ h => Fin.ext (by have := congrArg Fin.val h; dsimp at this; omega))
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp1 : i.1 < p.1 := hp.1
          have hp2 : p.1 < j.1 := hp.2.1
          refine ⟨⟨p.1 - (i.1 + 1), by omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          have heq : (⟨i.1 + 1 + (p.1 - (i.1 + 1)), by omega⟩ : Fin n) = p := Fin.ext (by dsimp; omega)
          simp [heq, hp.2.2])
    have hbw2 : bitWeight (fun z : Fin L₂ =>
        decide (s ⟨j.1 + 1 + z.1, by have := z.2; omega⟩ = Tri.one)) = segWeight2 s j := by
      unfold bitWeight segWeight2
      refine Finset.card_bij
        (fun z _ => ⟨j.1 + 1 + z.1, by have := z.2; omega⟩)
        (fun z hz => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq] at hz ⊢
          exact ⟨by show j.1 < j.1 + 1 + z.1; omega, hz⟩)
        (fun z₁ _ z₂ _ h => Fin.ext (by have := congrArg (Fin.val : Fin n → ℕ) h; dsimp at this; omega))
        (fun p hp => by
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
          have hp1 : j.1 < p.1 := hp.1
          refine ⟨⟨p.1 - (j.1 + 1), by have := p.2; omega⟩,
            Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, Fin.ext (by dsimp; omega)⟩
          have heq : (⟨j.1 + 1 + (p.1 - (j.1 + 1)), by have := p.2; omega⟩ : Fin n) = p :=
            Fin.ext (by dsimp; omega)
          simp [heq, hp.2])
    exact ⟨⟨by rw [hbw0, hw0], by rw [hbw1, hw1]⟩, by rw [hbw2, hw2]⟩
  · intro s₁ hs₁ s₂ hs₂ heq
    have hfl1 : flipBits s₁ = {i, j} := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₁)).2.1
    have hfl2 : flipBits s₂ = {i, j} := (Finset.mem_filter.mp (Finset.mem_coe.mp hs₂)).2.1
    have h0 := congrArg (fun p => p.1.1) heq
    have h1 := congrArg (fun p => p.1.2) heq
    have h2 := congrArg (fun p => p.2) heq
    funext p
    by_cases hpi : p = i
    · subst hpi
      have hmem1 : p ∈ flipBits s₁ := hfl1.symm ▸ Finset.mem_insert_self p {j}
      have hmem2 : p ∈ flipBits s₂ := hfl2.symm ▸ Finset.mem_insert_self p {j}
      have hs1 : s₁ p = Tri.star := by rw [flipBits] at hmem1; exact (Finset.mem_filter.mp hmem1).2
      have hs2 : s₂ p = Tri.star := by rw [flipBits] at hmem2; exact (Finset.mem_filter.mp hmem2).2
      rw [hs1, hs2]
    · by_cases hpj : p = j
      · subst hpj
        have hmem1 : p ∈ flipBits s₁ := hfl1.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
        have hmem2 : p ∈ flipBits s₂ := hfl2.symm ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self p)
        have hs1 : s₁ p = Tri.star := by rw [flipBits] at hmem1; exact (Finset.mem_filter.mp hmem1).2
        have hs2 : s₂ p = Tri.star := by rw [flipBits] at hmem2; exact (Finset.mem_filter.mp hmem2).2
        rw [hs1, hs2]
      · have hn1 : s₁ p ≠ Tri.star := fun h => by
          have : p ∈ ({i, j} : Finset (Fin n)) := hfl1 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          simp [hpi, hpj] at this
        have hn2 : s₂ p ≠ Tri.star := fun h => by
          have : p ∈ ({i, j} : Finset (Fin n)) := hfl2 ▸ Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩
          simp [hpi, hpj] at this
        have hdec : decide (s₁ p = Tri.one) = decide (s₂ p = Tri.one) := by
          have hpi' : p.1 ≠ i.1 := fun e => hpi (Fin.ext e)
          have hpj' : p.1 ≠ j.1 := fun e => hpj (Fin.ext e)
          by_cases hlt1 : p.1 < i.1
          · exact congrFun h0 ⟨p.1, hlt1⟩
          · by_cases hlt2 : p.1 < j.1
            · have hb := congrFun h1 ⟨p.1 - (i.1 + 1), by omega⟩
              have hp_eq : (⟨i.1 + 1 + (p.1 - (i.1 + 1)), by have := j.2; omega⟩ : Fin n) = p :=
                Fin.ext (by dsimp; omega)
              simpa [emb, hp_eq] using hb
            · have hb := congrFun h2 ⟨p.1 - (j.1 + 1), by have := p.2; omega⟩
              have hp_eq : (⟨j.1 + 1 + (p.1 - (j.1 + 1)), by have := p.2; omega⟩ : Fin n) = p :=
                Fin.ext (by dsimp; omega)
              simpa [emb, hp_eq] using hb
        cases h₁ : s₁ p <;> cases h₂ : s₂ p <;> simp_all

/-- Exact finite-`n` pair-count inequality: `2 · (C(⌊n/2⌋, 2) + C(⌈n/2⌉, 2)) ≤ C(n, 2)`. -/
lemma two_mul_choose_half_le (n : ℕ) :
    2 * (Nat.choose (n / 2) 2 + Nat.choose (n - n / 2) 2) ≤ Nat.choose n 2 := by
  simp only [Nat.choose_two_right]
  have he1 : 2 ∣ (n / 2) * (n / 2 - 1) := (Nat.even_mul_pred_self (n / 2)).two_dvd
  have he2 : 2 ∣ (n - n / 2) * (n - n / 2 - 1) := (Nat.even_mul_pred_self (n - n / 2)).two_dvd
  have he3 : 2 ∣ n * (n - 1) := (Nat.even_mul_pred_self n).two_dvd
  rcases he1 with ⟨q₁, hq₁⟩
  rcases he2 with ⟨q₂, hq₂⟩
  rcases he3 with ⟨q₃, hq₃⟩
  have h1 : (n / 2) * (n / 2 - 1) / 2 = q₁ := by omega
  have h2 : (n - n / 2) * (n - n / 2 - 1) / 2 = q₂ := by omega
  have h3 : n * (n - 1) / 2 = q₃ := by omega
  rw [h1, h2, h3]
  -- Now prove 4 * (q₁ + q₂) ≤ 2 * q₃, i.e., 2 * (h*(h-1) + (n-h)*(n-h-1)) ≤ n*(n-1)
  have hkey : 2 * ((n / 2) * (n / 2 - 1) + (n - n / 2) * (n - n / 2 - 1)) ≤ n * (n - 1) := by
    set r := n / 2
    rcases Nat.even_or_odd n with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hr : r = k := by omega
      have hsub : n - r = k := by omega
      rw [hsub, hr, hk]
      cases k with
      | zero => simp
      | succ m =>
        have h1' : m + 1 + (m + 1) - 1 = 2 * m + 1 := by omega
        rw [Nat.add_sub_cancel, h1']
        nlinarith
    · have hr : r = k := by omega
      have hsub : n - r = k + 1 := by omega
      rw [hsub, hr, hk]
      cases k with
      | zero => simp
      | succ m =>
        simp only [Nat.add_sub_cancel]
        nlinarith
  omega

/-- Cardinality of ordered pairs `(i, j) ∈ Fin m × Fin m` with `i < j` is `C(m, 2)`. -/
lemma card_ordered_pairs (m : ℕ) :
    ((Finset.univ : Finset (Fin m × Fin m)).filter (fun p => p.1 < p.2)).card = Nat.choose m 2 := by
  have h := Finset.card_powersetCard 2 (Finset.univ : Finset (Fin m))
  rw [Finset.card_univ, Fintype.card_fin] at h
  rw [← h]
  refine Finset.card_bij (fun p _ => ({p.1, p.2} : Finset (Fin m))) ?_ ?_ ?_
  · intro p hp
    have hlt : p.1 < p.2 := (Finset.mem_filter.mp hp).2
    exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, Finset.card_pair (ne_of_lt hlt)⟩
  · intro p₁ hp₁ p₂ hp₂ heq
    have h1 : p₁.1 < p₁.2 := (Finset.mem_filter.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := (Finset.mem_filter.mp hp₂).2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) := heq ▸ Finset.mem_insert_self _ _
    have hm2 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin m)) :=
      heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    have hn1 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin m)) := heq.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2 hn1
    rcases hm1 with h11 | h12 <;> rcases hm2 with h21 | h22
    · exact absurd (h11.trans h21.symm) (ne_of_lt h1)
    · exact Prod.ext h11 h22
    · exact absurd (lt_trans (h12 ▸ h2) (h21 ▸ h1)) (lt_irrefl _)
    · exact absurd (h12.trans h22.symm) (ne_of_lt h1)
  · intro A hA
    have hcard : A.card = 2 := (Finset.mem_powersetCard.mp hA).2
    rcases Finset.card_eq_two.mp hcard with ⟨x, y, hxy, rfl⟩
    rcases lt_or_gt_of_ne hxy with hlt | hgt
    · exact ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt⟩, rfl⟩
    · exact ⟨(y, x), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hgt⟩, Finset.pair_comm y x⟩

/-- **Theorem 3.2 (Exact Finite-`n` Forbidden-Count & Density Bound):**
For every `n ≥ 2` and `d ≥ 3`,
`2 · a · b · c · |Q_n^2 \ S_{n, d}| ≤ |Q_n^2|`,
and consequently `1 - 1 / (2 a b c) ≤ |S_{n, d}| / |Q_n^2| ≤ exDensity 2 d n`. -/
theorem twoIntervalSet_forbidden_bound (n d : ℕ) (hd : 3 ≤ d) :
    2 * paramA d * paramB d * paramC d *
      ((subcubes n 2).card - (twoIntervalSet n d hd).card) ≤ (subcubes n 2).card := by
  have hApos := paramA_pos hd
  have hBpos := paramB_pos hd
  have hCpos := paramC_pos hd
  set F := @Finset.filter _ (isForbidden n d hd) (Classical.decPred _) (subcubes n 2)
  have hF_mem : ∀ s, s ∈ F ↔ s ∈ subcubes n 2 ∧ isForbidden n d hd s := fun s => by
    simp only [F, Finset.mem_filter]
  have hS_mem : ∀ s, s ∈ twoIntervalSet n d hd ↔ s ∈ subcubes n 2 ∧ ¬ isForbidden n d hd s := fun s => by
    simp only [twoIntervalSet, Finset.mem_filter]
  have hcomp : (subcubes n 2).card - (twoIntervalSet n d hd).card = F.card := by
    have hsum : (twoIntervalSet n d hd).card + F.card = (subcubes n 2).card := by
      have hd_disj : Disjoint (twoIntervalSet n d hd) F := by
        rw [Finset.disjoint_left]
        intro s hs1 hs2
        exact (hS_mem s).mp hs1 |>.2 ((hF_mem s).mp hs2).2
      rw [← Finset.card_union_of_disjoint hd_disj]
      congr 1; ext s
      simp only [Finset.mem_union, hS_mem, hF_mem]
      tauto
    omega
  rw [hcomp]
  -- Partition F by the pair (i, j) of flip-bits in LeftPairs ∪ RightPairs
  set LeftPairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ p.2.1 < n / 2)
  set RightPairs := (Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2 ∧ n / 2 ≤ p.1.1)
  have hLR_disj : Disjoint LeftPairs RightPairs := by
    rw [Finset.disjoint_left]
    intro p hpL hpR
    have h1 := (Finset.mem_filter.mp hpL).2
    have h2 := (Finset.mem_filter.mp hpR).2
    have hlt : p.1.1 < p.2.1 := h1.1
    omega
  have hF_sub : F ⊆ (LeftPairs ∪ RightPairs).biUnion (fun p => F.filter (fun s => flipBits s = {p.1, p.2})) := by
    intro s hs
    have hforb : isForbidden n d hd s := ((hF_mem s).mp hs).2
    rcases hforb with ⟨i, j, hij, hfl, hleft | hright⟩
    · refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_union_left _ ?_,
        Finset.mem_filter.mpr ⟨hs, hfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hleft.1⟩
    · refine Finset.mem_biUnion.mpr ⟨(i, j), Finset.mem_union_right _ ?_,
        Finset.mem_filter.mpr ⟨hs, hfl⟩⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hright.1⟩
  have hF_le : F.card ≤ ∑ p ∈ LeftPairs ∪ RightPairs, (F.filter (fun s => flipBits s = {p.1, p.2})).card :=
    (Finset.card_le_card hF_sub).trans Finset.card_biUnion_le
  -- Bound each fiber by 2^(n-2) / (a * b * c)
  have hfib_le : ∀ p ∈ LeftPairs ∪ RightPairs,
      paramA d * paramB d * paramC d * (F.filter (fun s => flipBits s = {p.1, p.2})).card ≤ 2 ^ (n - 2) := by
    intro ⟨i, j⟩ hp
    rcases Finset.mem_union.mp hp with hpL | hpR
    · have hij : i < j := (Finset.mem_filter.mp hpL).2.1
      have hjh : j.1 < n / 2 := (Finset.mem_filter.mp hpL).2.2
      have hsub : F.filter (fun s => flipBits s = {i, j}) ⊆
          (subcubes n 2).filter (fun s =>
            flipBits s = {i, j} ∧
            segWeight0 s i % paramA d = minRes i.1 (paramA d) hApos ∧
            segWeight1 s i j % paramB d = minRes (j.1 - i.1 - 1) (paramB d) hBpos ∧
            segWeight2 s j % paramC d = minRes (n - 1 - j.1) (paramC d) hCpos) := by
        intro s hs
        have hsF := (Finset.mem_filter.mp hs).1
        have hfl := (Finset.mem_filter.mp hs).2
        have hs2 : s ∈ subcubes n 2 := ((hF_mem s).mp hsF).1
        rcases ((hF_mem s).mp hsF).2 with ⟨i', j', hi'j', hfl', hcase⟩
        have hpair : i' = i ∧ j' = j := by
          have heq : ({i', j'} : Finset (Fin n)) = {i, j} := hfl'.symm.trans hfl
          have hm1 : i' ∈ ({i, j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have hm2 : j' ∈ ({i, j} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · exact absurd rfl (ne_of_lt hi'j')
          · exact ⟨rfl, rfl⟩
          · exact absurd (lt_trans hij hi'j') (lt_irrefl _)
          · exact absurd rfl (ne_of_lt hi'j')
        rcases hpair with ⟨rfl, rfl⟩
        rcases hcase with hL | hR
        · exact Finset.mem_filter.mpr ⟨hs2, hfl, hL.2.1, hL.2.2.1, hL.2.2.2⟩
        · have : i'.1 < j'.1 := hij; omega
      have hc := (Finset.card_le_card hsub).trans (fiber_card_le_prod i j hij _ _ _ _ _ _)
      have h0 := mul_weightResCount_minRes_le i.1 (paramA d) hApos
      have h1 := mul_weightResCount_minRes_le (j.1 - i.1 - 1) (paramB d) hBpos
      have h2 := mul_weightResCount_minRes_le (n - 1 - j.1) (paramC d) hCpos
      have hlen : i.1 + (j.1 - i.1 - 1) + (n - 1 - j.1) = n - 2 := by
        have : i.1 < j.1 := hij; have := j.2; omega
      calc
        paramA d * paramB d * paramC d * (F.filter (fun s => flipBits s = {i, j})).card
            ≤ paramA d * paramB d * paramC d *
                (weightResCount i.1 (paramA d) (minRes i.1 (paramA d) hApos) *
                 weightResCount (j.1 - i.1 - 1) (paramB d) (minRes (j.1 - i.1 - 1) (paramB d) hBpos) *
                 weightResCount (n - 1 - j.1) (paramC d) (minRes (n - 1 - j.1) (paramC d) hCpos)) :=
              Nat.mul_le_mul_left _ hc
        _ = (paramA d * weightResCount i.1 (paramA d) (minRes i.1 (paramA d) hApos)) *
            (paramB d * weightResCount (j.1 - i.1 - 1) (paramB d) (minRes (j.1 - i.1 - 1) (paramB d) hBpos)) *
            (paramC d * weightResCount (n - 1 - j.1) (paramC d) (minRes (n - 1 - j.1) (paramC d) hCpos)) := by
              ring
        _ ≤ 2 ^ i.1 * 2 ^ (j.1 - i.1 - 1) * 2 ^ (n - 1 - j.1) :=
              Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
        _ = 2 ^ (i.1 + (j.1 - i.1 - 1) + (n - 1 - j.1)) := by rw [pow_add, pow_add]
        _ = 2 ^ (n - 2) := by rw [hlen]
    · have hij : i < j := (Finset.mem_filter.mp hpR).2.1
      have hhi : n / 2 ≤ i.1 := (Finset.mem_filter.mp hpR).2.2
      have hsub : F.filter (fun s => flipBits s = {i, j}) ⊆
          (subcubes n 2).filter (fun s =>
            flipBits s = {i, j} ∧
            segWeight0 s i % paramC d = minRes i.1 (paramC d) hCpos ∧
            segWeight1 s i j % paramB d = minRes (j.1 - i.1 - 1) (paramB d) hBpos ∧
            segWeight2 s j % paramA d = minRes (n - 1 - j.1) (paramA d) hApos) := by
        intro s hs
        have hsF := (Finset.mem_filter.mp hs).1
        have hfl := (Finset.mem_filter.mp hs).2
        have hs2 : s ∈ subcubes n 2 := ((hF_mem s).mp hsF).1
        rcases ((hF_mem s).mp hsF).2 with ⟨i', j', hi'j', hfl', hcase⟩
        have hpair : i' = i ∧ j' = j := by
          have heq : ({i', j'} : Finset (Fin n)) = {i, j} := hfl'.symm.trans hfl
          have hm1 : i' ∈ ({i, j} : Finset (Fin n)) := heq ▸ Finset.mem_insert_self _ _
          have hm2 : j' ∈ ({i, j} : Finset (Fin n)) :=
            heq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
          simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
          rcases hm1 with rfl | rfl <;> rcases hm2 with rfl | rfl
          · exact absurd rfl (ne_of_lt hi'j')
          · exact ⟨rfl, rfl⟩
          · exact absurd (lt_trans hij hi'j') (lt_irrefl _)
          · exact absurd rfl (ne_of_lt hi'j')
        rcases hpair with ⟨rfl, rfl⟩
        rcases hcase with hL | hR
        · have : i'.1 < j'.1 := hij; omega
        · exact Finset.mem_filter.mpr ⟨hs2, hfl, hR.2.1, hR.2.2.1, hR.2.2.2⟩
      have hc := (Finset.card_le_card hsub).trans (fiber_card_le_prod i j hij _ _ _ _ _ _)
      have h0 := mul_weightResCount_minRes_le i.1 (paramC d) hCpos
      have h1 := mul_weightResCount_minRes_le (j.1 - i.1 - 1) (paramB d) hBpos
      have h2 := mul_weightResCount_minRes_le (n - 1 - j.1) (paramA d) hApos
      have hlen : i.1 + (j.1 - i.1 - 1) + (n - 1 - j.1) = n - 2 := by
        have : i.1 < j.1 := hij; have := j.2; omega
      calc
        paramA d * paramB d * paramC d * (F.filter (fun s => flipBits s = {i, j})).card
            ≤ paramA d * paramB d * paramC d *
                (weightResCount i.1 (paramC d) (minRes i.1 (paramC d) hCpos) *
                 weightResCount (j.1 - i.1 - 1) (paramB d) (minRes (j.1 - i.1 - 1) (paramB d) hBpos) *
                 weightResCount (n - 1 - j.1) (paramA d) (minRes (n - 1 - j.1) (paramA d) hApos)) :=
              Nat.mul_le_mul_left _ hc
        _ = (paramC d * weightResCount i.1 (paramC d) (minRes i.1 (paramC d) hCpos)) *
            (paramB d * weightResCount (j.1 - i.1 - 1) (paramB d) (minRes (j.1 - i.1 - 1) (paramB d) hBpos)) *
            (paramA d * weightResCount (n - 1 - j.1) (paramA d) (minRes (n - 1 - j.1) (paramA d) hApos)) := by
              ring
        _ ≤ 2 ^ i.1 * 2 ^ (j.1 - i.1 - 1) * 2 ^ (n - 1 - j.1) :=
              Nat.mul_le_mul (Nat.mul_le_mul h0 h1) h2
        _ = 2 ^ (i.1 + (j.1 - i.1 - 1) + (n - 1 - j.1)) := by rw [pow_add, pow_add]
        _ = 2 ^ (n - 2) := by rw [hlen]
  -- Count LeftPairs and RightPairs
  have hLcard : LeftPairs.card = Nat.choose (n / 2) 2 := by
    rw [← card_ordered_pairs (n / 2)]
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1, by have h := (Finset.mem_filter.mp hp).2; have : p.1.1 < p.2.1 := h.1; omega⟩,
                    ⟨p.2.1, (Finset.mem_filter.mp hp).2.2⟩))
      (fun p hp => Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hp).2.1⟩)
      (fun _ _ _ _ h => by
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext h.1) (Fin.ext h.2))
      (fun q hq => by
        have hlt : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2
        refine ⟨(⟨q.1.1, by have := q.1.2; omega⟩, ⟨q.2.1, by have := q.2.2; omega⟩), ?_, by ext <;> rfl⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt, q.2.2⟩)
  have hRcard : RightPairs.card = Nat.choose (n - n / 2) 2 := by
    rw [← card_ordered_pairs (n - n / 2)]
    refine Finset.card_bij
      (fun p hp => (⟨p.1.1 - n / 2, by have := p.1.2; omega⟩,
                    ⟨p.2.1 - n / 2, by have := p.2.2; omega⟩))
      (fun p hp => by
        have h := (Finset.mem_filter.mp hp).2
        have hlt : p.1.1 < p.2.1 := h.1
        have hge : n / 2 ≤ p.1.1 := h.2
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show p.1.1 - n / 2 < p.2.1 - n / 2; omega⟩)
      (fun p₁ hp₁ p₂ hp₂ h => by
        have h1 := (Finset.mem_filter.mp hp₁).2
        have h2 := (Finset.mem_filter.mp hp₂).2
        have hlt1 : p₁.1.1 < p₁.2.1 := h1.1
        have hlt2 : p₂.1.1 < p₂.2.1 := h2.1
        simp only [Prod.mk.injEq, Fin.mk.injEq] at h
        exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)))
      (fun q hq => by
        have hlt : q.1.1 < q.2.1 := (Finset.mem_filter.mp hq).2
        refine ⟨(⟨n / 2 + q.1.1, by have := q.1.2; omega⟩, ⟨n / 2 + q.2.1, by have := q.2.2; omega⟩),
          ?_, by ext <;> dsimp <;> omega⟩
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by show n / 2 + q.1.1 < n / 2 + q.2.1; omega,
          by dsimp; omega⟩)
  have habcF : paramA d * paramB d * paramC d * F.card ≤
      (Nat.choose (n / 2) 2 + Nat.choose (n - n / 2) 2) * 2 ^ (n - 2) := by
    calc
      paramA d * paramB d * paramC d * F.card
          ≤ paramA d * paramB d * paramC d *
              ∑ p ∈ LeftPairs ∪ RightPairs, (F.filter (fun s => flipBits s = {p.1, p.2})).card :=
            Nat.mul_le_mul_left _ hF_le
      _ = ∑ p ∈ LeftPairs ∪ RightPairs,
            paramA d * paramB d * paramC d * (F.filter (fun s => flipBits s = {p.1, p.2})).card :=
            Finset.mul_sum _ _ _
      _ ≤ ∑ _p ∈ LeftPairs ∪ RightPairs, 2 ^ (n - 2) := Finset.sum_le_sum hfib_le
      _ = (LeftPairs ∪ RightPairs).card * 2 ^ (n - 2) := by rw [Finset.sum_const, smul_eq_mul]
      _ = (Nat.choose (n / 2) 2 + Nat.choose (n - n / 2) 2) * 2 ^ (n - 2) := by
            rw [Finset.card_union_of_disjoint hLR_disj, hLcard, hRcard]
  calc
    2 * paramA d * paramB d * paramC d * F.card
        = 2 * (paramA d * paramB d * paramC d * F.card) := by ring
    _ ≤ 2 * ((Nat.choose (n / 2) 2 + Nat.choose (n - n / 2) 2) * 2 ^ (n - 2)) :=
          Nat.mul_le_mul_left 2 habcF
    _ = (2 * (Nat.choose (n / 2) 2 + Nat.choose (n - n / 2) 2)) * 2 ^ (n - 2) := by ring
    _ ≤ Nat.choose n 2 * 2 ^ (n - 2) := Nat.mul_le_mul_right _ (two_mul_choose_half_le n)
    _ = (subcubes n 2).card := (card_subcubes n 2).symm

/-- Exact finite-`n` density lower bound `1 - 1 / (2 a b c) ≤ exDensity 2 d n` for all `n ≥ d ≥ 3`. -/
theorem twoInterval_exDensity_ge {n d : ℕ} (hd : 3 ≤ d) (hdn : d ≤ n) :
    1 - 1 / ((2 * paramA d * paramB d * paramC d : ℕ) : ℝ) ≤ exDensity 2 d n := by
  have hDpos_nat : 0 < 2 * paramA d * paramB d * paramC d := by
    have := paramA_pos hd; have := paramB_pos hd; have := paramC_pos hd; positivity
  have hDpos : (0 : ℝ) < ((2 * paramA d * paramB d * paramC d : ℕ) : ℝ) :=
    Nat.cast_pos.mpr hDpos_nat
  have hQpos : (0 : ℝ) < ((subcubes n 2).card : ℝ) :=
    Nat.cast_pos.mpr (card_subcubes_pos (by omega))
  have hSle : (twoIntervalSet n d hd).card ≤ (subcubes n 2).card :=
    Finset.card_le_card (twoIntervalSet_subset n d hd)
  have hSex : (twoIntervalSet n d hd).card ≤ ex 2 n d :=
    card_le_ex (twoIntervalSet_free n d hd)
  have hforb := twoIntervalSet_forbidden_bound n d hd
  have hforbR : ((2 * paramA d * paramB d * paramC d : ℕ) : ℝ) *
      (((subcubes n 2).card : ℝ) - ((twoIntervalSet n d hd).card : ℝ)) ≤
      ((subcubes n 2).card : ℝ) := by
    have hcast : ((2 * paramA d * paramB d * paramC d *
        ((subcubes n 2).card - (twoIntervalSet n d hd).card) : ℕ) : ℝ) ≤
        ((subcubes n 2).card : ℝ) := by exact_mod_cast hforb
    push_cast [Nat.cast_sub hSle] at hcast ⊢
    linarith
  have hSexR : ((twoIntervalSet n d hd).card : ℝ) ≤ (ex 2 n d : ℝ) := by exact_mod_cast hSex
  unfold exDensity
  rw [sub_le_iff_le_add]
  have h1 : 1 - ((twoIntervalSet n d hd).card : ℝ) / ((subcubes n 2).card : ℝ) ≤
      1 / ((2 * paramA d * paramB d * paramC d : ℕ) : ℝ) := by
    rw [one_sub_div hQpos.ne', div_le_div_iff₀ hQpos hDpos]
    linarith
  have h2 : ((twoIntervalSet n d hd).card : ℝ) / ((subcubes n 2).card : ℝ) ≤
      (ex 2 n d : ℝ) / ((subcubes n 2).card : ℝ) :=
    div_le_div_of_nonneg_right hSexR hQpos.le
  linarith

/-- **Theorem 3.3 (General Turán Density Lower Bound for `Q_n^d`-Free 2-Subcubes):**
For every `d ≥ 3`, `π_2(d) ≥ 1 - 1 / (2 a b c)`. -/
theorem turanDensity_twoInterval_lower_bound {d : ℕ} (hd : 3 ≤ d) :
    1 - 1 / ((2 * paramA d * paramB d * paramC d : ℕ) : ℝ) ≤ turanDensity 2 d :=
  le_turanDensity_of_forall _ fun _ hdn => twoInterval_exDensity_ge hd hdn

end TwoIntervalConstruction

/-! ## Section 4: Strict Inequalities & Complete Refutation of Baber–Talbot Question 1.2 -/

section Refutation

/-- For every `m ≥ 1`, our denominator `2 a b c` strictly exceeds Baber–Talbot's `(m + 1)^3`. -/
theorem two_mul_abc_gt_cube {m : ℕ} (hm : 1 ≤ m) :
    (m + 1) ^ 3 < 2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) := by
  set q := m / 4
  have hmod : m = 4 * q ∨ m = 4 * q + 1 ∨ m = 4 * q + 2 ∨ m = 4 * q + 3 := by omega
  rcases hmod with h | h | h | h
  · have hq : 1 ≤ q := by omega
    have hA : paramA (3 * m + 2) = 3 * q := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 1 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 2 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr]
    ring_nf
    linarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
  · have hA : paramA (3 * m + 2) = 3 * q + 1 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 2 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 3 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    ring_nf
    linarith [Nat.zero_le (q ^ 3), Nat.zero_le (q ^ 2), Nat.zero_le q]
  · have hA : paramA (3 * m + 2) = 3 * q + 2 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 2 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 5 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    ring_nf
    linarith [Nat.zero_le (q ^ 3), Nat.zero_le (q ^ 2), Nat.zero_le q]
  · have hA : paramA (3 * m + 2) = 3 * q + 3 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 3 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 6 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    ring_nf
    linarith [Nat.zero_le (q ^ 3), Nat.zero_le (q ^ 2), Nat.zero_le q]

/-- For every `m ≥ 3`, our denominator `2 a b c` also strictly exceeds `D_2^{3m+2}`'s `(3m + 1)^2`. -/
theorem two_mul_abc_gt_sq {m : ℕ} (hm : 3 ≤ m) :
    (3 * m + 1) ^ 2 < 2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) := by
  set q := m / 4
  have hmod : m = 4 * q ∨ m = 4 * q + 1 ∨ m = 4 * q + 2 ∨ m = 4 * q + 3 := by omega
  rcases hmod with h | h | h | h
  · have hq : 1 ≤ q := by omega
    have hA : paramA (3 * m + 2) = 3 * q := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 1 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 2 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr]
    ring_nf
    linarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
  · have hq : 1 ≤ q := by omega
    have hA : paramA (3 * m + 2) = 3 * q + 1 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 2 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 3 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr]
    ring_nf
    linarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
  · have hq : 1 ≤ q := by omega
    have hA : paramA (3 * m + 2) = 3 * q + 2 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 2 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 5 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    obtain ⟨r, hr⟩ := Nat.exists_eq_add_of_le hq
    rw [hr]
    ring_nf
    linarith [Nat.zero_le (r ^ 3), Nat.zero_le (r ^ 2), Nat.zero_le r]
  · have hA : paramA (3 * m + 2) = 3 * q + 3 := by unfold paramA paramT; omega
    have hB : paramB (3 * m + 2) = 3 * q + 3 := by unfold paramB paramA paramT; omega
    have hC : paramC (3 * m + 2) = 6 * q + 6 := by unfold paramC paramT; omega
    rw [hA, hB, hC, h]
    ring_nf
    linarith [Nat.zero_le (q ^ 3), Nat.zero_le (q ^ 2), Nat.zero_le q]

/-- **Master Theorem (Complete Negative Resolution of Baber–Talbot Question 1.2):**
1. The Turán density `π_2(d) = lim_{n → ∞} ex_2(n, d) / |Q_n^2|` exists for all `d ≥ 2`.
2. For every `m ≥ 1`, `π_2(3m + 2) > 1 - 1 / (m + 1)^3`; hence Baber and Talbot's
   Question 1.2 (`π_2(3m + 2) = 1 - 1 / (m + 1)^3` for `m ≥ 7`) is **false for every `m ≥ 7`**.
3. For every `m ≥ 3`, `π_2(3m + 2) > max (1 - 1 / (m + 1)^3) (1 - 1 / (3m + 1)^2)`,
   simultaneously beating both constructions `C_2^{3m+2}` and `D_2^{3m+2}` in Baber–Talbot (2023).
4. Explicitly at the threshold `m = 7` (`d = 23`):
   `π_2(23) ≥ 863 / 864 > 511 / 512 = 1 - 1 / 8^3 > 483 / 484 = 1 - 1 / 22^2`. -/
theorem baber_talbot_question_1_2_disproved :
    (∀ d : ℕ, 2 ≤ d → Filter.Tendsto (exDensity 2 d) Filter.atTop (nhds (turanDensity 2 d))) ∧
    (∀ m : ℕ, 1 ≤ m →
      1 - 1 / ((m + 1 : ℝ) ^ 3) < turanDensity 2 (3 * m + 2)) ∧
    (∀ m : ℕ, 7 ≤ m →
      turanDensity 2 (3 * m + 2) ≠ 1 - 1 / ((m + 1 : ℝ) ^ 3)) ∧
    (∀ m : ℕ, 3 ≤ m →
      max (1 - 1 / ((m + 1 : ℝ) ^ 3)) (1 - 1 / ((3 * m + 1 : ℝ) ^ 2)) <
        turanDensity 2 (3 * m + 2)) ∧
    ((863 : ℝ) / 864 ≤ turanDensity 2 23 ∧
     (511 : ℝ) / 512 < turanDensity 2 23 ∧
     (483 : ℝ) / 484 < turanDensity 2 23) := by
  have hbeat_c2 : ∀ m : ℕ, 1 ≤ m → 1 - 1 / ((m + 1 : ℝ) ^ 3) < turanDensity 2 (3 * m + 2) := by
    intro m hm
    have hd : 3 ≤ 3 * m + 2 := by omega
    have hlb := turanDensity_twoInterval_lower_bound hd
    have hgt : ((m + 1 : ℝ) ^ 3) <
        ((2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_abc_gt_cube hm
    have hpos : (0 : ℝ) < (m + 1 : ℝ) ^ 3 := by positivity
    have hinv : 1 / ((2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) : ℕ) : ℝ) <
        1 / ((m + 1 : ℝ) ^ 3) := one_div_lt_one_div_of_lt hpos hgt
    linarith
  have hbeat_d2 : ∀ m : ℕ, 3 ≤ m → 1 - 1 / ((3 * m + 1 : ℝ) ^ 2) < turanDensity 2 (3 * m + 2) := by
    intro m hm
    have hd : 3 ≤ 3 * m + 2 := by omega
    have hlb := turanDensity_twoInterval_lower_bound hd
    have hgt : ((3 * m + 1 : ℝ) ^ 2) <
        ((2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) : ℕ) : ℝ) := by
      exact_mod_cast two_mul_abc_gt_sq hm
    have hpos : (0 : ℝ) < (3 * m + 1 : ℝ) ^ 2 := by positivity
    have hinv : 1 / ((2 * paramA (3 * m + 2) * paramB (3 * m + 2) * paramC (3 * m + 2) : ℕ) : ℝ) <
        1 / ((3 * m + 1 : ℝ) ^ 2) := one_div_lt_one_div_of_lt hpos hgt
    linarith
  refine ⟨fun d hd => tendsto_turanDensity hd, hbeat_c2,
    fun m hm => ne_of_gt (hbeat_c2 m (by omega)),
    fun m hm => max_lt (hbeat_c2 m (by omega)) (hbeat_d2 m hm), ?_⟩
  have h23 := turanDensity_twoInterval_lower_bound (d := 23) (by omega)
  have hval : 2 * paramA 23 * paramB 23 * paramC 23 = 864 := by decide
  rw [hval] at h23
  norm_num at h23
  exact ⟨h23, by linarith, by linarith⟩

#print axioms tendsto_turanDensity
#print axioms twoIntervalSet_free
#print axioms twoIntervalSet_forbidden_bound
#print axioms turanDensity_twoInterval_lower_bound
#print axioms baber_talbot_question_1_2_disproved

end Refutation

end HypercubeSubcubeTuran
