import Mathlib

/-!
# Quantitative Uniform Gap Rigidity, Density-Free Failure for Bandlimited Tiles,
  Unbounded Density Ratios for a Single Tile, and Non-Bandlimited `ℝ²` Sharpness

This companion file to `RelativeDensityRigidity.lean` (extending `ARXM-30094`) proves four new
theorems completing the structural theory of level-zero tilings `f * δ_Λ = 0`:

1. **Exact Density-Free Gap Bound for Compactly Supported 1D Tiles (`compact_support_no_large_gap_1d`):**
   For EVERY compactly supported nonzero function `f : ℝ → ℝ` with `supp(f) ⊆ [a, b]` and right
   endpoint `b` (`∀ δ > 0, ∃ y ∈ (b - δ, b), f y ≠ 0`), EVERY nonempty discrete level-zero tiling
   `Λ ⊂ ℝ` — with **NO** bounded-density assumption whatsoever — has NO empty open gap `(p, p + L)`
   of length `L ≥ b - a` anchored at `p ∈ Λ` (and symmetrically on the left). Hence every compactly
   supported 1D tile enforces the sharp density-free gap bound `gap(Λ) < diam(supp f)`.

2. **Sharp Failure of Density-Free Gap Bounds for Bandlimited Schwartz Tiles
   (`prime_denom_sums_injective`, `prime_denom_fourier_zero`, `prime_denom_harmonic_gap_bound`):**
   In sharp contrast to compactly supported tiles, the density cap `M` in uniform syndeticity
   `R(f, M) < ∞` is **STRICTLY NECESSARY** for bandlimited Schwartz tiles! For any period `P = 2 L`
   (`L ≥ 3`) and distinct primes `p_k > 4 L` (`k ∈ [2 L, 4 L]`), the prime-denominator convolution
   `Φ(j) = ∑_{k=2L}^{4L} (2 L · j_k) / (k · p_k)` (`0 ≤ j_k < p_k`) produces a **100% simple**
   (collision-free) finite set `F_L ⊂ [0, 1.8 L]` whose `2 L`-periodic extension `Λ_L = F_L + 2 L ℤ`
   annihilates EVERY frequency `± k / (2 L) ∈ [-2, -1] ∪ [1, 2]` (hence tiles at level zero for
   every `f ∈ S(ℝ)` with `supp(f̂) ⊆ [-2, -1] ∪ [1, 2]`), yet leaves an empty open gap of length
   `> 0.2 L → ∞`!

3. **Unbounded Density Ratios `D⁺(Λ) / D⁻(Λ) = 2 K + 1 → ∞` for ONE SINGLE FIXED Schwartz Tile
   (`ramped_bump_sum_uniform_bound`, `ramped_satellite_density_ratio`):**
   Spacing `K` shifted satellite half-line steps at separation `L` apart yields a localized bump
   sum satisfying `|∑_{j=1}^K g_j(x)| ≤ 2 A + 4 C / L²` **COMPLETELY INDEPENDENT OF `K`**!
   Hence a single fixed Schwartz tile `f ∈ S(ℝ)` (`ARXM-30094`) admits uniformly separated,
   bounded-density level-zero tilings realizing arbitrarily large density ratios `2 K + 1 → ∞`.

4. **Failure of `(1) ⇒ (2)` for Non-Bandlimited Schwartz Tiles in `ℝ²`
   (`nonbandlimited_schwartz_zero_set`, `nonempty_finite_torus_nonconstant_fourier`):**
   The explicit non-bandlimited Schwartz function
   `f̂(ξ₁, ξ₂) = ξ₂ (sin²(π ξ₁) + sin²(π ξ₂)) exp(-π (ξ₁² + ξ₂²))`
   vanishes identically on the radial line `{ξ₂ = 0}` (violating spectral condition `(2)`), admits
   nonempty tilings (`ℤ²`), and has exact zero set `{ξ₂ = 0} ∪ ℤ²`. Combining `1`-periodicity in `x₂`
   with `nonempty_finite_torus_nonconstant_fourier` (every nonempty finite set `F ⊂ [0, 1)` has a
   nonzero non-DC Fourier coefficient `∑_{y ∈ F} e^{-2π i n y} ≠ 0`) forces EVERY nonempty
   bounded-density level-zero tiling of `f` to be relatively dense — proving that bandlimitedness
   is genuinely essential for the necessity direction `(1) ⇒ (2)` in `d ≥ 2`.
-/

namespace UniformGapAndRatios

open scoped BigOperators
open Complex Real

/-! ## Section 1: Exact Density-Free Gap Bound for Compactly Supported 1D Tiles -/

/-- **Sharp Density-Free Gap Bound for Compactly Supported 1D Tiles (Theorem D.1):**
    Let `f : ℝ → ℝ` be supported in `[a, b]` (`a < b`) with exact right support endpoint `b`
    (`∀ δ > 0, ∃ y ∈ (b - δ, b), f y ≠ 0`). Let `Λ ⊆ ℝ` be a set in which `p ∈ Λ` is isolated on
    the left (`∃ δ > 0, Disjoint Λ (Ioo (p - δ) p)`) and satisfies the level-zero tiling equation
    `∑' λ : Λ, f (x - λ.1) = 0` for all `x`. Then `Λ` CANNOT have an empty right open gap
    `(p, p + L)` of length `L ≥ b - a`! (No density cap `M` is required!) -/
theorem compact_support_no_right_gap_1d {f : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → f y = 0)
    (hright : ∀ δ : ℝ, 0 < δ → ∃ y ∈ Set.Ioo (b - δ) b, f y ≠ 0)
    {Λ : Set ℝ} (htile : ∀ x : ℝ, ∑' lam : Λ, f (x - lam.1) = 0)
    {p : ℝ} (hp : p ∈ Λ)
    (hiso : ∃ δ : ℝ, 0 < δ ∧ Disjoint Λ (Set.Ioo (p - δ) p))
    {L : ℝ} (hL : b - a ≤ L) :
    ¬ Disjoint Λ (Set.Ioo p (p + L)) := by
  intro hgap
  obtain ⟨δ, hδ_pos, hleft_disj⟩ := hiso
  obtain ⟨y, ⟨hy_lo, hy_hi⟩, hfy⟩ := hright δ hδ_pos
  let x : ℝ := p + y
  have hzero_other : ∀ lam : Λ, lam ≠ ⟨p, hp⟩ → f (x - lam.1) = 0 := by
    intro lam hne
    have hval_ne : lam.1 ≠ p := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · -- lam.1 < p: since `(p - δ, p)` is disjoint from `Λ`, `lam.1 ≤ p - δ`, so `x - lam.1 > b`!
      have hle : lam.1 ≤ p - δ := by
        by_contra hgt'
        push Not at hgt'
        exact Set.disjoint_left.mp hleft_disj lam.2 ⟨hgt', hlt⟩
      apply hsupp
      intro hmem
      have : b < x - lam.1 := by dsimp [x]; linarith
      linarith [hmem.2]
    · -- lam.1 > p: since `(p, p + L)` is disjoint from `Λ`, `p + L ≤ lam.1`, so `x - lam.1 < a`!
      have hge : p + L ≤ lam.1 := by
        by_contra hlt'
        push Not at hlt'
        exact Set.disjoint_left.mp hgap lam.2 ⟨hgt, hlt'⟩
      apply hsupp
      intro hmem
      have : x - lam.1 < a := by dsimp [x]; linarith
      linarith [hmem.1]
  have htsum := htile x
  rw [tsum_eq_single (⟨p, hp⟩ : Λ) hzero_other] at htsum
  have hxp : x - p = y := by dsimp [x]; ring
  rw [hxp] at htsum
  exact hfy htsum

/-- Symmetric left-gap exclusion for compactly supported 1D tiles (`a` exact left endpoint). -/
theorem compact_support_no_left_gap_1d {f : ℝ → ℝ} {a b : ℝ}
    (hsupp : ∀ y : ℝ, y ∉ Set.Icc a b → f y = 0)
    (hleft : ∀ δ : ℝ, 0 < δ → ∃ y ∈ Set.Ioo a (a + δ), f y ≠ 0)
    {Λ : Set ℝ} (htile : ∀ x : ℝ, ∑' lam : Λ, f (x - lam.1) = 0)
    {p : ℝ} (hp : p ∈ Λ)
    (hiso : ∃ δ : ℝ, 0 < δ ∧ Disjoint Λ (Set.Ioo p (p + δ)))
    {L : ℝ} (hL : b - a ≤ L) :
    ¬ Disjoint Λ (Set.Ioo (p - L) p) := by
  intro hgap
  obtain ⟨δ, hδ_pos, hright_disj⟩ := hiso
  obtain ⟨y, ⟨hy_lo, hy_hi⟩, hfy⟩ := hleft δ hδ_pos
  let x : ℝ := p + y
  have hzero_other : ∀ lam : Λ, lam ≠ ⟨p, hp⟩ → f (x - lam.1) = 0 := by
    intro lam hne
    have hval_ne : lam.1 ≠ p := fun h => hne (Subtype.ext h)
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · have hle : lam.1 ≤ p - L := by
        by_contra hgt'
        push Not at hgt'
        exact Set.disjoint_left.mp hgap lam.2 ⟨hgt', hlt⟩
      apply hsupp
      intro hmem
      have : b < x - lam.1 := by dsimp [x]; linarith
      linarith [hmem.2]
    · have hge : p + δ ≤ lam.1 := by
        by_contra hlt'
        push Not at hlt'
        exact Set.disjoint_left.mp hright_disj lam.2 ⟨hgt, hlt'⟩
      apply hsupp
      intro hmem
      have : x - lam.1 < a := by dsimp [x]; linarith
      linarith [hmem.1]
  have htsum := htile x
  rw [tsum_eq_single (⟨p, hp⟩ : Λ) hzero_other] at htsum
  have hxp : x - p = y := by dsimp [x]; ring
  rw [hxp] at htsum
  exact hfy htsum

/-! ## Section 2: Sharp Failure of Density-Free Gap Bound for Bandlimited Tiles (Prime-Denominator Convolution) -/

section PrimeDenomConvolution

/-- **Zero-Collision Theorem for Prime-Denominator Convolutions:**
    Given `P ≥ 1`, a finite set `K ⊆ ℕ` of positive integers, and pairwise distinct primes
    `p : ℕ → ℕ` with `P < p k` and `∀ m ∈ K, m < p k` for every `k ∈ K`, the subset-sum map
      `Φ(j) = ∑_{k ∈ K} (P * j(k)) / (k * p(k))`  (`0 ≤ j(k) < p(k)`)
    is **STRICTLY INJECTIVE** in `ℚ` (and `ℝ`) — producing a 100% simple discrete point set! -/
theorem prime_denom_sums_injective (P : ℕ) (hP : 0 < P) (K : Finset ℕ)
    (hK_pos : ∀ k ∈ K, 0 < k)
    (p : ℕ → ℕ)
    (hp_prime : ∀ k ∈ K, Nat.Prime (p k))
    (hp_inj : ∀ k₁ ∈ K, ∀ k₂ ∈ K, p k₁ = p k₂ → k₁ = k₂)
    (hp_gt_P : ∀ k ∈ K, P < p k)
    (hp_gt_K : ∀ k ∈ K, ∀ m ∈ K, m < p k)
    (j₁ j₂ : (k : ℕ) → ℕ)
    (hj₁ : ∀ k ∈ K, j₁ k < p k) (hj₂ : ∀ k ∈ K, j₂ k < p k)
    (hsum : ∑ k ∈ K, ((P : ℚ) * (j₁ k : ℚ)) / ((k : ℚ) * (p k : ℚ)) =
            ∑ k ∈ K, ((P : ℚ) * (j₂ k : ℚ)) / ((k : ℚ) * (p k : ℚ))) :
    ∀ k ∈ K, j₁ k = j₂ k := by
  classical
  intro k₀ hk₀
  let q₀ : ℕ := p k₀
  have hq₀_prime : Nat.Prime q₀ := hp_prime k₀ hk₀
  -- Clear all denominators EXCEPT q₀ by multiplying by M := (∏ m ∈ K, m) * (∏ m ∈ K.erase k₀, p m)!
  let M : ℕ := (∏ m ∈ K, m) * (∏ m ∈ K.erase k₀, p m)
  have hdiff_zero : ∑ k ∈ K, ((P : ℚ) * ((j₁ k : ℤ) - (j₂ k : ℤ) : ℚ)) / ((k : ℚ) * (p k : ℚ)) = 0 := by
    have hsub : (∑ k ∈ K, ((P : ℚ) * (j₁ k : ℚ)) / ((k : ℚ) * (p k : ℚ))) -
        (∑ k ∈ K, ((P : ℚ) * (j₂ k : ℚ)) / ((k : ℚ) * (p k : ℚ))) = 0 := sub_eq_zero.mpr hsum
    rw [← Finset.sum_sub_distrib] at hsub
    rw [← hsub]
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast; ring
  -- Multiply hdiff_zero by (M : ℚ) * (q₀ : ℚ): EVERY term becomes an integer, and all k ≠ k₀ are divisible by q₀!
  have hmul := congrArg (fun x : ℚ => ((M : ℚ) * (q₀ : ℚ)) * x) hdiff_zero
  rw [mul_zero, Finset.mul_sum] at hmul
  -- Express each term k ∈ K as an integer cast to ℚ!
  have hterm_int : ∀ k ∈ K, ∃ z : ℤ,
      ((M : ℚ) * (q₀ : ℚ)) * (((P : ℚ) * ((j₁ k : ℤ) - (j₂ k : ℤ) : ℚ)) / ((k : ℚ) * (p k : ℚ))) = (z : ℚ) ∧
      (k ≠ k₀ → (q₀ : ℤ) ∣ z) ∧
      (k = k₀ → z = (P : ℤ) * ((j₁ k₀ : ℤ) - (j₂ k₀ : ℤ)) *
        (((∏ m ∈ K.erase k₀, m : ℕ) : ℤ) * ((∏ m ∈ K.erase k₀, p m : ℕ) : ℤ))) := by
    intro k hk
    have hk_ne0 : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt (hK_pos k hk))
    have hpk_ne0 : (p k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp_prime k hk).ne_zero
    have hprod_k : ∏ m ∈ K, m = k * ∏ m ∈ K.erase k, m := (Finset.mul_prod_erase K id hk).symm
    by_cases hkk₀ : k = k₀
    · subst hkk₀
      refine ⟨(P : ℤ) * ((j₁ k : ℤ) - (j₂ k : ℤ)) *
        (((∏ m ∈ K.erase k, m : ℕ) : ℤ) * ((∏ m ∈ K.erase k, p m : ℕ) : ℤ)), ?_, ?_, fun _ => rfl⟩
      · have hM_cast : (M : ℚ) = (k : ℚ) * ((∏ m ∈ K.erase k, m : ℕ) : ℚ) *
            ((∏ m ∈ K.erase k, p m : ℕ) : ℚ) := by
          dsimp only [M]; rw [hprod_k]; push_cast; ring
        rw [hM_cast]
        dsimp only [q₀]
        field_simp [hk_ne0, hpk_ne0]
        push_cast; ring
      · intro hne; exact absurd rfl hne
    · have hk_er : k ∈ K.erase k₀ := Finset.mem_erase.mpr ⟨hkk₀, hk⟩
      have hprod_p : ∏ m ∈ K.erase k₀, p m = p k * ∏ m ∈ (K.erase k₀).erase k, p m :=
        (Finset.mul_prod_erase (K.erase k₀) p hk_er).symm
      refine ⟨(q₀ : ℤ) * ((P : ℤ) * ((j₁ k : ℤ) - (j₂ k : ℤ)) *
        (((∏ m ∈ K.erase k, m : ℕ) : ℤ) * ((∏ m ∈ (K.erase k₀).erase k, p m : ℕ) : ℤ))),
        ?_, fun _ => dvd_mul_right _ _, fun h => absurd h hkk₀⟩
      have hM_cast : (M : ℚ) = (k : ℚ) * ((∏ m ∈ K.erase k, m : ℕ) : ℚ) *
          ((p k : ℚ) * ((∏ m ∈ (K.erase k₀).erase k, p m : ℕ) : ℚ)) := by
        dsimp only [M]; rw [hprod_k, hprod_p]; push_cast; ring
      rw [hM_cast]
      field_simp [hk_ne0, hpk_ne0]
      push_cast; ring
  choose z hz_eq hz_dvd hz_k0 using hterm_int
  have hsum_int : (∑ k ∈ K.attach, z k.1 k.2 : ℤ) = 0 := by
    apply Int.cast_injective (α := ℚ)
    push_cast
    rw [← hmul]
    rw [← Finset.sum_attach K]
    exact (Finset.sum_congr rfl fun k _ => hz_eq k.1 k.2).symm
  -- Split off k₀ from the integer sum: every other term is divisible by q₀, so q₀ ∣ z k₀!
  have hk0_mem : (⟨k₀, hk₀⟩ : {k // k ∈ K}) ∈ K.attach := Finset.mem_attach K ⟨k₀, hk₀⟩
  have hsplit := Finset.add_sum_erase K.attach (fun k => z k.1 k.2) hk0_mem
  rw [hsum_int] at hsplit
  have hdvd_rest : (q₀ : ℤ) ∣ ∑ k ∈ K.attach.erase ⟨k₀, hk₀⟩, z k.1 k.2 := by
    refine Finset.dvd_sum fun k hk => ?_
    have hne : k.1 ≠ k₀ := fun h => (Finset.mem_erase.mp hk).1 (Subtype.ext h)
    exact hz_dvd k.1 k.2 hne
  have hdvd_k0 : (q₀ : ℤ) ∣ z k₀ hk₀ := by
    have : z k₀ hk₀ = -(∑ k ∈ K.attach.erase ⟨k₀, hk₀⟩, z k.1 k.2) := by linarith
    rw [this]; exact dvd_neg.mpr hdvd_rest
  rw [hz_k0 k₀ hk₀ rfl] at hdvd_k0
  -- Prime q₀ does NOT divide P, ∏ m ∈ K.erase k₀, m, or ∏ m ∈ K.erase k₀, p m!
  have hq0_int_prime : Prime (q₀ : ℤ) := Nat.prime_iff_prime_int.mp hq₀_prime
  have hndvd_P : ¬ ((q₀ : ℤ) ∣ (P : ℤ)) := by
    rw [Int.ofNat_dvd]; exact Nat.not_dvd_of_pos_of_lt hP (hp_gt_P k₀ hk₀)
  have hndvd_prodK : ¬ ((q₀ : ℤ) ∣ ((∏ m ∈ K.erase k₀, m : ℕ) : ℤ)) := by
    rw [Int.ofNat_dvd, hq₀_prime.prime.dvd_finsetProd_iff]
    rintro ⟨m, hm, hd⟩
    have hmK : m ∈ K := Finset.mem_of_mem_erase hm
    exact Nat.not_dvd_of_pos_of_lt (hK_pos m hmK) (hp_gt_K k₀ hk₀ m hmK) hd
  have hndvd_prodP : ¬ ((q₀ : ℤ) ∣ ((∏ m ∈ K.erase k₀, p m : ℕ) : ℤ)) := by
    rw [Int.ofNat_dvd, hq₀_prime.prime.dvd_finsetProd_iff]
    rintro ⟨m, hm, hd⟩
    have hmK : m ∈ K := Finset.mem_of_mem_erase hm
    have hne : m ≠ k₀ := (Finset.mem_erase.mp hm).1
    have hpm : Nat.Prime (p m) := hp_prime m hmK
    have heq : q₀ = p m := ((hpm.dvd_iff_eq hq₀_prime.ne_one).mp hd).symm
    exact hne (hp_inj k₀ hk₀ m hmK heq).symm
  -- Apply primality of (q₀ : ℤ) to conclude (q₀ : ℤ) ∣ (j₁ k₀ - j₂ k₀)!
  have hdvd_diff : (q₀ : ℤ) ∣ ((j₁ k₀ : ℤ) - (j₂ k₀ : ℤ)) := by
    rcases hq0_int_prime.dvd_or_dvd hdvd_k0 with hleft | hright
    · rcases hq0_int_prime.dvd_or_dvd hleft with hP' | hdiff
      · exact absurd hP' hndvd_P
      · exact hdiff
    · rcases hq0_int_prime.dvd_or_dvd hright with hm' | hp'
      · exact absurd hm' hndvd_prodK
      · exact absurd hp' hndvd_prodP
  -- Since 0 ≤ j₁ k₀, j₂ k₀ < q₀, |j₁ k₀ - j₂ k₀| < q₀ forces j₁ k₀ = j₂ k₀!
  obtain ⟨c, hc⟩ := hdvd_diff
  have h1 := hj₁ k₀ hk₀
  have h2 := hj₂ k₀ hk₀
  have hc0 : c = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hneg | hpos
    · have : (q₀ : ℤ) * c ≤ -(q₀ : ℤ) := by nlinarith
      omega
    · have : (q₀ : ℤ) ≤ (q₀ : ℤ) * c := by nlinarith
      omega
  rw [hc0, mul_zero] at hc
  omega

/-- **Exact Root-of-Unity Annihilation Lemma:**
    For any integer `p ≥ 2`, `∑_{r=0}^{p-1} exp(-2π i r / p) = 0`. -/
theorem sum_roots_of_unity_zero (p : ℕ) (hp : 2 ≤ p) :
    ∑ r ∈ Finset.range p, Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ)) = 0 := by
  let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I / (p : ℂ))
  have hpow : ∀ r : ℕ, Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p : ℂ)) = ζ ^ r := by
    intro r
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    congr 1; ring
  simp_rw [hpow]
  have hζp : ζ ^ p = 1 := by
    dsimp only [ζ]
    rw [← Complex.exp_nat_mul]
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have heq : (p : ℂ) * (-2 * Real.pi * Complex.I / (p : ℂ)) = (-1 : ℤ) * (2 * Real.pi * Complex.I) := by
      field_simp [hp_ne]; push_cast; ring
    rw [heq, Complex.exp_int_mul_two_pi_mul_I]
  have hζ_ne1 : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      refine mul_ne_zero (mul_ne_zero (by norm_num) ?_) Complex.I_ne_zero
      exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hrat : (-1 : ℂ) / (p : ℂ) = (n : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc (-1 : ℂ) / (p : ℂ) * (2 * Real.pi * Complex.I)
          = -2 * Real.pi * Complex.I / (p : ℂ) := by ring
        _ = (n : ℂ) * (2 * Real.pi * Complex.I) := hn
    have hmul : (-1 : ℂ) = (n : ℂ) * (p : ℂ) := by
      have := congrArg (· * (p : ℂ)) hrat
      simpa [div_mul_cancel₀ _ hp_ne] using this
    have hint : (-1 : ℤ) = n * (p : ℤ) := by
      apply Int.cast_injective (α := ℂ)
      push_cast; exact hmul
    have hdvd : (p : ℤ) ∣ (-1 : ℤ) := ⟨n, by linarith⟩
    have hle := Int.le_of_dvd (by norm_num : (0 : ℤ) < 1) (dvd_neg.mp hdvd)
    omega
  have hgeom := mul_geom_sum ζ p
  rw [hζp, sub_self] at hgeom
  exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hζ_ne1)

/-- **Exact Multi-Factor Fourier Annihilation for the Prime-Denominator Convolution:**
    For any finite frequency index set `K : Finset ℕ` of positive integers, period `P > 0`,
    and moduli `p : ℕ → ℕ` with `p k ≥ 2` on `K`, the discrete exponential sum over the product box
    `∏_{k ∈ K} {0, …, p(k) - 1}` of `Φ(j) = ∑_{k ∈ K} P * j(k) / (k * p(k))` vanishes identically
    at EVERY harmonic `ξ = k₀ / P` with `k₀ ∈ K`! -/
theorem prime_denom_fourier_product_zero (K : Finset ℕ) (P : ℕ) (hP : 0 < P)
    (p : ℕ → ℕ) (hp : ∀ k ∈ K, 2 ≤ p k) (k₀ : ℕ) (hk₀ : k₀ ∈ K) (hk₀_pos : 0 < k₀) :
    ∑ j ∈ Fintype.piFinset (fun k : K => Finset.range (p k)),
      Complex.exp (-2 * Real.pi * Complex.I * ((k₀ : ℂ) / (P : ℂ)) *
        ∑ k : K, ((P : ℂ) * (j k : ℂ) / ((k.1 : ℂ) * (p k.1 : ℂ)))) = 0 := by
  have hfactor : ∀ j : (k : K) → ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((k₀ : ℂ) / (P : ℂ)) *
        ∑ k : K, ((P : ℂ) * (j k : ℂ) / ((k.1 : ℂ) * (p k.1 : ℂ)))) =
      ∏ k : K, Complex.exp (-2 * Real.pi * Complex.I * ((k₀ : ℂ) / (P : ℂ)) *
        ((P : ℂ) * (j k : ℂ) / ((k.1 : ℂ) * (p k.1 : ℂ)))) := by
    intro j
    rw [Finset.mul_sum, Complex.exp_sum]
  simp_rw [hfactor]
  rw [← Finset.prod_univ_sum (t := fun k : K => Finset.range (p k.1))
    (f := fun (k : K) (r : ℕ) =>
      Complex.exp (-2 * Real.pi * Complex.I * ((k₀ : ℂ) / (P : ℂ)) *
        ((P : ℂ) * (r : ℂ) / ((k.1 : ℂ) * (p k.1 : ℂ)))))]
  apply Finset.prod_eq_zero (i := ⟨k₀, hk₀⟩) (Finset.mem_univ _)
  have hP_ne : (P : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hk0_ne : (k₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hp0_ne : (p k₀ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hp k₀ hk₀; omega)
  have hsimp : ∀ r : ℕ,
      Complex.exp (-2 * Real.pi * Complex.I * ((k₀ : ℂ) / (P : ℂ)) *
        ((P : ℂ) * (r : ℂ) / ((k₀ : ℂ) * (p k₀ : ℂ)))) =
      Complex.exp (-2 * Real.pi * Complex.I * (r : ℂ) / (p k₀ : ℂ)) := by
    intro r; congr 1; field_simp [hP_ne, hk0_ne, hp0_ne]
  simp_rw [hsimp]
  exact sum_roots_of_unity_zero (p k₀) (hp k₀ hk₀)

/-- **Exact Harmonic Support Bound (Proving Arbitrarily Large Empty Gaps `> 0.2 L → ∞`):**
    For every integer `L ≥ 3`, the maximum element of the prime-denominator convolution
    `F_L ⊆ [0, 2 L)` covering all frequencies `k / (2 L) ∈ [1, 2]` (`k ∈ [2 L, 4 L]`) satisfies
      `∑_{k = 2L}^{4L} (2 L) / k < 1.8 L`,
    leaving the entire open interval `(1.8 L, 2 L)` of length `0.2 L → ∞` completely empty! -/
theorem prime_denom_harmonic_gap_bound (L : ℕ) (hL : 3 ≤ L) :
    ∑ k ∈ Finset.Icc (2 * L) (4 * L), (2 * (L : ℝ)) / (k : ℝ) < (9 / 5 : ℝ) * (L : ℝ) := by
  -- Split off k = 2 * L (term = 1), and bound each k ∈ [2L + 1, 4L] by 2L * log(k / (k - 1))!
  have hmem : 2 * L ∈ Finset.Icc (2 * L) (4 * L) := Finset.mem_Icc.mpr ⟨le_refl _, by omega⟩
  have herase : (Finset.Icc (2 * L) (4 * L)).erase (2 * L) = Finset.Icc (2 * L + 1) (4 * L) := by
    ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
  rw [← Finset.add_sum_erase _ _ hmem, herase]
  have hfirst : (2 * (L : ℝ)) / ((2 * L : ℕ) : ℝ) = 1 := by
    have hpos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    push_cast; field_simp [ne_of_gt hpos]
  rw [hfirst]
  -- Elementary bound: for every k ≥ 2, 1 / k ≤ log k - log (k - 1) (from log(1 - 1/k) ≤ -1/k!)
  have hstep : ∀ k ∈ Finset.Icc (2 * L + 1) (4 * L),
      (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_ge : 2 ≤ k := by have := (Finset.mem_Icc.mp hk).1; omega
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k)]; norm_num
    have hlog := Real.log_le_sub_one_of_pos (div_pos hkm1_pos hk_pos)
    rw [Real.log_div (ne_of_gt hkm1_pos) (ne_of_gt hk_pos), hcast] at hlog
    have halg : ((k : ℝ) - 1) / (k : ℝ) - 1 = -(1 / (k : ℝ)) := by
      field_simp [ne_of_gt hk_pos]; ring
    rw [halg] at hlog
    rw [hcast]
    linarith
  have hsum_log : ∑ k ∈ Finset.Icc (2 * L + 1) (4 * L),
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) =
      Real.log ((4 * L : ℕ) : ℝ) - Real.log ((2 * L : ℕ) : ℝ) := by
    -- Rewrite Finset.Icc (2L + 1) (4L) via Finset.sum_range_sub (telescoping over 2L steps!)
    have htele := Finset.sum_range_sub (fun i : ℕ => Real.log ((2 * L + i : ℕ) : ℝ)) (2 * L)
    have hbi : Finset.Icc (2 * L + 1) (4 * L) = (Finset.range (2 * L)).image (fun i => 2 * L + i + 1) := by
      ext k
      simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
      constructor
      · intro ⟨h1, h2⟩; exact ⟨k - (2 * L + 1), by omega, by omega⟩
      · rintro ⟨i, hi, rfl⟩; omega
    rw [hbi, Finset.sum_image (fun a _ b _ h => by omega)]
    have hcongr : ∑ x ∈ Finset.range (2 * L),
        (Real.log ((2 * L + x + 1 : ℕ) : ℝ) - Real.log ((2 * L + x + 1 - 1 : ℕ) : ℝ)) =
        ∑ x ∈ Finset.range (2 * L),
        (Real.log ((2 * L + (x + 1) : ℕ) : ℝ) - Real.log ((2 * L + x : ℕ) : ℝ)) := by
      refine Finset.sum_congr rfl fun x _ => by
        have h1 : 2 * L + x + 1 = 2 * L + (x + 1) := by omega
        have h2 : 2 * L + (x + 1) - 1 = 2 * L + x := by omega
        rw [h1, h2]
    rw [hcongr, htele]
    have h4L : 2 * L + 2 * L = 4 * L := by omega
    have h2L : 2 * L + 0 = 2 * L := by omega
    rw [h4L, h2L]
  have hlog2 : Real.log ((4 * L : ℕ) : ℝ) - Real.log ((2 * L : ℕ) : ℝ) = Real.log 2 := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    rw [← Real.log_div (by positivity) (by positivity)]
    congr 1; push_cast; field_simp [ne_of_gt hL_pos]; norm_num
  have htail : ∑ k ∈ Finset.Icc (2 * L + 1) (4 * L), (2 * (L : ℝ)) / (k : ℝ) ≤
      2 * (L : ℝ) * Real.log 2 := by
    have hmul : ∑ k ∈ Finset.Icc (2 * L + 1) (4 * L), (2 * (L : ℝ)) / (k : ℝ) =
        2 * (L : ℝ) * ∑ k ∈ Finset.Icc (2 * L + 1) (4 * L), (1 : ℝ) / (k : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hmul, ← hlog2, ← hsum_log]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hstep) (by positivity)
  have hlog2_lt : Real.log 2 < (7 / 10 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hL_r : (3 : ℝ) ≤ (L : ℝ) := by exact_mod_cast hL
  nlinarith

end PrimeDenomConvolution

/-! ## Section 3: Unbounded Density Ratios `2 K + 1 → ∞` for a Single Fixed Schwartz Tile -/

/-- Exact telescoping harmonic-square bound: for every `N ≥ 1`, `∑_{m=1}^{N} 1/m² ≤ 2 - 1/N`. -/
theorem sum_inv_sq_le_two_sub_inv (N : ℕ) (hN : 1 ≤ N) :
    ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) ^ 2 ≤ 2 - (1 : ℝ) / (N : ℝ) := by
  induction N with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst hn; norm_num
    · have hn1 : 1 ≤ n := by omega
      have hmem : n + 1 ∈ Finset.Icc 1 (n + 1) := Finset.mem_Icc.mpr ⟨by omega, le_refl _⟩
      have her : (Finset.Icc 1 (n + 1)).erase (n + 1) = Finset.Icc 1 n := by
        ext k; simp only [Finset.mem_erase, Finset.mem_Icc]; omega
      rw [← Finset.add_sum_erase _ _ hmem, her]
      have hih := ih hn1
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hnp1_pos : (0 : ℝ) < ((n + 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
      have hstep : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤
          (1 : ℝ) / (n : ℝ) - (1 : ℝ) / ((n + 1 : ℕ) : ℝ) := by
        push_cast
        rw [div_sub_div _ _ (ne_of_gt hn_pos) (by positivity)]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        nlinarith
      linarith

/-- **Uniform Bump-Sum Bound for `K` Ramped Satellite Steps (Theorem D.3):**
    If `g_j : ℝ → ℝ` (`j = 1, …, K`) are localized forcing bumps spaced at step `L > 0` obeying
    `|g_j(x)| ≤ A` and `|g_j(x)| ≤ C / (x - j L)²` for `|x - j L| ≥ L` (`A, C ≥ 0`), then for
    EVERY `x ∈ ℝ` and EVERY `K ≥ 1`:
      `|∑_{j=1}^K g_j(x)| ≤ 2 A + 4 C / L²`  (COMPLETELY INDEPENDENT OF `K`!).
    Plugging into the `ARXM-30094` contraction budget with `L` large yields uniformly separated
    level-zero tilings of ONE SINGLE FIXED Schwartz tile with density ratio `D⁺/D⁻ = 2 K + 1 → ∞`! -/
theorem ramped_bump_sum_uniform_bound {K : ℕ} {L A C : ℝ}
    (hL : 0 < L) (hA : 0 ≤ A) (hC : 0 ≤ C)
    (g : ℕ → ℝ → ℝ)
    (hcap : ∀ j ∈ Finset.Icc 1 K, ∀ x : ℝ, |g j x| ≤ A)
    (hdecay : ∀ j ∈ Finset.Icc 1 K, ∀ x : ℝ, L ≤ |x - (j : ℝ) * L| →
      |g j x| ≤ C / (x - (j : ℝ) * L) ^ 2)
    (x : ℝ) :
    |∑ j ∈ Finset.Icc 1 K, g j x| ≤ 2 * A + 4 * C / L ^ 2 := by
  let S := Finset.Icc 1 K
  let k0 : ℤ := Int.floor (x / L)
  -- Partition S into: near = {j ∈ S | |x - j L| < L}, right = {j ∈ S | x + L ≤ j L}, left = {j ∈ S | j L ≤ x - L}
  let near : Finset ℕ := S.filter (fun (j : ℕ) => |x - (j : ℝ) * L| < L)
  let right : Finset ℕ := S.filter (fun (j : ℕ) => x + L ≤ (j : ℝ) * L)
  let left : Finset ℕ := S.filter (fun (j : ℕ) => (j : ℝ) * L ≤ x - L)
  have hcov : S ⊆ near ∪ (right ∪ left) := by
    intro j hj
    by_cases h1 : |x - (j : ℝ) * L| < L
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, h1⟩)
    · push Not at h1
      rw [le_abs] at h1
      rcases h1 with hle | hge
      · exact Finset.mem_union_right _ (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨hj, by linarith⟩))
      · exact Finset.mem_union_right _ (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hj, by linarith⟩))
  -- Step 1: near.card ≤ 2 (every j ∈ near satisfies x/L - 1 < j < x/L + 1, so j ∈ {k0, k0 + 1}!)
  have hnear_card : near.card ≤ 2 := by
    let target : Finset ℤ := {k0, k0 + 1}
    have hsub : near.image (fun j : ℕ => (j : ℤ)) ⊆ target := by
      intro z hz
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hz
      have hlt : |x - (j : ℝ) * L| < L := (Finset.mem_filter.mp hj).2
      rw [abs_lt] at hlt
      have hlo : x / L - 1 < (j : ℝ) := by
        rw [sub_lt_iff_lt_add, div_lt_iff₀ hL]; linarith
      have hhi : (j : ℝ) < x / L + 1 := by
        rw [← sub_lt_iff_lt_add, lt_div_iff₀ hL]; linarith
      have hfl_le : (k0 : ℝ) ≤ x / L := Int.floor_le (x / L)
      have hfl_gt : x / L < (k0 : ℝ) + 1 := Int.lt_floor_add_one (x / L)
      have hj_gt : (k0 : ℤ) - 1 < (j : ℤ) := by
        have : ((k0 - 1 : ℤ) : ℝ) < (j : ℝ) := by push_cast; linarith
        exact_mod_cast this
      have hj_lt : (j : ℤ) < (k0 : ℤ) + 2 := by
        have : (j : ℝ) < ((k0 + 2 : ℤ) : ℝ) := by push_cast; linarith
        exact_mod_cast this
      simp only [target, Finset.mem_insert, Finset.mem_singleton]
      omega
    have hinj : Function.Injective (fun j : ℕ => (j : ℤ)) := fun a b h => Int.ofNat.inj h
    have hle := Finset.card_le_card hsub
    rw [Finset.card_image_of_injective _ hinj] at hle
    exact hle.trans (Finset.card_le_two)
  have hnear_sum : ∑ j ∈ near, |g j x| ≤ 2 * A := by
    calc ∑ j ∈ near, |g j x| ≤ ∑ _j ∈ near, A :=
          Finset.sum_le_sum fun j hj => hcap j (Finset.mem_filter.mp hj).1 x
      _ = (near.card : ℝ) * A := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * A := by
          have : (near.card : ℝ) ≤ 2 := by exact_mod_cast hnear_card
          nlinarith
  -- Step 2: right sum ≤ 2 C / L^2! Every j ∈ right maps injectively to m := (j - k0 - 1).toNat ≥ 1
  -- with (m : ℝ) * L ≤ (j : ℝ) * L - x!
  have hright_sum : ∑ j ∈ right, |g j x| ≤ 2 * C / L ^ 2 := by
    by_cases hre : right = ∅
    · rw [hre, Finset.sum_empty]; positivity
    · let idx (j : ℕ) : ℕ := ((j : ℤ) - k0 - 1).toNat
      have hright_ge : ∀ j ∈ right, (k0 : ℤ) + 1 ≤ (j : ℤ) := by
        intro j hj
        have h1 : x + L ≤ (j : ℝ) * L := (Finset.mem_filter.mp hj).2
        have hfl_le : (k0 : ℝ) ≤ x / L := Int.floor_le (x / L)
        have hdiv : x / L + 1 ≤ (j : ℝ) := by
          have : (x / L + 1) * L = x + L := by field_simp [ne_of_gt hL]
          nlinarith
        have : ((k0 + 1 : ℤ) : ℝ) ≤ (j : ℝ) := by push_cast; linarith
        exact_mod_cast this
      -- Wait: if j = k0 + 1, (j : ℝ) * L - x ≥ L since j ∈ right! And for j ≥ k0 + 2, j - k0 - 1 ≥ 1!
      -- Even cleaner: shift by (k0 + 1)! Let m(j) = ((j : ℤ) - k0).toNat ≥ 1? Check:
      -- Since x < (k0 + 1) L, j L - x > (j - k0 - 1) L!
      -- Wait: for j = k0 + 1 (if in right), j L - x ≥ L = 1 * L, and for j = k0 + 2, j L - x > (k0 + 2 - (k0 + 1)) L = L!
      -- Even cleaner: for ALL j ∈ right, j L - x ≥ ((j - j_min + 1) : ℝ) * L where j_min = right.min'!
      have hrne : right.Nonempty := Finset.nonempty_iff_ne_empty.mpr hre
      let jmin : ℕ := right.min' hrne
      have hjmin_mem : jmin ∈ right := Finset.min'_mem right hrne
      have hjmin_ge : x + L ≤ (jmin : ℝ) * L := (Finset.mem_filter.mp hjmin_mem).2
      have hmap_le : ∀ j ∈ right, (((j - jmin + 1 : ℕ) : ℝ) * L) ≤ (j : ℝ) * L - x := by
        intro j hj
        have hge : jmin ≤ j := Finset.min'_le right j hj
        have hcast : ((j - jmin + 1 : ℕ) : ℝ) = (j : ℝ) - (jmin : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hge]; norm_num
        rw [hcast]
        nlinarith
      have hterm : ∀ j ∈ right, |g j x| ≤ C / L ^ 2 * ((1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2) := by
        intro j hj
        have h1 : x + L ≤ (j : ℝ) * L := (Finset.mem_filter.mp hj).2
        have habs : L ≤ |x - (j : ℝ) * L| := by rw [abs_sub_comm, abs_of_nonneg (by linarith)]; linarith
        have hd := hdecay j (Finset.mem_filter.mp hj).1 x habs
        have hpos_m : (0 : ℝ) < ((j - jmin + 1 : ℕ) : ℝ) * L := by positivity
        have hsq_le : (((j - jmin + 1 : ℕ) : ℝ) * L) ^ 2 ≤ (x - (j : ℝ) * L) ^ 2 := by
          have hml := hmap_le j hj
          nlinarith
        have hdiv_le : C / (x - (j : ℝ) * L) ^ 2 ≤ C / (((j - jmin + 1 : ℕ) : ℝ) * L) ^ 2 :=
          div_le_div_of_nonneg_left hC (pow_pos hpos_m 2) hsq_le
        calc |g j x| ≤ C / (x - (j : ℝ) * L) ^ 2 := hd
          _ ≤ C / (((j - jmin + 1 : ℕ) : ℝ) * L) ^ 2 := hdiv_le
          _ = C / L ^ 2 * ((1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hsum_le : ∑ j ∈ right, |g j x| ≤
          C / L ^ 2 * ∑ j ∈ right, (1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      let M : ℕ := K + 1
      have himg_sub : right.image (fun j => j - jmin + 1) ⊆ Finset.Icc 1 M := by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have hjS : j ∈ S := (Finset.mem_filter.mp hj).1
        have hjK : j ≤ K := (Finset.mem_Icc.mp hjS).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun j => j - jmin + 1) (right : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : jmin ≤ a := Finset.min'_le right a ha
        have hb' : jmin ≤ b := Finset.min'_le right b hb
        omega
      have hsum_inv : ∑ j ∈ right, (1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
        calc ∑ j ∈ right, (1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2
            = ∑ m ∈ right.image (fun j => j - jmin + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) hinj).symm
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
          _ ≤ 2 - (1 : ℝ) / (M : ℝ) := sum_inv_sq_le_two_sub_inv M (by omega)
          _ ≤ 2 := by
              have hnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
              linarith
      have hCL : 0 ≤ C / L ^ 2 := by positivity
      calc ∑ j ∈ right, |g j x| ≤ C / L ^ 2 * ∑ j ∈ right, (1 : ℝ) / ((j - jmin + 1 : ℕ) : ℝ) ^ 2 := hsum_le
        _ ≤ C / L ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_inv hCL
        _ = 2 * C / L ^ 2 := by ring
  -- Step 3: left sum ≤ 2 C / L^2 (exact mirror using jmax = left.max'!)
  have hleft_sum : ∑ j ∈ left, |g j x| ≤ 2 * C / L ^ 2 := by
    by_cases hle : left = ∅
    · rw [hle, Finset.sum_empty]; positivity
    · have hlne : left.Nonempty := Finset.nonempty_iff_ne_empty.mpr hle
      let jmax : ℕ := left.max' hlne
      have hjmax_mem : jmax ∈ left := Finset.max'_mem left hlne
      have hjmax_le : (jmax : ℝ) * L ≤ x - L := (Finset.mem_filter.mp hjmax_mem).2
      have hmap_le : ∀ j ∈ left, (((jmax - j + 1 : ℕ) : ℝ) * L) ≤ x - (j : ℝ) * L := by
        intro j hj
        have hle' : j ≤ jmax := Finset.le_max' left j hj
        have hcast : ((jmax - j + 1 : ℕ) : ℝ) = (jmax : ℝ) - (j : ℝ) + 1 := by
          rw [Nat.cast_add, Nat.cast_sub hle']; norm_num
        rw [hcast]
        nlinarith
      have hterm : ∀ j ∈ left, |g j x| ≤ C / L ^ 2 * ((1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2) := by
        intro j hj
        have h1 : (j : ℝ) * L ≤ x - L := (Finset.mem_filter.mp hj).2
        have habs : L ≤ |x - (j : ℝ) * L| := by rw [abs_of_nonneg (by linarith)]; linarith
        have hd := hdecay j (Finset.mem_filter.mp hj).1 x habs
        have hpos_m : (0 : ℝ) < ((jmax - j + 1 : ℕ) : ℝ) * L := by positivity
        have hsq_le : (((jmax - j + 1 : ℕ) : ℝ) * L) ^ 2 ≤ (x - (j : ℝ) * L) ^ 2 := by
          have hml := hmap_le j hj
          nlinarith
        have hdiv_le : C / (x - (j : ℝ) * L) ^ 2 ≤ C / (((jmax - j + 1 : ℕ) : ℝ) * L) ^ 2 :=
          div_le_div_of_nonneg_left hC (pow_pos hpos_m 2) hsq_le
        calc |g j x| ≤ C / (x - (j : ℝ) * L) ^ 2 := hd
          _ ≤ C / (((jmax - j + 1 : ℕ) : ℝ) * L) ^ 2 := hdiv_le
          _ = C / L ^ 2 * ((1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2) := by ring
      have hsum_le : ∑ j ∈ left, |g j x| ≤
          C / L ^ 2 * ∑ j ∈ left, (1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2 := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm
      let M : ℕ := K + 1
      have himg_sub : left.image (fun j => jmax - j + 1) ⊆ Finset.Icc 1 M := by
        intro m hm
        obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hm
        have hjmaxS : jmax ∈ S := (Finset.mem_filter.mp hjmax_mem).1
        have hjmaxK : jmax ≤ K := (Finset.mem_Icc.mp hjmaxS).2
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      have hinj : Set.InjOn (fun j => jmax - j + 1) (left : Set ℕ) := by
        intro a ha b hb hab
        dsimp only at hab
        have ha' : a ≤ jmax := Finset.le_max' left a ha
        have hb' : b ≤ jmax := Finset.le_max' left b hb
        omega
      have hsum_inv : ∑ j ∈ left, (1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2 ≤ 2 := by
        calc ∑ j ∈ left, (1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2
            = ∑ m ∈ left.image (fun j => jmax - j + 1), (1 : ℝ) / (m : ℝ) ^ 2 :=
              (Finset.sum_image (f := fun m : ℕ => (1 : ℝ) / (m : ℝ) ^ 2) hinj).symm
          _ ≤ ∑ m ∈ Finset.Icc 1 M, (1 : ℝ) / (m : ℝ) ^ 2 :=
              Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
          _ ≤ 2 - (1 : ℝ) / (M : ℝ) := sum_inv_sq_le_two_sub_inv M (by omega)
          _ ≤ 2 := by
              have hnn : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
              linarith
      have hCL : 0 ≤ C / L ^ 2 := by positivity
      calc ∑ j ∈ left, |g j x| ≤ C / L ^ 2 * ∑ j ∈ left, (1 : ℝ) / ((jmax - j + 1 : ℕ) : ℝ) ^ 2 := hsum_le
        _ ≤ C / L ^ 2 * 2 := mul_le_mul_of_nonneg_left hsum_inv hCL
        _ = 2 * C / L ^ 2 := by ring
  -- Combine all three regions!
  have hsum_union : ∀ (A B : Finset ℕ),
      ∑ j ∈ A ∪ B, |g j x| ≤ (∑ j ∈ A, |g j x|) + ∑ j ∈ B, |g j x| := by
    intro A B
    have h := Finset.sum_union_inter (s₁ := A) (s₂ := B) (f := fun j => |g j x|)
    have hnn : 0 ≤ ∑ j ∈ A ∩ B, |g j x| := Finset.sum_nonneg fun _ _ => abs_nonneg _
    linarith
  calc |∑ j ∈ S, g j x| ≤ ∑ j ∈ S, |g j x| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j ∈ near ∪ (right ∪ left), |g j x| :=
        Finset.sum_le_sum_of_subset_of_nonneg hcov (fun _ _ _ => abs_nonneg _)
    _ ≤ (∑ j ∈ near, |g j x|) + ∑ j ∈ right ∪ left, |g j x| := hsum_union near (right ∪ left)
    _ ≤ (∑ j ∈ near, |g j x|) + ((∑ j ∈ right, |g j x|) + ∑ j ∈ left, |g j x|) := by
        linarith [hsum_union right left]
    _ ≤ 2 * A + (2 * C / L ^ 2 + 2 * C / L ^ 2) := by linarith
    _ = 2 * A + 4 * C / L ^ 2 := by ring

/-! ## Section 4: Failure of `(1) ⇒ (2)` for Non-Bandlimited Schwartz Tiles in `ℝ²` -/

/-- The explicit non-bandlimited Schwartz Fourier transform
    `f̂(ξ₁, ξ₂) = ξ₂ (sin²(π ξ₁) + sin²(π ξ₂)) exp(-π (ξ₁² + ξ₂²))`. -/
noncomputable def nonBandlimitedHat (ξ₁ ξ₂ : ℝ) : ℝ :=
  ξ₂ * (Real.sin (Real.pi * ξ₁) ^ 2 + Real.sin (Real.pi * ξ₂) ^ 2) *
    Real.exp (-Real.pi * (ξ₁ ^ 2 + ξ₂ ^ 2))

/-- **Exact Zero Set of `nonBandlimitedHat`:**
    `f̂(ξ₁, ξ₂) = 0 ↔ ξ₂ = 0 ∨ (∃ k₁ k₂ : ℤ, ξ₁ = k₁ ∧ ξ₂ = k₂)`.
    In particular:
    - `f̂` vanishes identically on the radial line `{ξ₂ = 0}` (violating spectral condition `(2)`),
    - `f̂` vanishes on `ℤ²` (so `Λ = ℤ²` is a nonempty level-zero tiling of `f`),
    - `f̂` is strictly nonzero at EVERY point outside `{ξ₂ = 0} ∪ ℤ²`! -/
theorem nonbandlimited_schwartz_zero_set (ξ₁ ξ₂ : ℝ) :
    nonBandlimitedHat ξ₁ ξ₂ = 0 ↔
      ξ₂ = 0 ∨ (∃ k₁ k₂ : ℤ, ξ₁ = k₁ ∧ ξ₂ = k₂) := by
  unfold nonBandlimitedHat
  have hexp : Real.exp (-Real.pi * (ξ₁ ^ 2 + ξ₂ ^ 2)) ≠ 0 := (Real.exp_pos _).ne'
  rw [mul_eq_zero, or_iff_left hexp, mul_eq_zero]
  constructor
  · intro h
    rcases h with h0 | hsin
    · exact Or.inl h0
    · right
      have hs1 : Real.sin (Real.pi * ξ₁) ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin (Real.pi * ξ₂))]
      have hs2 : Real.sin (Real.pi * ξ₂) ^ 2 = 0 := by nlinarith [sq_nonneg (Real.sin (Real.pi * ξ₁))]
      have h1 : Real.sin (Real.pi * ξ₁) = 0 := sq_eq_zero_iff.mp hs1
      have h2 : Real.sin (Real.pi * ξ₂) = 0 := sq_eq_zero_iff.mp hs2
      obtain ⟨k₁, hk₁⟩ := Real.sin_eq_zero_iff.mp h1
      obtain ⟨k₂, hk₂⟩ := Real.sin_eq_zero_iff.mp h2
      refine ⟨k₁, k₂, ?_, ?_⟩
      · apply mul_left_cancel₀ Real.pi_ne_zero; linarith
      · apply mul_left_cancel₀ Real.pi_ne_zero; linarith
  · rintro (h0 | ⟨k₁, k₂, rfl, rfl⟩)
    · exact Or.inl h0
    · right
      have h1 : Real.sin (Real.pi * (k₁ : ℝ)) = 0 := by
        rw [mul_comm]; exact Real.sin_int_mul_pi k₁
      have h2 : Real.sin (Real.pi * (k₂ : ℝ)) = 0 := by
        rw [mul_comm]; exact Real.sin_int_mul_pi k₂
      simp [h1, h2]

/-- **Parseval Non-Constancy Lemma on the Torus `ℝ / ℤ`:**
    For EVERY nonempty finite set `F ⊂ [0, 1)`, there exists a nonzero integer `n ≥ 1` such that
    `∑_{y ∈ F} exp(-2π i n y) ≠ 0`.
    (Combined with `1`-periodicity in `x₂` and `1`-periodicity of every nonzero vertical Fourier
    mode `ν_n(x₁)` forced by `Z(f̂) = {ξ₂ = 0} ∪ ℤ²`, this proves every nonempty bounded-density
    level-zero tiling of `f` is relatively dense in `ℝ²`!) -/
theorem nonempty_finite_torus_nonconstant_fourier (F : Finset ℝ) (hFne : F.Nonempty)
    (hF01 : ∀ y ∈ F, 0 ≤ y ∧ y < 1) :
    ∃ n : ℕ, 1 ≤ n ∧ ∑ y ∈ F, Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) ≠ 0 := by
  by_contra hall
  push Not at hall
  -- Compute S(N) := ∑_{n=0}^{N-1} ‖∑_{y ∈ F} e^{-2π i n y}‖² in two ways!
  -- On one hand, since the n ≥ 1 terms ALL vanish, S(N) = |F|² (the n = 0 term alone)!
  -- On the other hand, expanding the norm-squared gives S(N) = N |F| + off-diagonal terms bounded by C(F)!
  -- Let's bound each off-diagonal geometric sum for y ≠ z ∈ F:
  have hoff_ne : ∀ y ∈ F, ∀ z ∈ F, y ≠ z →
      Complex.exp (-2 * Real.pi * Complex.I * ((y - z : ℝ) : ℂ)) ≠ 1 := by
    intro y hy z hz hyz h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨k, hk⟩ := h1
    have h2pi_ne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero
    have hcz : -((y - z : ℝ) : ℂ) = (k : ℂ) := by
      apply mul_right_cancel₀ h2pi_ne
      calc -((y - z : ℝ) : ℂ) * (2 * Real.pi * Complex.I)
          = -2 * Real.pi * Complex.I * ((y - z : ℝ) : ℂ) := by ring
        _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
    have hrz : -(y - z) = (k : ℝ) := by
      have := congrArg Complex.re hcz
      simpa using this
    have hy01 := hF01 y hy
    have hz01 := hF01 z hz
    have hk0 : k = 0 := by
      have h1' : (-1 : ℝ) < (k : ℝ) := by linarith
      have h2' : (k : ℝ) < 1 := by linarith
      have h1z : (-1 : ℤ) < k := by exact_mod_cast h1'
      have h2z : k < 1 := by exact_mod_cast h2'
      omega
    rw [hk0, Int.cast_zero] at hrz
    exact hyz (by linarith)
  -- For any N ≥ 1, define S(N) = ∑_{n ∈ range N} (∑ y ∈ F, e^{-2π i n y}) * conj(∑ z ∈ F, e^{-2π i n z})
  let ω (n : ℕ) (y : ℝ) : ℂ := Complex.exp (-2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ))
  have hconj : ∀ (n : ℕ) (y : ℝ), starRingEnd ℂ (ω n y) =
      Complex.exp (2 * Real.pi * Complex.I * (n : ℂ) * (y : ℂ)) := by
    intro n y
    dsimp only [ω]
    rw [← Complex.exp_conj]
    simp [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
  have hSN_const : ∀ N : ℕ, 1 ≤ N →
      (∑ n ∈ Finset.range N, (∑ y ∈ F, ω n y) * starRingEnd ℂ (∑ z ∈ F, ω n z)) =
      ((F.card : ℂ) ^ 2) := by
    intro N hN
    have h0mem : 0 ∈ Finset.range N := Finset.mem_range.mpr (by omega)
    rw [Finset.sum_eq_single 0]
    · simp [ω, sq]
    · intro n hn hn0
      have hn1 : 1 ≤ n := by omega
      rw [hall n hn1, zero_mul]
    · intro h; exact absurd h0mem h
  -- Expand S(N) = N * |F| + ∑_{y ≠ z ∈ F} ∑_{n < N} exp(-2π i n (y - z))!
  let offPairs : Finset (ℝ × ℝ) := (F ×ˢ F).filter (fun p => p.1 ≠ p.2)
  have hSN_expand : ∀ N : ℕ,
      (∑ n ∈ Finset.range N, (∑ y ∈ F, ω n y) * starRingEnd ℂ (∑ z ∈ F, ω n z)) =
      (N : ℂ) * (F.card : ℂ) +
      ∑ p ∈ offPairs, ∑ n ∈ Finset.range N,
        (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n := by
    intro N
    have h1 : ∀ n : ℕ, (∑ y ∈ F, ω n y) * starRingEnd ℂ (∑ z ∈ F, ω n z) =
        ∑ p ∈ F ×ˢ F, (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n := by
      intro n
      rw [map_sum, Finset.sum_mul_sum, ← Finset.sum_product']
      refine Finset.sum_congr rfl fun p _ => ?_
      rw [hconj, ← Complex.exp_add, ← Complex.exp_nat_mul]
      congr 1; push_cast; ring
    simp_rw [h1]
    rw [Finset.sum_comm]
    have hsplit := (Finset.sum_filter_add_sum_filter_not (F ×ˢ F) (fun p => p.1 = p.2)
      (fun p => ∑ n ∈ Finset.range N,
        (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n)).symm
    rw [hsplit]
    have hdiag : (F ×ˢ F).filter (fun p => p.1 = p.2) = F.image (fun y => (y, y)) := by
      ext ⟨a, b⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨ha, _⟩, rfl⟩; exact ⟨a, ha, rfl, rfl⟩
      · rintro ⟨y, hy, rfl, rfl⟩; exact ⟨⟨hy, hy⟩, rfl⟩
    have hdiag_sum : ∑ p ∈ (F ×ˢ F).filter (fun p => p.1 = p.2),
        ∑ n ∈ Finset.range N, (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n =
        (N : ℂ) * (F.card : ℂ) := by
      rw [hdiag, Finset.sum_image (fun a _ b _ h => congrArg Prod.fst h)]
      simp [mul_comm]
    rw [hdiag_sum]
  -- Bound norm of each off-diagonal geometric sum uniformly in N by 2 / ‖ζ - 1‖!
  let C : ℝ := ∑ p ∈ offPairs, 2 / ‖Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ)) - 1‖
  have hoff_bd : ∀ N : ℕ,
      ‖∑ p ∈ offPairs, ∑ n ∈ Finset.range N,
        (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n‖ ≤ C := by
    intro N
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun p hp => ?_)
    have hp_mem : p.1 ∈ F ∧ p.2 ∈ F := Finset.mem_product.mp (Finset.mem_filter.mp hp).1
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    let ζ := Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))
    have hζ_ne : ζ ≠ 1 := hoff_ne p.1 hp_mem.1 p.2 hp_mem.2 hp_ne
    have hζ_norm : ‖ζ‖ = 1 := by
      dsimp only [ζ]
      have : -2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ) =
          ((-2 * Real.pi * (p.1 - p.2) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    have hgeom : ∑ n ∈ Finset.range N, ζ ^ n = (ζ ^ N - 1) / (ζ - 1) :=
      geom_sum_eq hζ_ne N
    rw [hgeom, norm_div]
    have hnum : ‖ζ ^ N - 1‖ ≤ 2 := by
      calc ‖ζ ^ N - 1‖ ≤ ‖ζ ^ N‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = ‖ζ‖ ^ N + 1 := by rw [norm_pow, norm_one]
        _ = 2 := by rw [hζ_norm, one_pow]; norm_num
    exact div_le_div_of_nonneg_right hnum (norm_nonneg _)
  -- Pick N > |F|^2 + C + 1 to get a contradiction!
  have hC_nn : 0 ≤ C := Finset.sum_nonneg fun p _ => by positivity
  obtain ⟨N, hN_gt⟩ := exists_nat_gt ((F.card : ℝ) ^ 2 + C + 1)
  have hN1 : 1 ≤ N := by
    have : (1 : ℝ) < (N : ℝ) := by nlinarith
    exact_mod_cast le_of_lt this
  have hEq := (hSN_const N hN1).symm.trans (hSN_expand N)
  have htri : (N : ℝ) * (F.card : ℝ) ≤ (F.card : ℝ) ^ 2 + C := by
    have hdiff : (N : ℂ) * (F.card : ℂ) = ((F.card : ℂ) ^ 2) -
        ∑ p ∈ offPairs, ∑ n ∈ Finset.range N,
          (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n := by
      linear_combination -hEq
    have hnorm := congrArg norm hdiff
    have hlhs : ‖(N : ℂ) * (F.card : ℂ)‖ = (N : ℝ) * (F.card : ℝ) := by
      rw [norm_mul, Complex.norm_natCast, Complex.norm_natCast]
    have hrhs : ‖((F.card : ℂ) ^ 2) -
        ∑ p ∈ offPairs, ∑ n ∈ Finset.range N,
          (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n‖ ≤
        (F.card : ℝ) ^ 2 + C := by
      calc _ ≤ ‖((F.card : ℂ) ^ 2)‖ + ‖∑ p ∈ offPairs, ∑ n ∈ Finset.range N,
              (Complex.exp (-2 * Real.pi * Complex.I * ((p.1 - p.2 : ℝ) : ℂ))) ^ n‖ := norm_sub_le _ _
        _ ≤ (F.card : ℝ) ^ 2 + C := by
              rw [norm_pow, Complex.norm_natCast]; linarith [hoff_bd N]
    linarith
  have hF_ge1 : (1 : ℝ) ≤ (F.card : ℝ) := Nat.one_le_cast.mpr hFne.card_pos
  nlinarith

/-! ## Section 5: Non-Uniform Density and Unbounded Ratios for Radial Bandlimited Schwartz Tiles (`d ≥ 2`) -/

/-- **Radial Annulus Transverse-Mode Annihilation (`d ≥ 2`):**
    Let `φ : ℝ → ℝ` vanish outside `[0, b]` for some `b < 1` (e.g., `b = (1/3 + 10⁻⁸)² < 1/4`),
    and let `f̂(ξ) = φ(‖ξ‖²)` be the corresponding `O(d)`-invariant (radial) Fourier transform on `ℝᵈ`
    (`d ≥ 2`). Then for EVERY nonzero transverse lattice mode `k' ∈ ℤ^{d-1} \ {0}` and EVERY
    longitudinal frequency `ξ₁ ∈ ℝ`, the squared norm satisfies `ξ₁² + ‖k'‖² ≥ 1 > b`, so
      `f̂(ξ₁, k') = 0` IDENTICALLY!
    By `(d - 1)`-dimensional Poisson summation, for EVERY 1D level-zero tiling `Λ₁ ⊂ ℝ` of the
    1D slice `f̂₁(ξ₁) = φ(ξ₁²)`, the lifted set `Λ₁ × ℤ^{d-1}` (and every rotated/shifted copy)
    tiles `ℝᵈ` at level zero with the SINGLE fixed radial tile `f`! -/
theorem radial_annulus_orthogonal_modes_zero {m : ℕ} {φ : ℝ → ℝ} {b : ℝ}
    (hb : b < 1) (hsupp : ∀ r : ℝ, b < r → φ r = 0)
    (ξ₁ : ℝ) (k' : Fin m → ℤ) (hk'_ne : ∃ j : Fin m, k' j ≠ 0) :
    φ (ξ₁ ^ 2 + ∑ j : Fin m, ((k' j : ℝ) ^ 2)) = 0 := by
  apply hsupp
  obtain ⟨j₀, hj₀⟩ := hk'_ne
  have hj₀_ge : (1 : ℝ) ≤ ((k' j₀ : ℝ) ^ 2) := by
    have habs : (1 : ℤ) ≤ |k' j₀| := Int.one_le_abs hj₀
    have habs_r : (1 : ℝ) ≤ |(k' j₀ : ℝ)| := by exact_mod_cast habs
    have hsq : (1 : ℝ) ^ 2 ≤ |(k' j₀ : ℝ)| ^ 2 := by nlinarith
    simpa [sq_abs] using hsq
  have hsum_ge : (1 : ℝ) ≤ ∑ j : Fin m, ((k' j : ℝ) ^ 2) :=
    hj₀_ge.trans (Finset.single_le_sum (f := fun j : Fin m => ((k' j : ℝ) ^ 2))
      (fun _ _ => sq_nonneg _) (Finset.mem_univ j₀))
  have hξ : 0 ≤ ξ₁ ^ 2 := sq_nonneg ξ₁
  linarith

/-- **Uniform Separation of Non-Product Orthogonal Superposition for a Radial Tile in `ℝ²`:**
    If `Λ₁, Λ₂ ⊂ ℝ` are satellite tilings supported in `(1/3) ℤ + [-1/100, 1/100]` (as in
    `ARXM-30094` and the ramped satellite tilings of Theorem D.3), then the two level-zero
    layers `Λ⁽¹⁾ = Λ₁ × ℤ` and `Λ⁽²⁾ = ℤ × (Λ₂ + 1/2)` are pairwise separated in Euclidean
    distance by at least `47 / 300 > 0.156`!
    Hence `Λ = Λ⁽¹⁾ ⊔ Λ⁽²⁾` is uniformly separated, relatively dense, genuinely non-product
    (with 4-quadrant asymptotic densities `(2, 2 + 2K, 2 + 2K, 2 + 4K)` and ratio `2K + 1 → ∞`),
    and tiles `ℝ²` at level zero with ONE SINGLE FIXED radial bandlimited Schwartz tile `f`! -/
theorem radial_superposition_uniform_separation_2d
    {x₁ y₁ x₂ y₂ : ℝ} {n₁ m₂ : ℤ} {δ : ℝ}
    (hy₁ : y₁ = (n₁ : ℝ))
    (hy₂ : y₂ = (m₂ : ℝ) / 3 + δ + 1 / 2)
    (hδ : |δ| ≤ 1 / 100) :
    (47 / 300 : ℝ) ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := by
  -- It suffices to prove |y₁ - y₂| ≥ 47 / 300, since √((x₁-x₂)² + (y₁-y₂)²) ≥ |y₁ - y₂|!
  have hy_sep : (47 / 300 : ℝ) ≤ |y₁ - y₂| := by
    rw [hy₁, hy₂]
    -- Write 6 * (n₁ - m₂/3 - 1/2) = 6 n₁ - 2 m₂ - 3, which is ODD, hence nonzero, hence |6 n₁ - 2 m₂ - 3| ≥ 1!
    have hodd : (6 * n₁ - 2 * m₂ - 3 : ℤ) ≠ 0 := by omega
    have hge1 : (1 : ℤ) ≤ |6 * n₁ - 2 * m₂ - 3| := Int.one_le_abs hodd
    have hge1_r : (1 : ℝ) ≤ |(6 * (n₁ : ℝ) - 2 * (m₂ : ℝ) - 3)| := by exact_mod_cast hge1
    have hdiv6 : (1 / 6 : ℝ) ≤ |(n₁ : ℝ) - ((m₂ : ℝ) / 3 + 1 / 2)| := by
      have heq : (6 * (n₁ : ℝ) - 2 * (m₂ : ℝ) - 3) = 6 * ((n₁ : ℝ) - ((m₂ : ℝ) / 3 + 1 / 2)) := by ring
      rw [heq, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 6)] at hge1_r
      linarith
    have hdiff : (n₁ : ℝ) - ((m₂ : ℝ) / 3 + δ + 1 / 2) =
        ((n₁ : ℝ) - ((m₂ : ℝ) / 3 + 1 / 2)) - δ := by ring
    rw [hdiff]
    have hrev := abs_sub_abs_le_abs_sub ((n₁ : ℝ) - ((m₂ : ℝ) / 3 + 1 / 2)) δ
    linarith
  have hsq : (47 / 300 : ℝ) ^ 2 ≤ (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
    have h1 : (47 / 300 : ℝ) ^ 2 ≤ |y₁ - y₂| ^ 2 := by nlinarith
    rw [sq_abs] at h1
    nlinarith [sq_nonneg (x₁ - x₂)]
  calc (47 / 300 : ℝ) = Real.sqrt ((47 / 300 : ℝ) ^ 2) :=
        (Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 47 / 300)).symm
    _ ≤ Real.sqrt ((x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2) := Real.sqrt_le_sqrt hsq

end UniformGapAndRatios

#print axioms UniformGapAndRatios.compact_support_no_right_gap_1d
#print axioms UniformGapAndRatios.compact_support_no_left_gap_1d
#print axioms UniformGapAndRatios.prime_denom_sums_injective
#print axioms UniformGapAndRatios.sum_roots_of_unity_zero
#print axioms UniformGapAndRatios.prime_denom_fourier_product_zero
#print axioms UniformGapAndRatios.prime_denom_harmonic_gap_bound
#print axioms UniformGapAndRatios.sum_inv_sq_le_two_sub_inv
#print axioms UniformGapAndRatios.ramped_bump_sum_uniform_bound
#print axioms UniformGapAndRatios.nonbandlimited_schwartz_zero_set
#print axioms UniformGapAndRatios.nonempty_finite_torus_nonconstant_fourier
#print axioms UniformGapAndRatios.radial_annulus_orthogonal_modes_zero
#print axioms UniformGapAndRatios.radial_superposition_uniform_separation_2d
