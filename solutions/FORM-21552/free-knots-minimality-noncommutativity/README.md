# Minimality Non-Uniqueness, Non-Commutativity, and Non-Invertibility of Free Knots (FORM-21552)

## 1. Problem Statement

This submission addresses open problems on **free knots** (framed 4-valent graphs modulo Reidemeister moves R1, R2, R3) from Section 8.1 of R. Fenn, D. P. Ilyutko, L. H. Kauffman, and V. O. Manturov, *"Unsolved Problems in Virtual Knot Theory and Combinatorial Knot Theory"*, Banach Center Publications 103 (2014), `arXiv:1409.2823` (catalogued as `FORM-21552`):

1. **Problem 51 (Non-uniqueness of minimal representatives of free knots/links):**
   *Do there exist non-isomorphic minimal (minimum crossing number) diagrams of the same free knot?*
   We prove **YES** — both for compact (closed) free knots (explicit 8-crossing pair $D, D'$) and for an **infinite family** of long free knots $D_r = D_{\mathrm{long}} \# K_1^{\# r}$ and $D'_r = D'_{\mathrm{long}} \# K_1^{\# r}$ of exact crossing number $8 + 6r$ for every $r \in \mathbb{N}$.

2. **Problem 47(c) (Non-commutativity of connected sum of long free knots):**
   *Is the connected sum $\#$ of long free knots commutative?*
   We prove **NO** — in both the oriented and unoriented (orientation-reversed) senses:
   $$K_1 \# K_2 \not\sim K_2 \# K_1 \quad \text{and} \quad K_1 \# K_2 \not\sim \overline{K_2 \# K_1},$$
   and moreover the word map $w \mapsto \mathrm{wordKnot}(w)$ embeds the noncommutative rank-2 free monoid $\{K_1, K_2\}^*$ **injectively** into the monoid of long free knots under $\#$.

3. **Problem 47(a) (Non-invertibility of long free knots under connected sum):**
   *Does a nontrivial long free knot possess an inverse under connected sum?*
   We establish the **Universal Oddness Theorem** ($[G] \neq 0$ over $\mathbb{Z}/2\mathbb{Z}$ for every free knot $G$, compact or long) and **Exact Crossing-Degree Additivity** of Manturov's parity bracket:
   $$\deg_{\mathrm{cr}}([A \# B]) = \deg_{\mathrm{cr}}([A]) + \deg_{\mathrm{cr}}([B])$$
   for all long free knots $A, B$. Consequently, **no** long free knot $A$ with $\deg_{\mathrm{cr}}([A]) > 0$ has any inverse $B$ with $A \# B \sim U$ (refuting any literal existence of inverses, e.g., $K_1 \# B \not\sim U$ for every long free knot $B$).

---

## 2. Methodology and Proof Architecture

All definitions, invariance theorems, algebraic structural results, and concrete witness certifications are formalized from first principles in Lean 4 (`FreeKnots.lean`) as complete kernel-checked proofs using standard axioms only (`propext`, `Classical.choice`, `Quot.sound`), alongside an independent exact stdlib Python verifier (`check.py`).

### 2.1 Unified Framed 4-Graph Framework
A framed 4-valent graph with port type `Port` (`Port = Empty` for compact free knots/links; `Port = Bool` with `false = L_in`, `true = L_out` for long free knots/links) is represented as a triple `(n, freeCircles, edge)` where `edge` is a fixed-point-free involution (`FpfInvol`) on `HE Port n := Port ⊕ (Fin n × Fin 4)`. Opposite half-edges at each vertex are paired by `opp4 i = i + 2`, and the unicursal components are the orbits of `⟨edge, oppInvol⟩` plus `freeCircles`.

### 2.2 Manturov's Parity Bracket & Church–Rosser R2 Normal Forms
1. **Intrinsic Gaussian Parity & Linking Symmetry (`linked_symm`):** Two vertices $v \neq w$ of a knot diagram are linked iff $(w,0)$ and $(w,1)$ lie in distinct orbits of the unique 2-component smoothing at $v$. A vertex is *even* iff it is linked with an even number of vertices, and *odd* otherwise.
2. **Confluence of R2 Reductions (`r2_confluent`, `r2Equiv_irred_iso`, `r2Equiv_irred_le`):** We prove the full 1-step diamond property for R2 bigon deletions (both disjoint and 3-vertex overlapping bigons), establishing Church–Rosser uniqueness and crossing-number minimality of R2-irreducible normal forms in `Quot R2Equiv`.
3. **Full Free-Knot Invariance of Manturov's Parity Bracket (`parityBracket_invariant`):**
   - `parityBracket_iso`: invariance under framing-preserving graph isomorphisms.
   - `parityBracket_r1`: invariance under R1 loop deletions (a self-loop vertex is always even; its two smoothings produce one 2-component diagram that drops out and one 1-component diagram contracting identically to `deleteVerts G {v}`).
   - `parityBracket_r2`: invariance under R2 bigon deletions (bigon vertices always share the same parity; in the odd–odd case they survive as an R2 bigon in every even smoothing; in the even–even case the 4 local smoothings pair up by R2-equivalence and cancel mod 2).
   - `parityBracket_r3`: invariance under R3 triangle moves (all 4 cases of Manturov's R3 parity axiom — all-even or 1-even/2-odd — verified via exact tangle reduction and local framing symmetries `swapAB`, `swapAC`).
4. **Universal Crossing-Number Lower Bound (`crossing_lower_bound_of_bracket`):** If $G_1 \sim G_2$ and an R2-irreducible diagram $S$ occurs with nonzero coefficient in $[G_1]$, then
   $$S.n + |\mathrm{evenVerts}(G_2)| \le G_2.n \quad \text{and} \quad |\operatorname{supp}([G_1])| \le 2^{|\mathrm{evenVerts}(G_2)|}.$$

### 2.3 Compact and Infinite Long Witnesses (Problem 51)
- **Compact 8-crossing pair (`witnessD`, `witnessD'`):** Both are 1-component compact free knots with 8 crossings differing by a single canonical R3 move on the triangle `(a=1, b=2, c=0)` (`witnessD_freeEquiv_witnessD'`). They are non-isomorphic because their isomorphism-invariant ordered linked-pair counts differ: `orderedLinkedCount witnessD = 24 ≠ 22 = orderedLinkedCount witnessD'`.
- **Exact crossing number 8 (`problem51_non_unique_minimal`):** `witnessD` has exactly two even vertices `{2, 7}`. Its four smoothings yield one 2-component link (dropped), one 6-crossing knot `compactS0` reducing in 3 explicit R2 steps to `emptyKnot`, and two R2-irreducible 6-crossing knots `compactS1` and `compactS2` (distinguished by `orderedLinkedCount` $12 \neq 10$). Thus
  $$[\mathrm{witnessD}] = \llbracket \mathrm{emptyKnot} \rrbracket + \llbracket \mathrm{compactS1} \rrbracket + \llbracket \mathrm{compactS2} \rrbracket$$
  has support size 3, forcing $|\mathrm{evenVerts}(H)| \ge 2$ and hence $H.n \ge 6 + 2 = 8$ for every diagram $H \sim \mathrm{witnessD}$.
- **Infinite long family (`problem51_infinite_family`):** Opening `(1,0) ↔ (3,3)` into ports gives `longD` and `longD'`. For every $r \in \mathbb{N}$, $D_r = \mathrm{longD} \# K_1^{\# r}$ and $D'_r = \mathrm{longD'} \# K_1^{\# r}$ differ by one R3 move, are non-isomorphic ($24 + 12r \neq 22 + 12r$), and have parity bracket support of size 3 containing the R2-irreducible $(6 + 6r)$-crossing diagram $\mathrm{longS1} \# K_1^{\# r}$, forcing $H.n \ge (6 + 6r) + 2 = 8 + 6r$ for every $H \sim D_r$.

### 2.4 Long Free-Knot Algebra (Problems 47(a) and 47(c))
- **Connected sum `concat A B`:** Defined by gluing `A.out` to `B.in` in the disjoint union of half-edges. We prove that connected sum preserves knots (`concat_isKnot`), adds `orderedLinkedCount`, preserves `R2Irred` (`concat_r2Irred`), splits `evenVerts` (`concatEvenVertsEquiv`), and makes Manturov's parity bracket multiplicative (`parityBracket_concat`).
- **Unique Splitting via Alternating Unicursal Walks (`altWalk_knot_spec`, `concat_iso_split_of_eq_n`):** Every long free knot $G$ induces a canonical bijection `altWalk G : Fin (4*G.n + 2) ≃ HE Bool G.n` from `L_in` to `L_out` preserved by all isomorphisms. This proves that `IsIso (concat A₁ B₁) (concat A₂ B₂)` with `A₁.n = A₂.n` forces `IsIso A₁ A₂ ∧ IsIso B₁ B₂`.
- **Non-commutativity & Rank-2 Free Submonoid (`problem47c_non_commutative_oriented`, `problem47c_non_commutative_unoriented`, `problem47c_free_submonoid_rank2`):** Two 6-crossing all-odd R2-irreducible long knots `longK1` and `longK2` (`orderedLinkedCount` $12 \neq 10$) with `longK1 ≇ reverse longK1` (Gauss word repeats vertex 1 at steps 3 and 11 in `longK1`, but has distinct vertices $3 \neq 4$ in `reverse longK1`) generate a free submonoid of rank 2 and witness both oriented and unoriented non-commutativity.
- **Universal Oddness & Degree Additivity (`parityBracket_ne_zero`, `bracketMaxCrossings_concat`, `problem47a_no_inverse_of_bracket_nontrivial`, `problem47a_refute_literal`):** Smoothing any single vertex preserves `1_{numComp = 1} ∈ ZMod 2`, so every free knot has nonzero bracket. By unique splitting of top-crossing-degree R2-irreducible terms in `mulBracket`, `bracketMaxCrossings (concat A B) = bracketMaxCrossings A + bracketMaxCrossings B`, proving that no long knot with `bracketMaxCrossings A > 0` has an inverse.

---

## 3. Formal Theorem Map (`FreeKnots.lean`)

| Theorem | Mathematical Result |
| --- | --- |
| `FramedGraph.parityBracket_invariant` | Full R1/R2/R3 invariance of Manturov's parity bracket for both compact (`Empty`) and long (`Bool`) free knots |
| `FramedGraph.crossing_lower_bound_of_bracket` | Crossing-number lower bound $S.n + |\mathrm{evenVerts}(G_2)| \le G_2.n$ and $|\operatorname{supp}([G_1])| \le 2^{|\mathrm{evenVerts}(G_2)|}$ |
| `FramedGraph.problem51_non_unique_minimal` | Compact 8-crossing minimal pair `witnessD`, `witnessD'`: free-equivalent, non-isomorphic, exact crossing number 8 |
| `FramedGraph.problem51_infinite_family` | Infinite long family $D_r, D'_r$ ($\forall r \in \mathbb{N}$): free-equivalent, non-isomorphic, exact crossing number $8 + 6r$ |
| `FramedGraph.problem47c_non_commutative_oriented` | `¬ FreeEquiv (concat longK1 longK2) (concat longK2 longK1)` |
| `FramedGraph.problem47c_non_commutative_unoriented` | `¬ FreeEquiv (concat longK1 longK2) (reverse (concat longK2 longK1))` |
| `FramedGraph.problem47c_free_submonoid_rank2` | `FreeEquiv (wordKnot w₁) (wordKnot w₂) → w₁ = w₂` (injective embedding of $\{K_1, K_2\}^*$) |
| `FramedGraph.parityBracket_ne_zero` | Universal Oddness: `parityBracket G ≠ 0` for every compact or long free knot `G` |
| `FramedGraph.bracketMaxCrossings_concat` | Exact degree additivity: `bracketMaxCrossings (concat A B) = bracketMaxCrossings A + bracketMaxCrossings B` |
| `FramedGraph.problem47a_no_inverse_of_bracket_nontrivial` | General no-inverse theorem for all long free knots with `0 < bracketMaxCrossings A` |
| `FramedGraph.problem47a_refute_literal` | Concrete non-invertible long knot `longK1` (`∀ B, B.IsKnot → ¬ FreeEquiv (concat longK1 B) longUnknot`) |

---

## 4. Limitations and Scope

- The source problem list (`FORM-21552`, `arXiv:1409.2823`) collects multiple open questions across virtual and combinatorial knot theory. This submission establishes the results above for **Problems 51, 47(c), and 47(a)** (literal refutation and the general bracket-detected no-inverse theorem).
- **Problem 47(a) for bracket-trivial nontrivial long free knots:** Our theorem `problem47a_no_inverse_of_bracket_nontrivial` applies to every long free knot $A$ with `bracketMaxCrossings A > 0`. Whether a nontrivial long free knot $A$ whose parity bracket equals $\llbracket \mathrm{longUnknot} \rrbracket$ (i.e., `bracketMaxCrossings A = 0`) can possess an inverse remains outside the scope of the parity bracket alone and is left open.
- Other problems from `arXiv:1409.2823` (such as Problem 39 on the $C_7$ heptagon chord diagram and questions outside Section 8.1) are not addressed here.

---

## 5. Reproduction Instructions

1. **Exact Python verification (stdlib only, exact integer/combinatorial arithmetic):**
   ```bash
   python3 check.py
   ```
2. **Lean 4 compilation, axiom audit, and independent kernel recheck:**
   ```bash
   python3 /path/to/unsolved-science/tools/lean_check.py --require-compile --require-kernel-recheck FreeKnots.lean
   ```

---

## 6. References

1. R. Fenn, D. P. Ilyutko, L. H. Kauffman, and V. O. Manturov, *"Unsolved Problems in Virtual Knot Theory and Combinatorial Knot Theory"*, Banach Center Publications **103** (2014), 9–61, `arXiv:1409.2823`.
2. V. O. Manturov, *"Parity in Knot Theory"*, Sbornik: Mathematics **201** (2010), no. 5, 693–733, `arXiv:0912.5348`.
3. V. O. Manturov, *"Free Knots are not Invertible"*, Sbornik: Mathematics **200** (2009), and *"Parity and Cobordisms of Free Knots"*, Sbornik: Mathematics **203** (2012), no. 2, 196–223.
