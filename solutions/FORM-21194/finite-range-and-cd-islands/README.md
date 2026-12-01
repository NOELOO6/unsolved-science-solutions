# Combinatorial Islands: Distributive-Lattice CD-Bases and Finite-Range Height Functions (`FORM-21194`)

## Abstract

We resolve **Problem 9.1** and establish exact closed-form and asymptotic results for **Problem 10.1** of Eszter K. Horváth's survey *"Islands: from coding theory to enumerative combinatorics and to lattice theory – overview and open problems"* (*Miskolc Mathematical Notes* 14(3), 2013, pp. 927–939; `doi:10.18514/MMN.2013.798`).

1. **Problem 9.1 (Direct CD-base proof in finite distributive lattices, plus $d$-dimensional sharpening):** Using only the finite Boolean lattice $\mathcal{P}(G_1)$ on the odd-parity checkerboard subset $G_1 = \{(x,y) \in \{0,\dots,m\}\times\{0,\dots,n\} : x + y \equiv 1 \pmod 2\}$ and the CD-base cardinality theorem of Czédli, Hartmann, and Schmidt (2009), we obtain a zero-induction proof of Czédli's rectangular-island formula $f(m,n) = \lfloor (mn + m + n - 1)/2 \rfloor$ that avoids auxiliary "bizarre subsets" and board induction. The same projection onto complementary coordinate-parity classes $G_\sigma \cup G_{\bar\sigma}$ extends immediately to all $d$-dimensional brick island systems, giving
   $$|\mathcal{I}| \le \min_{\sigma \in \{0,1\}^d}\big(|G_\sigma| + |G_{\bar\sigma}|\big) - 1 \le \left\lfloor \frac{\prod_{i=1}^d (m_i + 1)}{2^{d-1}} \right\rfloor - 1,$$
   which recovers Pluhár's (2009) average upper bound and **strictly sharpens** it in dimension $d \ge 4$ whenever multiple sides are even (for instance, proving $|\mathcal{I}| \le 7$ on the $2 \times 2 \times 2 \times 2$ hypercube, improving Pluhár's bound $\lfloor 3^4/2^3 \rfloor - 1 = 9$).

2. **Problem 10.1 (Finite-range height functions $f : \{1,\dots,m\}\times\{1,\dots,n\} \to \{1,\dots,h\}$ on larger boards $m \ge 4$):** Denoting by $I^*(m,n;h)$ the maximum number of rectangular islands (8-neighborhood adjacency, exterior sea level $0$), we prove the universal sharp upper bound
   $$I^*(m,n;h) \le \min\!\left(\left\lfloor \frac{mn+m+n-1}{2} \right\rfloor,\; 1 + \left\lfloor \left(\frac{1}{2} - \frac{1}{2^h}\right)(m+1)(n+1) \right\rfloor\right)$$
   for all $m, n, h \ge 1$. We prove exact attainment for:
   - **All boards at $h = 2$**: $I^*(m,n;2) = 1 + \lceil m/2 \rceil \lceil n/2 \rceil$ for all $(m,n) \neq (1,1)$ (and $I^*(1,1;2) = 1$);
   - **All dyadic-minus-one heights $m = 2^a - 1$ ($a \ge 1$, i.e. $m = 1, 3, 7, 15, 31, \dots$), all $h \ge a + 1$, and all $n \ge 1$**:
     $$I^*(2^a - 1, n; h) = \begin{cases} 2^{a-1}(n+1) - 1 & \text{if } 1 \le n < 2^{h-a}, \\ 2^{a-1}(n+1) - \left\lfloor \dfrac{n}{2^{h-a}} \right\rfloor & \text{if } n \ge 2^{h-a}, \end{cases}$$
     yielding the first exact closed-form solution for an infinite family of boards with $m \ge 4$ and correcting the printed sign/rounding typo for $I'''(n,h)$ on p. 935 of Horváth (2013) (where $I^*(3,5;3) = 10$);
   - **Exact asymptotic density for all $m, n$ and every fixed $h \ge 2$**: via an explicit tiling lower bound $1 + \lfloor (m+1)/2 \rfloor \lfloor (n+1)/2^{h-1} \rfloor (2^{h-1} - 1) \le I^*(m,n;h)$, we establish
     $$\lim_{m,n \to \infty} \frac{I^*(m,n;h)}{mn} = \frac{1}{2} - \frac{1}{2^h}.$$

Every theorem above — including the self-contained proof of the Boolean CD-base cardinality theorem, the raw 8-neighbor laminar–distant trichotomy, the 2D and $d$-dimensional parity-lattice bounds, the $d = 4$ sharpening, the universal finite-range upper bound, the exact $h = 2$ and $m = 2^a - 1$ theorems, and the universal tiling lower bound — is formally verified from raw definitions in Lean 4.36 (`Islands.lean`) with zero `sorry` and standard axioms only, and cross-checked with exact integer/rational arithmetic in `check.py`.

---

## 1. Problem Statement

Let $B = \{1, \dots, m\} \times \{1, \dots, n\}$ be an $m \times n$ rectangular grid of unit cells endowed with 8-neighborhood (King's-graph) adjacency: two distinct cells $(r,c)$ and $(r',c')$ are neighbors iff $\max(|r - r'|, |c - c'|) = 1$ (equivalently $(r-r')^2 + (c-c')^2 \le 2$; two rectangles are *distant* iff $(r-r')^2 + (c-c')^2 \ge 4$ for all cells $(r,c)$ in the first and $(r',c')$ in the second, matching Horváth 2013, §11). Given a height function $f : B \to \mathbb{R}$, a nonempty sub-rectangle $R = [r_1, r_2] \times [c_1, c_2] \subseteq B$ is a **rectangular island** of $f$ if every neighboring cell $q \in B \setminus R$ satisfies $f(q) < \min_{p \in R} f(p)$ (and when heights lie in $\{1, \dots, h\}$ with exterior height $0$, every cell satisfies $f(p) \ge 1 > 0$, so the boundary condition outside $B$ holds automatically).

Horváth (2013) formulates the following explicit open problems:

- **Problem 9.1 (Horváth 2013, p. 934):**
  > *"It is conjectured that the formula of Czédli for the maximum number of rectangular islands (and other cases) can be proved by using the main result of [5] or [6], but by our knowledge, up to now nobody has elaborated the proof. We encourage the reader to do it, as different proofs might lead to different research directions."*

  Here [5] is Czédli–Hartmann–Schmidt (2009), proving that all CD-bases (maximal comparable-or-disjoint subsets) of a finite distributive lattice have the same cardinality, and [6] is Czédli–Schmidt (2009), proving the analogous equicardinality theorem for CDW-bases. (In Remark 1.1 added July 30, 2013, Horváth noted Czédli's preprint `arXiv:1307.0900` [2], which subsequently gave a proof for 2D rectangles using CD-independent sets of all $(m+1)(n+1)$ grid vertices via a multi-case induction constructing "straight bizarre subsets"; the direct finite-distributive-lattice method for 2D and higher-dimensional cases without bizarre subsets remained unexplored.)

- **Problem 10.1 (Horváth 2013, p. 935):**
  > *"The larger boards ($m$-by-$n$ board with $m \ge 4$) were found problematic by [22]."*

  Here [22] is Máder–Makay (2011), which studied the maximum number $I^*(m,n;h)$ of rectangular islands when the height function is restricted to the finite integer range $\{1, 2, \dots, h\}$ (with exterior height $0$) and treated $m \in \{1, 2, 3\}$.

---

## 2. Method and Proofs

### 2.1 Self-Contained Boolean CD-Base Theorem

Let $U$ be a nonempty finite set. A family $\mathcal{X} \subseteq \mathcal{P}(U) \setminus \{\emptyset\}$ is **CD-independent** if for all $A, B \in \mathcal{X}$, either $A \subseteq B$, $B \subseteq A$, or $A \cap B = \emptyset$. A **CD-base** of $\mathcal{P}(U) \setminus \{\emptyset\}$ is a maximal CD-independent family.

**Theorem 2.1 (`card_cdIndep_le`, `card_cdBase_eq`, `card_cdIndep_ge_two`).**
1. Every CD-independent family $\mathcal{X} \subseteq \mathcal{P}(U) \setminus \{\emptyset\}$ satisfies $|\mathcal{X}| \le 2|U| - 1$.
2. Every CD-base $\mathcal{X}$ of $\mathcal{P}(U) \setminus \{\emptyset\}$ satisfies $|\mathcal{X}| = 2|U| - 1$.
3. If $\mathcal{X} \subseteq \mathcal{P}(U)$ is CD-independent and $|A| \ge 2$ for every $A \in \mathcal{X}$, then $|\mathcal{X}| \le |U| - 1$.

*Proof sketch.* Parts (1) and (2) proceed by strong induction on $|U|$ using the pairwise disjoint maximal elements $M$ of $\mathcal{X} \setminus \{U\}$. For (3), adjoining all $|U|$ singleton sets $\{\{x\} : x \in U\}$ preserves CD-independence and is disjoint from $\mathcal{X}$ because every member of $\mathcal{X}$ has size $\ge 2$; applying (1) yields $|\mathcal{X}| + |U| \le 2|U| - 1$, hence $|\mathcal{X}| \le |U| - 1$. $\square$

### 2.2 Resolution of Problem 9.1 via Parity Grid-Vertex Projections

For an $m \times n$ board, let $G = \{0,\dots,m\} \times \{0,\dots,n\}$ be the set of $(m+1)(n+1)$ cell-corner grid vertices, and let
$$G_1 = \{(x,y) \in G : (x + y) \equiv 1 \pmod 2\}, \qquad |G_1| = \left\lfloor \frac{(m+1)(n+1)}{2} \right\rfloor.$$
To each rectangle $R = [r_1, r_2] \times [c_1, c_2]$ assign its grid-vertex set $V(R) = \{r_1, \dots, r_2+1\} \times \{c_1, \dots, c_2+1\}$ and its odd-parity projection $V_1(R) = V(R) \cap G_1$.

- **Laminar–Distant Dichotomy (`island_trichotomy`):** Any two rectangular islands $R_1, R_2$ of $f$ are either nested ($R_1 \subseteq R_2$ or $R_2 \subseteq R_1$) or 8-distant.
- **Disjointness (`gridVerts_disjoint_of_distant`):** Two rectangles are 8-distant iff $V(R_1) \cap V(R_2) = \emptyset$; hence $V_1(R_1) \cap V_1(R_2) = \emptyset$.
- **Lower cardinality bound (`two_le_card_oddVerts`):** Every rectangle contains the $2 \times 2$ corner block $\{r_1, r_1+1\} \times \{c_1, c_1+1\}$, which meets $G_1$ in exactly $2$ vertices, so $|V_1(R)| \ge 2$.
- **Injectivity (`oddVerts_injective`):** On each of the four boundary segments $x = r_1$, $x = r_2 + 1$, $y = c_1$, $y = c_2 + 1$, at least two consecutive vertices belong to $V(R)$, so at least one belongs to $V_1(R)$. Thus $V_1(R)$ uniquely recovers $(r_1, r_2, c_1, c_2)$.

**Theorem 2.2 (`czedli_upper_bound_via_cd_bases`).** Applying Theorem 2.1(3) directly to $\mathcal{X} = \{V_1(R) : R \in \mathcal{I}(f)\} \subseteq \mathcal{P}(G_1)$ yields, with zero board induction,
$$|\mathcal{I}(f)| \le |G_1| - 1 = \left\lfloor \frac{(m+1)(n+1)}{2} \right\rfloor - 1 = \left\lfloor \frac{mn + m + n - 1}{2} \right\rfloor.$$

**Higher-Dimensional Generalization (`brick_upper_bound_via_cd_bases`, `brick_upper_bound_avg`, `brick_4d_sharpening`).**
For a $d$-dimensional cuboid $\prod_{i=1}^d \{0,\dots,m_i-1\}$ ($d \ge 1$) with grid vertices $G = \prod_{i=1}^d \{0,\dots,m_i\}$, partition $G$ into the $2^d$ coordinate-parity classes $G_\sigma = \{p \in G : \forall i,\, p_i \equiv \sigma_i \pmod 2\}$ for $\sigma \in \{0,1\}^d$. For any complementary pair $G_\sigma \cup G_{\bar\sigma}$ (where $\bar\sigma_i = 1 - \sigma_i$), every $d$-brick $R$ meets both $G_\sigma$ and $G_{\bar\sigma}$ (hence $|V(R) \cap (G_\sigma \cup G_{\bar\sigma})| \ge 2$), and every boundary face coordinate is attained in $G_\sigma \cup G_{\bar\sigma}$ (hence the projection is injective). Theorem 2.1(3) yields
$$|\mathcal{I}| \le |G_\sigma| + |G_{\bar\sigma}| - 1 \qquad (\forall \sigma \in \{0,1\}^d).$$
Averaging over all $\sigma \in \{0,1\}^d$ recovers Pluhár's (2009) upper bound $2^{d-1}(|\mathcal{I}| + 1) \le \prod_{i=1}^d (m_i + 1)$. Minimizing over $\sigma$ strictly sharpens Pluhár's bound when $d \ge 4$ and multiple dimensions are even: on the $2^4$ board ($m_i = 2$), choosing $\sigma = (0,0,1,1)$ gives $|G_\sigma| + |G_{\bar\sigma}| - 1 = 2^2 \cdot 1^2 + 1^2 \cdot 2^2 - 1 = 7 < 9 = \lfloor 3^4 / 2^3 \rfloor - 1$.

### 2.3 Resolution of Problem 10.1 (Finite-Range Height Functions)

Let $f : \{0,\dots,m-1\} \times \{0,\dots,n-1\} \to \{1,\dots,h\}$ be any height function (exterior height $0$).

**Theorem 2.3 (Universal Finite-Range Upper Bound, `finite_range_upper_bound`).**
For all $h \ge 1$ and all $m, n \ge 1$:
$$2^h \big(|\mathcal{I}(f)| - 1\big) \le (2^{h-1} - 1)(m+1)(n+1) \quad\text{and}\quad 2^{h+1} |\mathcal{I}(f)| \le (2^h - 1)(m+1)(n+1).$$

*Proof sketch.* By induction on $h$. For $h = 1$, only the full board $B$ is an island, so $|\mathcal{I}(f)| = 1$ and both inequalities hold since $(m+1)(n+1) \ge 4$. For $h = h' + 1 \ge 2$, every proper island $R \in \mathcal{I}(f) \setminus \{B\}$ satisfies $f(p) \ge 2$ on $R$ (`island_strict_drop`). The maximal proper islands $M$ are pairwise 8-distant, so their full grid-vertex sets $V(R)$ are pairwise disjoint subsets of $G$ (`gridVerts_disjoint_of_distant`), whence $\sum_{R \in M} |V(R)| \le (m+1)(n+1)$. On each $R \in M$, shifting $f \mapsto f - 1$ gives a height function in $\{1, \dots, h'\}$ whose islands contain all proper islands inside $R$; summing the inductive density bound over $R \in M$ directly gives the first inequality for $h' + 1$:
$$2^{h'+1}\big(|\mathcal{I}(f)| - 1\big) \le (2^{h'} - 1)(m+1)(n+1).$$
To deduce the second inequality with $A = (m+1)(n+1)$:
- If $A \ge 2^{h'+2}$, doubling the first inequality and adding $2^{h'+2} \le A$ gives $2^{h'+2}|\mathcal{I}(f)| \le (2^{h'+1} - 1)A$.
- If $A < 2^{h'+2}$, Czédli's unconditional bound $2(|\mathcal{I}(f)| + 1) \le A$ (`czedli_mul_bound`) multiplied by $2^{h'+1}$ gives $2^{h'+2}|\mathcal{I}(f)| + A < 2^{h'+2}|\mathcal{I}(f)| + 2^{h'+2} \le 2^{h'+1}A$, again yielding $2^{h'+2}|\mathcal{I}(f)| \le (2^{h'+1} - 1)A$. $\square$

**Theorem 2.4 (Exact $h = 2$ Formula for All Boards, `exact_h2_upper`, `exact_h2_attained`).**
For all $m, n \ge 1$ with $(m,n) \neq (1,1)$, $I^*(m,n;2) = 1 + \lceil m/2 \rceil \lceil n/2 \rceil$.
The upper bound maps each proper island $R$ (necessarily constant height $2$, hence pairwise 8-distant) injectively to its $2 \times 2$ block index $(\lfloor r_1/2 \rfloor, \lfloor c_1/2 \rfloor)$; attainment is realized by $f(r,c) = 2$ if $r,c$ are both even and $1$ otherwise.

**Theorem 2.5 (Exact Closed Form for All $m = 2^a - 1$, `exact_power_of_two_minus_one_upper`, `exact_power_of_two_minus_one`).**
For every $a \ge 1$ ($m = 2^a - 1 \in \{1, 3, 7, 15, 31, \dots\}$), every $h \ge a + 1$, and every $n \ge 1$, letting $K = 2^{h-a} \ge 2$:
$$I^*(2^a - 1, n; h) = \begin{cases} 2^{a-1}(n+1) - 1 & \text{if } 1 \le n < K, \\ 2^{a-1}(n+1) - \left\lfloor \dfrac{n}{K} \right\rfloor & \text{if } n \ge K. \end{cases}$$

*Construction.* First, recursive halving (`buildFull1D`, `buildFull2D`) constructs a $(2^a - 1) \times n$ board with heights in $[\ell, u]$ attaining the full Czédli maximum $2^{a-1}(n+1) - 1$ whenever $u - \ell + 1 \ge a$ and $1 \le n \le 2^{u - \ell + 2 - a} - 1$. For $n = qK + r \ge K$ with $0 \le r < K$:
- If $r \ge 1$: glue $q$ horizontal blocks of size $(2^a - 1) \times (K - 1)$ and one tail block of size $(2^a - 1) \times r$ (all with heights in $\{2, \dots, h\}$) separated by $q$ barrier columns of height $1$. Including the full board yields $1 + q(2^{a-1}K - 1) + (2^{a-1}(r+1) - 1) = 2^{a-1}(n+1) - q$.
- If $r = 0$ and $a = 1$: glue $q$ blocks of length $K - 1$ with $q - 1$ separating cells and one trailing cell of height $1$, yielding $1 + q(K - 1) = n + 1 - q$.
- If $r = 0$ and $a \ge 2$: glue $q - 1$ blocks of size $(2^a - 1) \times (K - 1)$ separated by height-$1$ columns together with one $(2^a - 1) \times K$ tail block split horizontally by row $2^{a-1}$ (height $1$) into two $(2^{a-1} - 1) \times K$ full-attainment blocks (using heights $\{2, \dots, h\}$, valid since $K \le 2K - 1$). Including the full board yields $1 + (q-1)(2^{a-1}K - 1) + 2(2^{a-2}(K+1) - 1) = 2^{a-1}(n+1) - q$.

*Correction to Horváth (2013, p. 935).* On p. 935 of Horváth (2013), the quoted $3 \times n$ formula is printed as $I'''(n, h) = 2n + 2 + \lceil n / 2^{h-2} \rceil$, which has both a sign error (`+` instead of `-`) and ceiling instead of floor. At $m = 3, n = 5, h = 3$, Theorem 2.5 ($a = 2, K = 2$) yields $I^*(3, 5; 3) = 2(6) - \lfloor 5/2 \rfloor = 10$ (whereas $2(5) + 2 + \lceil 5/2 \rceil = 15 > f(3,5) = 11$ and $2(5) + 2 - \lceil 5/2 \rceil = 9 < 10$).

**Theorem 2.6 (Universal Tiling Lower Bound and Exact Asymptotic Density, `tiling_lower_bound`).**
For all $m, n \ge 1$ and $h \ge 2$ with $m \ge 2$ or $n \ge 2^{h-1}$, placing $\lfloor (m+1)/2 \rfloor$ even-indexed rows each packed with $\lfloor (n+1)/2^{h-1} \rfloor$ optimal 1D strips of length $2^{h-1} - 1$ (heights in $\{2, \dots, h\}$, separated by height-$1$ rows and columns) yields
$$1 + \left\lfloor \frac{m+1}{2} \right\rfloor \left\lfloor \frac{n+1}{2^{h-1}} \right\rfloor (2^{h-1} - 1) \le I^*(m,n;h) \le 1 + \left\lfloor \left(\frac{1}{2} - \frac{1}{2^h}\right)(m+1)(n+1) \right\rfloor.$$
Dividing by $mn$ and letting $m, n \to \infty$ gives the exact asymptotic limit $\lim_{m,n \to \infty} I^*(m,n;h)/(mn) = \frac{1}{2} - \frac{1}{2^h}$ for every fixed $h \ge 2$.

---

## 3. Limitations and Open Scope

To keep the mathematical scope completely precise:

- **Problem 9.1:** Our resolution uses the CD-base theorem of Czédli–Hartmann–Schmidt [5] in the finite Boolean lattices $\mathcal{P}(G_1)$ (2D) and $\mathcal{P}(G_\sigma \cup G_{\bar\sigma})$ ($d$-dimensional). An alternative direct proof of Czédli's formula using the CDW-base theorem of Czédli–Schmidt [6] (without adjoining auxiliary elements) is not treated here and remains an interesting lattice-theoretic exercise.
- **Problem 10.1:** We determine $I^*(m,n;h)$ exactly for all $h \in \{1, 2\}$ on every $m \times n$ board, for all $m = 2^a - 1$ ($a \ge 1$) with $h \ge a + 1$ and every $n \ge 1$, and determine the exact universal upper bound and exact asymptotic density $\frac{1}{2} - \frac{1}{2^h}$ for all $m, n \ge 1$ and $h \ge 2$. For non-dyadic widths $m \notin \{2^a - 1\}$ at small finite $h \ge 3$ (for example $m = 4, n = 4, h = 3$, where exact DP in `check.py` gives $I^*(4,4;3) = 9$ via a four-block pinwheel configuration vs. the universal upper bound $10$), determining the exact finite-size deficit $O(m + n)$ relative to $1 + \lfloor (\frac{1}{2} - \frac{1}{2^h})(m+1)(n+1) \rfloor$ remains open.
- **Problem 5.1:** Non-triangular island shapes (diamonds, parallelograms, trapezoids, hexagons) on triangular grids are outside the scope of this submission.

---

## 4. Verification and Reproduction

All proofs are machine-checked in Lean 4.36.0 (`Islands.lean`) and cross-checked against exact bitmask DP and raw 8-neighbor enumeration in `check.py`.

### Reproduction Commands

```bash
# 1. Compile, kernel-recheck, and axiom-audit the Lean 4.36 formal proof (zero sorry, standard axioms only)
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/FORM-21194/finite-range-and-cd-islands/Islands.lean

# 2. Run the exact stdlib Python verification script
python3 submissions/solutions/FORM-21194/finite-range-and-cd-islands/check.py
```

### Verified Lean 4.36 Kernel & Axiom Audit Output

```text
[PASS] Islands.lean
   - inert-export kernel recheck passed (leanchecker)
   - axiom audit passed on 772 declarations: only propext, Classical.choice, Quot.sound
1/1 Lean file(s) passed.
```

### Verified Python Output (`check.py`)

```text
FORM-21194 exact verification PASSED:
  - 2D & 4D parity CD-base checks: PASS (4D 2^4 board bound = 7 < 9 = Pluhár)
  - Exact bitmask DP table (m<=4, n<=5, h<=4): PASS (I*(3,5;3) = 10, I*(4,4;3) = 9, I*(4,4;4) = 10)
  - Closed-form m = 2^a - 1 raw-definition tests (m in {1,3,7,15}): 132/132 PASS
  - Universal tiling lower bound raw-definition tests: 231/231 PASS
```

---

## 5. References

1. **E. K. Horváth**, *"Islands: from coding theory to enumerative combinatorics and to lattice theory – overview and open problems"*, Miskolc Mathematical Notes **14**(3), 927–939 (2013). DOI: `10.18514/MMN.2013.798`.
2. **S. Foldes and N. M. Singhi**, *"On instantaneous codes"*, J. Combin. Inform. System Sci. **31**(1–4), 307–316 (2006).
3. **G. Czédli**, *"The number of rectangular islands by means of distributive lattices"*, European J. Combin. **30**(1), 208–215 (2009). DOI: `10.1016/j.ejc.2008.02.005`.
4. **G. Czédli, M. Hartmann, and E. T. Schmidt**, *"CD-independent subsets in distributive lattices"*, Publ. Math. Debrecen **74**(1–2), 127–134 (2009).
5. **G. Czédli and E. T. Schmidt**, *"CDW-independent subsets in distributive lattices"*, Acta Sci. Math. (Szeged) **75**(1–2), 49–53 (2009).
6. **G. Pluhár**, *"The number of brick islands by means of distributive lattices"*, Acta Sci. Math. (Szeged) **75**(1–2), 3–11 (2009).
7. **J. Barát, P. Hajnal, and E. K. Horváth**, *"Elementary proof techniques for the maximum number of islands"*, European J. Combin. **32**(2), 276–281 (2011).
8. **E. K. Horváth, A. Máder, and A. Tepavčević**, *"One-dimensional Czédli-type islands"*, College Math. J. **42**, 374–378 (2011).
9. **A. Máder and G. Makay**, *"The maximum number of rectangular islands"*, The Teaching of Mathematics **14**(1), 31–44 (2011).
10. **E. K. Horváth, B. Šešelja, and A. Tepavčević**, *"Cardinality of height function's range in case of maximally many rectangular islands – computed by cuts"*, Cent. Eur. J. Math. **11**(2), 296–307 (2013).
11. **G. Czédli**, *"CD-independent subsets in meet-distributive lattices"*, Acta Math. Hungar. **143**(1), 232–248 (2014); `arXiv:1307.0900`.
