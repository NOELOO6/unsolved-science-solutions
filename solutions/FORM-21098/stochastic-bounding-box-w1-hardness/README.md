# Parameterized Intractability (`#W[1]`-Hardness and Decision Non-FPT) of the Stochastic Bounding Box (`FORM-21098`)

## Problem Statement

In *Some Open Problems in Computational Geometry* (45th International Symposium on Mathematical Foundations of Computer Science, MFCS 2020, LIPIcs **170**, Article No. 2, pp. 2:1–2:6, `doi:10.4230/LIPIcs.MFCS.2020.2`), Sergio Cabello considers the **Stochastic Bounding Box** problem (Section 2, pp. 2:1–2:3):

Let $P \subset \mathbb{R}^d$ be a finite set of $n$ points, where each point $p \in P$ is given an independent existence probability $\pi(p) \in (0, 1]$. Forming the random subset $R \subseteq P$ with $\Pr[R = P'] = \prod_{p \in P'} \pi(p) \prod_{p \in P \setminus P'} (1 - \pi(p))$, let $\operatorname{Vol}(\operatorname{BB}(R)) = \prod_{j=1}^d (\max_{p \in R} p_j - \min_{p \in R} p_j)$ (and $0$ when $R = \emptyset$) denote the volume of the axis-aligned bounding box of $R$.

For fixed dimension $d \ge 2$, the expected volume $\mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R))]$ can be computed in $O(n^{d-1} \log n)$ time (Tsirogiannis, Staals, and Pellissier, 2018). When the dimension $d$ is part of the input ($d = \Theta(n)$), Cabello, Curticapean, and Jerrum showed `#P`-hardness (Theorem 2, p. 2:3). Cabello then posed as the main open problem of Section 2 (p. 2:3):

> *The main problem I would like to understand is the dependency on the dimension $d$. In particular, is the (decision) problem `W[1]`-hard or `FPT` when parameterized by the dimension $d$?*

## Main Result

We answer this parameterized complexity question in the negative for fixed-parameter tractability via an exact, self-contained parameterized reduction from **Multicolored $k$-Clique** (`#W[1]`-complete for counting and `W[1]`-complete for decision parameterized by $k$, see Downey–Fellows and Flum–Grohe):

1. **Exact `#W[1]`-Hardness of Expected Bounding-Box Volume (`cabello_2020_section2_stochastic_bbox_w1_hard`):**
   Given any $k$-partite graph $G = (V_1 \sqcup \dots \sqcup V_k, E)$ with $|V_r| = N \ge 2$ vertices per color class, we construct for each color subset $U \subseteq \{0, \dots, k-1\}$ ($u = |U|$) an explicit set $P_U \cup \{0\} \subset \{0, 1, \dots, N\}^{2u}$ of at most $1 + 2u + u(N - 1) + u^2 N^2 = O(k^2 N^2)$ **pairwise-distinct** integer points in dimension $d = 2u \le 2k$. The origin $0$ has probability $1$ and every non-origin point has uniform rational probability $\pi = 1 - 1/B$ where $B = N^{2k} + 1$ (bit-length $O(k \log N)$).
   Then the exact scaled expectation $V_U := B^{|P_U|} \cdot \mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R_U))]$ is a nonnegative integer in $[0, N^{2u} B^{|P_U|}]$ satisfying
   $$V_U \bmod B \;=\; F(U) \;:=\; \sum_{S \subseteq U} \left(\frac{N(N-1)}{2}\right)^{|U| - |S|} \cdot \#\mathrm{Cliques}(G, S).$$
   Exact Möbius inversion over the $2^k$ color subsets recovers the multicolored $k$-clique count:
   $$\#\mathrm{MulticoloredCliques}_k(G) \;=\; \sum_{U \subseteq \{0, \dots, k-1\}} \left(-\frac{N(N-1)}{2}\right)^{k - |U|} F(U).$$
2. **Decision-Problem `W[1]`-Hardness Under Parameterized Turing Reductions (`binary_search_recovers_exact`):**
   Using **only** a rational threshold decision oracle $\mathrm{dec}_U(\tau) \iff (\tau \le \mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R_U))])$, binary search over $[0, N^{2u} B^{|P_U|}]$ recovers the exact integer $V_U$ in at most $\lceil \log_2(N^{2u} B^{|P_U|} + 1) \rceil = O(k^3 N^2 \log N)$ adaptive threshold queries (with polynomial rational bit-length $O(k^3 N^2 \log N)$). Consequently, even the **decision** version of Stochastic Bounding Box admits **no `FPT` algorithm** running in time $f(d) \cdot \mathrm{poly}(n, \text{bit-length})$ unless `FPT = W[1]` (and `FPT = #W[1]`).
3. **Constant-Probability ($\pi = 1/2$) Equivalence (`duplication_half_prob_eq`):**
   Choosing $B = 2^M > N^{2k}$ with $M = \lceil \log_2(N^{2k} + 1) \rceil$ and replacing each non-origin point $p \in P_U$ by $M$ independent copies of $p$ with **constant** inclusion probability $\pi = 1/2$ preserves $\mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R))]$ identically while keeping the point count polynomial ($O(k^3 N^2 \log N)$).

## Method

### 1. Exact Grid-Cell Inclusion–Exclusion Identity
For any integer point family $\mathrm{pts} : \iota \to \{0, \dots, N\}^d$ augmented with the deterministic origin $0$ ($\pi(0) = 1$) and uniform non-origin probability $\pi = 1 - 1/B$, the bounding box of $R \cup \{0\}$ has volume $\prod_{j=1}^d \max_{i \in R} \mathrm{pts}(i)_j$, which equals the count of unit grid cells $a \in \{0, \dots, N-1\}^d$ such that every coordinate $j$ has some $i \in R$ with $a_j < \mathrm{pts}(i)_j$. Expanding the indicator of hitting all $d$ halfspaces by inclusion–exclusion over $J \subseteq \{0, \dots, d-1\}$ and summing $(B - 1)^{|S|}$ over all $S \subseteq \{i \in \iota : \forall j \in J,\; \mathrm{pts}(i)_j \le a_j\}$ yields the exact integer identity (`scaled_expectedBBoxVol_eq_int`):
$$B^{|\iota|} \cdot \mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R))] \;=\; \sum_{a \in \{0, \dots, N-1\}^d} \sum_{J \subseteq [d]} (-1)^{|J|} B^{\,|\{i \in \iota : \forall j \in J,\, \mathrm{pts}(i)_j \le a_j\}|}.$$

### 2. Axis-Ceiling Guard Points and Base-$B$ Extraction
Adjoining the $d$ axis-ceiling points $e^{(r)}$ ($e^{(r)}_r = N$ and $e^{(r)}_j = 0$ for $j \neq r$) guarantees that for every proper subset $J \subsetneq [d]$ and every cell $a \in \{0, \dots, N-1\}^d$, choosing $r \notin J$ gives $e^{(r)}_j = 0 \le a_j$ for all $j \in J$, so the exponent of $B$ is at least $1$ and every $J \subsetneq [d]$ term vanishes modulo $B$. For $J = [d]$, every $e^{(r)}$ fails $e^{(r)}_r = N \le a_r < N$, so only $0$-exponent cells (cells not dominated coordinatewise by any point of $\mathrm{pts}$) survive modulo $B$ (`scaledIESum_mod_B`, `scaledIESum_toNat_mod_eq`). When $d = 2u$ is even and $N^{2u} < B$, the unique residue in $[0, B - 1]$ is exactly the uncovered grid-cell count.

### 3. Staircase + Non-Edge Gadget and Boolean-Lattice Möbius Inversion
For a color subset $U$ of size $u$, we pair coordinates into $u$ blocks $(a_r, b_r) \in \{0, \dots, N-1\}^2$:
- **Axis-ceiling points** $e^{(c)}$ ($c \in \{0, \dots, 2u-1\}$): $2u$ points ensuring base-$B$ isolation.
- **Staircase points** $A_{r, t}$ ($r \in [u], t \in \{0, \dots, N-2\}$): coordinate $2r$ is $t + 1$, coordinate $2r+1$ is $N - 1 - t$, others $0$. A cell avoids all $A_{r, t}$ iff $a_r + b_r \le N - 1$ for every $r \in [u]$.
- **Non-edge points** $p(r_1, x, r_2, y)$ ($r_1 < r_2$ in $[u]$, non-edge $(x, y)$ between color classes $e_U(r_1)$ and $e_U(r_2)$): coordinates $(2r_1, 2r_1+1, 2r_2, 2r_2+1) = (x, N-1-x, y, N-1-y)$, others $0$. Under $a_r + b_r \le N - 1$, such a point dominates a cell iff both blocks lie on the anti-diagonal ($a_{r_1} + b_{r_1} = N - 1$ with $a_{r_1} = x$, and $a_{r_2} + b_{r_2} = N - 1$ with $a_{r_2} = y$).

For $N \ge 2$, block-sum analysis proves all points in $P_U \cup \{0\}$ are pairwise distinct (`reductionPts_withOrigin_injective`). Grouping surviving cells by the diagonal subset $S = \{r \in [u] : a_r + b_r = N - 1\}$ gives $N(N-1)/2$ independent strictly sub-diagonal choices per $r \notin S$ and exactly $\#\mathrm{Cliques}(G, S)$ choices on $S$ (`uncovered_cells_eq_clique_poly`). Exact Möbius inversion on $2^{[k]}$ isolates $\#\mathrm{MulticoloredCliques}_k(G)$ (`mobius_inversion_cliques`).

### 4. Decision-Oracle Binary Search and Constant $\pi = 1/2$ Multiplicity
Since $0 \le V_U \le N^{2u} B^{|P_U|}$, binary search with $\lceil \log_2(N^{2u} B^{|P_U|} + 1) \rceil$ calls to $\mathrm{dec}_U(\tau)$ recovers $V_U$ exactly (`binary_search_recovers_exact`). Finally, grouping subsets of $\iota \times \mathrm{Fin}\, M$ by their first-coordinate projection establishes exact equality between $M$-fold duplicated points at constant $\pi = 1/2$ and single points at $\pi = 1 - 1/2^M$ (`duplication_half_prob_eq`).

## Verification & Reproduction

### 1. Lean 4 Formal Proof (`StochasticBoundingBoxW1.lean`)
The entire proof—from the raw definition of `expectedBBoxVol` through inclusion–exclusion, pairwise distinctness, polynomial cardinality bound, exact uncovered-cell clique polynomial, Möbius inversion, decision-oracle binary search, and constant $\pi = 1/2$ equivalence—is completely kernel-checked in Lean 4.36 with Mathlib (standard axioms `[propext, Classical.choice, Quot.sound]` only, kernel-rechecked with `leanchecker`).

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-21098/stochastic-bounding-box-w1-hardness/StochasticBoundingBoxW1.lean
```

### 2. Exact Python Verification (`check.py`)
An independent pure-stdlib Python script verifies the construction on multiple $k$-partite graph families ($k = 2, 3$; $N = 2, 3$), cross-checking full $2^{|P_U|}$ brute-force subset expectation, inclusion–exclusion, base-$B$ extraction, Möbius inversion, binary-search decision-oracle recovery, and constant $\pi = 1/2$ duplication:

```bash
python3 solutions/FORM-21098/stochastic-bounding-box-w1-hardness/check.py
```

## Limitations and Scope

- **Reduction Type for the Decision Problem:** Our result proves `#W[1]`-hardness of computing $\mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R))]$ and `W[1]`-hardness of the decision problem ("is $\mathbb{E}[\operatorname{Vol}(\operatorname{BB}(R))] \ge \tau$?") under **parameterized Turing reductions** (via $2^k$ color subsets and $O(k^3 N^2 \log N)$ adaptive binary-search threshold queries), which rules out any `FPT` algorithm for the decision problem unless `FPT = W[1]`. Whether a **many-one** (single-query Karp) parameterized reduction from `W[1]` to the threshold decision problem exists remains open.
- **Approximation Schemes:** Cabello (Section 2, p. 2:3) also remarks that efficient approximation schemes (FPTAS / randomized approximation) with small dependency on $d$ would be interesting; our intractability result addresses exact computation and exact threshold decision, not multiplicative approximation.
- **Other Problems in Cabello (2020):** Cabello's survey contains three independent open problems: Section 2 (*Stochastic Bounding Box*), Section 3 (*Maximum Matching in Unit Disk/Square Graphs*), and Section 4 (*Barrier Resilience*). This contribution resolves the parameterized complexity question of Section 2; Sections 3 and 4 remain open.

## References

1. S. Cabello, *Some Open Problems in Computational Geometry*, in *45th International Symposium on Mathematical Foundations of Computer Science (MFCS 2020)*, LIPIcs **170**, Schloss Dagstuhl, 2020, Article No. 2, pp. 2:1–2:6, `doi:10.4230/LIPIcs.MFCS.2020.2`.
2. C. Tsirogiannis, F. Staals, and V. Pellissier, *Computing the expected value and variance of geometric measures*, ACM J. Exp. Algorithmics **23** (2018), `doi:10.1145/3228331`.
3. M. Cygan, F. V. Fomin, Ł. Kowalik, D. Lokshtanov, D. Marx, M. Pilipczuk, M. Pilipczuk, and S. Saurabh, *Parameterized Algorithms*, Springer, 2015 (`#W[1]`-completeness and `W[1]`-completeness of Multicolored $k$-Clique).
4. K. Bringmann, *Bringing order to special cases of Klee's measure problem*, in *MFCS 2012*, LNCS **7464**, Springer, 2012, pp. 207–218.
