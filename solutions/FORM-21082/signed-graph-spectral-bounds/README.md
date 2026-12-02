# Spectral and Combinatorial Resolution of Ordozgoiti (2021) Problems 4 and 5 on Signed Graph Partitioning (`FORM-21082`)

## Problem Statement

In B. Ordozgoiti, *"Recent results and open problems in spectral algorithms for signed graphs"*, *TEMat monográficos* **2** (2021), pp. 215–218, Section 3 poses two open problems concerning the discrete signed dense-community objective (Problem 1, Bonchi et al. 2019):
$$\operatorname{OPT}(A) := \max_{x \in \{-1, 0, 1\}^n \setminus \{0\}} \frac{x^T A x}{x^T x},$$
where $A \in \{-1, 0, 1\}^{n \times n}$ is the symmetric zero-diagonal adjacency matrix of an undirected signed graph $G = (V, E, \sigma)$ with largest eigenvalue $\lambda_1(A)$:

1. **Problem 4:** Characterize signed graphs for which Problem 1 can be solved in polynomial time.
2. **Problem 5:** Characterize signed graphs for which $\operatorname{OPT}(A) = \lambda_1(A) / o(\sqrt{n})$ (beating the worst-case $\Omega(n^{-1/2}) \lambda_1(A)$ bound of Bonchi et al. Theorem 2).

We establish a machine-checked Lean 4 theory (`SignedGraphSpectralBounds.lean`) together with an independent exact rational Python verifier (`check.py`) delivering sharp sufficient criteria, an exact constant-1 deterministic lower bound, exact worst-case tightness on star graphs, and exact tractable structural families (both switching-balanced and unbalanced).

## Method and Main Results

### 1. Constant-1 Deterministic Eigenvector-Flatness Bound (`Section 2`)
For any zero-diagonal symmetric matrix $A \in \mathbb{R}^{n \times n}$ and any nonzero vector $v \in \mathbb{R}^n$, we normalize $w = v / \|v\|_\infty$ so $\|w\|_\infty = 1$ and average the quadratic objective over the exact product distribution on $\{-1, 0, 1\}^n$ with independent marginals $P(x_i = 1) = \max(w_i, 0)$, $P(x_i = -1) = \max(-w_i, 0)$, $P(x_i = 0) = 1 - |w_i|$. Because $A_{ii} = 0$ and $\|w\|_\infty = 1$ forces $P(x = 0) = 0$, finite-sum multilinearity (`Fintype.prod_sum`) gives $\mathbb{E}[x^T A x] = w^T A w$ and $\mathbb{E}[x^T x] = \|w\|_1$ with zero probability-theory overhead, yielding our master deterministic theorem (`ternary_flatness_lower_bound`):
$$\exists x \in \{-1, 0, 1\}^n \setminus \{0\}, \qquad \frac{x^T A x}{x^T x} \;\ge\; \frac{\|v\|_2^2}{\|v\|_\infty \, \|v\|_1} \cdot \frac{v^T A v}{v^T v}.$$

This immediately yields four quantitative theorems directly addressing **Problem 5**:
- **Universal Constant-1 $\frac{1}{\sqrt{n}}$ Bound (`universal_sqrt_n_bound`):** Deterministically strengthens Bonchi et al.'s randomized $\Omega(n^{-1/2}) \lambda_1$ (Theorem 2) to $\operatorname{OPT}(A) \ge \frac{1}{\sqrt{n}} \lambda_1(A)$ with exact constant $1$.
- **Delocalized / Flat Eigenvector Criterion (`delocalized_eigenvector_criterion`):** Whenever a top eigenvector $v$ satisfies $\|v\|_\infty \|v\|_1 \le \kappa \|v\|_2^2$ (with $\kappa = o(\sqrt{n})$, e.g. $\ell_\infty$-delocalized eigenvectors $\|v\|_\infty \le C \|v\|_2 / \sqrt{n}$ where $\kappa = C$), $\operatorname{OPT}(A) \ge \frac{1}{\kappa} \lambda_1(A) = \lambda_1(A) / o(\sqrt{n})$.
- **Sparse-Support Eigenvector Criterion (`sparse_support_criterion`):** Whenever a top eigenvector $v$ has support size $s$, $\operatorname{OPT}(A) \ge \frac{1}{\sqrt{s}} \lambda_1(A)$, beating $1/\sqrt{n}$ whenever $s = o(n)$.
- **Bounded / Sub-$\sqrt{n}$ Degree Criterion (`degree_bound_criterion`):** Every nonempty signed graph admits a 2-vertex ternary vector with Rayleigh quotient $1$ (`exists_edge_rayleigh_one`), while Gershgorin/AM-GM gives $\lambda_1(A) \le \Delta(G)$ (`quadForm_le_maxDeg`). Hence $\operatorname{OPT}(A) \ge \frac{1}{\Delta(G)} \lambda_1(A)$, proving Problem 5 affirmatively for **all** nonempty signed graph families with maximum degree $\Delta(G_n) = o(\sqrt{n})$.

### 2. Exact Tightness Witness for Problem 5 (`Section 3`)
For every star graph $K_{1, n-1}$ ($n \ge 2$), we prove (`starAdj_topEigenpair`, `starAdj_exact_opt`) that:
- $\lambda_1(K_{1, n-1}) = \sqrt{n - 1}$,
- $\operatorname{OPT}(K_{1, n-1}) = \frac{2(n - 1)}{n}$ (exact upper bound over all ternary vectors and attainment at $\mathbf{1}$),
- $\operatorname{OPT}(K_{1, n-1}) / \lambda_1(K_{1, n-1}) = \frac{2\sqrt{n - 1}}{n} \sim \frac{2}{\sqrt{n}}$, proving tightness of the $n^{-1/2}$ worst-case regime even on unsigned trees.

### 3. Structural Tractable Families for Problem 4 (`Section 4`)
- **Switching-Balanced Reduction (`balanced_reduction_to_unsigned_densest_subgraph`):** For every switching-balanced signed graph $A$ ($\exists s \in \{\pm 1\}^n$ with $s_i A_{ij} s_j \ge 0$), we prove the exact equivalence $\operatorname{OPT}(A) = \max_{\emptyset \neq S \subseteq V} \frac{2|E(S)|}{|S|}$, reducing Problem 1 to the polynomial-time unsigned densest subgraph problem. For $d$-regular balanced graphs (`regular_balanced_opt_eq_deg`), $\operatorname{OPT}(A) = d = \lambda_1(A)$ is attained directly by $s$.
- **Unbalanced Exact Spectral-Tight Family (`antibalanced_complete_exact_opt`):** For every $n \ge 3$, the all-negative complete graph $-K_n$ is **unbalanced** (every triangle is negative), yet satisfies $\lambda_1(-K_n) = 1$ and $\operatorname{OPT}(-K_n) = 1$ identically (attained in $O(1)$ time by $(1, -1, 0, \dots, 0)$), exhibiting an infinite unbalanced family that is both trivially tractable for Problem 4 and ratio-$1$ optimal for Problem 5.
- **Exact $k$-Way Frobenius–Laplacian Identity (`kway_frobenius_identity`, `Section 5`):** Machine-checks Ordozgoiti's Section 2.2 (Tzeng et al. [2]) identity $\langle A, X L_k X^T \rangle / (k - 1)$ for all $k \ge 2$ and pairwise-disjoint vertex subsets $S_0, \dots, S_{k-1}$.

## Limitations and Scope

- Problems 4 and 5 are open-ended characterization problems across all signed graphs. This contribution provides a rigorous partial resolution: exact sufficient spectral/combinatorial characterizations for Problem 5 (eigenvector flatness $\kappa(v) = o(\sqrt{n})$, support sparsity $s = o(n)$, and maximum degree $\Delta = o(\sqrt{n})$) paired with exact star-graph tightness, plus exact tractable families for Problem 4 (all switching-balanced graphs via exact reduction to unsigned densest subgraph, regular balanced graphs, and unbalanced all-negative complete graphs $-K_n$). A complete if-and-only-if dichotomy separating all P vs. NP-hard signed graph classes for Problem 4 (assuming $\mathrm{P} \neq \mathrm{NP}$) remains open.

## Reproduction

```bash
# 1. Verify the Lean 4 proof (complete kernel-checked proofs, standard axioms only, kernel recheck):
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-21082/signed-graph-spectral-bounds/SignedGraphSpectralBounds.lean

# 2. Run the independent stdlib-only exact rational (Fraction) verifier:
python3 solutions/FORM-21082/signed-graph-spectral-bounds/check.py
```

## References

1. B. Ordozgoiti, *"Recent results and open problems in spectral algorithms for signed graphs"*, *TEMat monográficos* **2** (2021), pp. 215–218.
2. F. Bonchi, E. Galimberti, A. Gionis, B. Ordozgoiti, and G. Ruffo, *"Discovering polarized communities in signed networks"*, Proc. 28th ACM CIKM (2019), pp. 961–970.
3. R.-C. Tzeng, B. Ordozgoiti, and A. Gionis, *"Discovering conflicting groups in signed networks"*, Advances in Neural Information Processing Systems (NeurIPS) **33** (2020).
4. T. Zaslavsky, *"Matrices in the theory of signed simple graphs"*, arXiv:1303.3083 (2013).
