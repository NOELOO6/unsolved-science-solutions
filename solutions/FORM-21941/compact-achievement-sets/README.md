# Compact-Set Achievement Sets: Topology, Tail Criteria, and L-, R-, and M-Cantorvals (`FORM-21941`)

## Abstract

We resolve the open questions of Section 4.1 of Justin Jacob's survey *Subsums of Null Sequences: A Survey and Open Questions* ([arXiv:2012.00813](https://arxiv.org/abs/2012.00813)) concerning achievement sets of sequences of compact subsets $K_0, K_1, \dots \subset [0, \infty)$ with $0 \in K_n$, $\mathrm{diam}(K_n) = \max K_n = M_n > 0$, and $\sum_{n=0}^{\infty} M_n < \infty$:

$$S = \left\{ \sum_{n=0}^{\infty} x_n \;\middle|\; \forall n,\; x_n \in K_n \right\}, \qquad R_z = \left\{ \sum_{n=z}^{\infty} x_n \;\middle|\; \forall n \ge z,\; x_n \in K_n \right\}.$$

Every main theorem is machine-checked in Lean 4.36.0 (`CompactAchievementSets.lean`, standard axioms only, zero `sorry`) and cross-checked with exact rational arithmetic (`check.py`).

## Problem Statement

Section 4.1 of Jacob ([arXiv:2012.00813](https://arxiv.org/abs/2012.00813)) introduces the achievement set $S$ and tails $R_z$ of a sequence of compact sets $K_n \subset [0, \infty)$ containing $0$ with $\mathrm{diam}(K_n) > 0$ and $\mathrm{diam}(K_n) \to 0$, and poses three open questions:

1. **Question 1 (Topological types):** What are the possible sets $S$ can be homeomorphic to?
2. **Question 2 (Interval / finite-union-of-intervals criteria):** Under what conditions on the tail $R_z$ will $S$ be an interval or a finite union of intervals?
3. **Question 3 (Cantorval realizations and criteria):** Under what conditions on the tail $R_z$ will $S$ be an M-Cantorval, or an L- or R-Cantorval?

*(Preliminary regularity remark: absolute convergence $\sum_{n=0}^{\infty} M_n < \infty$ is required for $\sum_{n=0}^{\infty} x_n$ to converge in $\mathbb{R}$ and for $S$ to be compact, as the harmonic example $K_n = \{0, 1/(n+1)\}$ diverges; we also correct the perturbation sign in Lemma 1 of arXiv:2012.00813 when $x_y = \max K_y$.)*

## Main Results and Proof Method

### 1. Foundation and Fundamental Gap-Tail Inclusion Lemma

Under $\sum_{n=0}^{\infty} M_n < \infty$ with $K_n \subseteq [0, M_n]$ compact and $0, M_n \in K_n$ ($M_n > 0$):

- **Compactness and perfection (`compactAch_isCompact`, `compactAch_isPerfect`):** $S \subseteq [0, r_0]$ is nonempty, compact (continuous image of $\prod_n K_n$ via the Weierstrass $M$-test), and perfect (perturbing a single tail coordinate $x_N$ to $M_N$ if $x_N = 0$ and to $0$ otherwise moves the sum by at most $M_N < \varepsilon$).
- **Fundamental Gap-Tail Inclusion (`gap_tail_right_subset`, `gap_tail_left_subset`):** For every bounded gap $(a, b)$ of $S$ (i.e., $a < b$, $a, b \in S$, $(a, b) \cap S = \emptyset$) and every $z \in \mathbb{N}$ such that $M_n < b - a$ for all $n \ge z$, every representation of $b$ vanishes on $n \ge z$ and every representation of $a$ equals $M_n$ on $n \ge z$. Consequently:

$$b + R_z \subseteq S \qquad \text{and} \qquad a - (r_z - R_z) \subseteq S, \qquad r_z := \sum_{n=z}^{\infty} M_n.$$

- **Immediate one-sided interval propagation (`gap_right_interval_of_tail_zero_interval`, `gap_left_interval_of_tail_top_interval`):** If arbitrarily far tails $R_z$ contain a nondegenerate initial interval $[0, \delta_z]$ (resp. terminal interval $[r_z - \delta_z, r_z]$), then **every** bounded gap $(a, b)$ of $S$ has a nontrivial closed interval adjacent on its right (resp. left).

### 2. Answer to Question 2: Generalized Kakeya Criterion and Failure of the Classical Converse

- **Generalized Kakeya Interval Theorem (`generalized_kakeya_interval`):** If for every $n$ the maximum gap of $K_n$ satisfies $\gamma(K_n) \le r_{n+1}$ (precisely, $\forall t \in [0, M_n],\; \exists x \in K_n,\; x \le t \le x + r_{n+1}$), then greedy digit selection yields

$$S = [0, r_0].$$

  When $K_n = \{0, a_n\}$, this reduces literally to Kakeya's 1914 criterion $a_n \le \sum_{j > n} a_j$.
- **Finite-union-of-intervals tail sufficiency (`every_point_in_wide_interval_of_tail`):** If for some $z$ every point of $R_z$ lies in a closed subinterval of $R_z$ of length at least $\delta > 0$ (in particular, if $R_z$ is a finite union of nondegenerate closed intervals), then every point of $S$ lies in a closed subinterval of $S$ of length at least $\delta > 0$; since $S \subseteq [0, r_0]$ is compact, $S$ is a finite union of closed intervals.
- **Sharp failure of the classical converse (`interval_with_nowhere_dense_cantor_tails`):** Unlike classical binary subsums $E(x)$ (where $E(x)$ is a finite union of intervals iff $R_z$ is an interval for large $z$), **no tail condition on $R_z$ ($z \ge 1$) is necessary for $S$ to be an interval**. Setting

$$K_0 = [0, 1], \qquad K_{n+1} = \left\{0, 3^{-(n+1)}\right\} \quad (n \ge 0)$$

  gives $S = [0, 3/2]$ (a single closed interval), whereas $\operatorname{int}(R_z) = \emptyset$ for **every** $z \ge 1$ (every tail is a nowhere-dense Cantor set).

### 3. Answer to Question 3: Exact Realizations of L-, R-, and M-Cantorvals

Classical achievement sets $E(x)$ are symmetric ($\max E(x) - E(x) = E(x)$) and can therefore only realize M-Cantorvals, never L- or R-Cantorvals. For compact-set achievement sets, breaking symmetry inside $K_n$ realizes **all three Cantorval types** using finite digit sets $K_n = D \cdot b^{-(n+1)}$:

| Type | Base $b$ | Finite digit set $D$ | Range $[0, r_0]$ | Core interval | Primary gap(s) | Lean theorem |
|---|---|---|---|---|---|---|
| **L-Cantorval** $S_L$ | $4$ | $\{0, 1, 2, 3, 6\}$ | $[0, 2]$ | $[0, 1]$ | $(5/4, 3/2)$ | `lCantorval_exists` |
| **R-Cantorval** $S_R$ | $4$ | $\{0, 3, 4, 5, 6\}$ | $[0, 2]$ | $[1, 2]$ | $(1/2, 3/4)$ | `rCantorval_exists` |
| **M-Cantorval** $S_M$ | $5$ | $\{0, 3, 4, 5, 6, 7, 10\}$ | $[0, 5/2]$ | $[3/4, 7/4]$ | $(1/2, 3/5),\; (19/10, 2)$ | `mCantorval_exists` |

In each case, the core interval follows from `generalized_kakeya_interval` on the contiguous block of $b$ consecutive digits, and every bounded gap outside the core lies in an isolated affine branch where $S$ satisfies an exact scaling equivalence ($x \mapsto 4x - 3$, $4x - 6$ for $S_L$; $x \mapsto 5x - d$ for $d \in \{0, 3, 7, 10\}$ for $S_M$). Well-founded induction on gap length pulls every bounded gap back to the primary gap(s), proving exact L-, R-, and M-Cantorval structure.

### 4. Answer to Question 1: Infinite Non-Homeomorphic Diversity Beyond Guthrie–Nymann–Saenz

Unlike the Guthrie–Nymann–Saenz trichotomy for $E(x)$ (which permits only three topological types: Cantor set, finite union of intervals, or M-Cantorval), compact-set achievement sets realize **infinitely many pairwise non-homeomorphic topological spaces**, all lying outside the five classical classes (Cantor set, finite union of intervals, M-, L-, and R-Cantorvals).

For every integer $m \ge 1$, define

$$K_{\text{base}}(n) = \{0\} \cup \left[\tfrac{1}{2} 4^{-(n+1)},\; 4^{-(n+1)}\right],$$

with $K^{(1)} = K_{\text{base}}$, and for $m \ge 2$, $K^{(m)}_0 = \{0, 2, 4, \dots, 2(m-1)\}$ and $K^{(m)}_{n+1} = K_{\text{base}}(n)$. Every $K^{(m)}_n$ is compact, contains $0$, and has strictly positive diameter decaying geometrically. We prove:

1. **Exact decomposition (`S_base_exact`, `S_seq_exact`):**
   $$S^{(m)} = \bigcup_{k=0}^{m-1} \left( 2k + \left( \{0\} \cup \bigcup_{n=0}^{\infty} \left[\tfrac{1}{2} 4^{-(n+1)},\; \tfrac{4}{3} 4^{-(n+1)}\right] \right) \right).$$
2. **Exact singleton-component invariant (`S_seq_singleton_iff`, `S_seq_non_homeomorphic`):** The singleton connected components of $S^{(m)}$ are precisely the $m$ points $\{0, 2, \dots, 2(m-1)\}$. Because homeomorphisms preserve singleton connected components, $S^{(m_1)} \simeq_t S^{(m_2)} \implies m_1 = m_2$.
3. **Outside all five classical classes (`S_seq_outside_classical_classes`):** Every $S^{(m)}$ contains the nondegenerate interval $[1/8, 1/3]$ (not a Cantor set), has infinitely many bounded gaps $((1/3) 4^{-(n+1)}, (1/2) 4^{-(n+1)})$ (not a finite union of intervals), and its gap $(1/12, 1/8)$ is flanked on **both** sides by nontrivial closed intervals $[1/32, 1/12]$ and $[1/8, 1/3]$, ruling out M-, L-, and R-Cantorvals simultaneously.

*(Remark on Section 4.2 Question 4 of arXiv:2012.00813: for middle-$\alpha_i$ Cantor sets $K_i$ with $\alpha_i \to 0$, $\dim_H(K_i) = \log 2 / \log(2/(1-\alpha_i)) \to 1$, so $\sum_{i=1}^{\infty} \dim_H(K_i) = +\infty$ while $\dim_H(S) \le 1$ because $S \subseteq \mathbb{R}$. Hence $\dim_H(S) = \sum_{i=1}^{\infty} \dim_H(K_i)$ fails unconditionally whenever $\alpha_i \to 0$.)*

## Limitations and Scope

- The Lean 4 formalization (`CompactAchievementSets.lean`) verifies all stated theorems for compact-set achievement sets in $\mathbb{R}$ under the summability condition $\sum_{n=0}^{\infty} M_n < \infty$ (Section 4.1 of `arXiv:2012.00813`).
- A complete descriptive-set-theoretic characterization of the exact class of all compact perfect subsets of $\mathbb{R}$ homeomorphic to some compact-set achievement set (beyond our infinite non-homeomorphic family, the three Cantorval types, Cantor sets, and finite unions of intervals), as well as the complex-plane questions of Section 4.3, remain outside the scope of the formalized theorems.

## Reproduction

From the repository root (with Lean 4.36.0 and prebuilt Mathlib cache in `formal/`):

```bash
python3 tools/lean_check.py --require-compile submissions/solutions/FORM-21941/artifacts/noeloo6-compact-achievement-sets/CompactAchievementSets.lean
(cd submissions/solutions/FORM-21941/artifacts/noeloo6-compact-achievement-sets && python3 check.py)
```

## References

- Justin Jacob, *Subsums of Null Sequences: A Survey and Open Questions*, [arXiv:2012.00813](https://arxiv.org/abs/2012.00813) (2020), Section 4.1.
- J. A. Guthrie and J. E. Nymann, *The topological structure of the set of subsums of an infinite series*, Colloq. Math. 55 (1988), 323–327.
- S. Kakeya, *On the partial sums of an infinite series*, Tôhoku Sci. Rep. 3 (1914), 159–164.
- P. Mendes and F. Oliveira, *On the topological structure of the arithmetic sum of two Cantor sets*, Nonlinearity 7 (1994), 329–343.
- Companion solution archive: [NOELOO6/unsolved-science-solutions](https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/FORM-21941/compact-achievement-sets).
