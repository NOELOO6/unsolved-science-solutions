# Monotonicity of Generator Bias for Nilpotent, Pronilpotent, and Coprime Product Groups, and an Exact Combinatorial Barrier (`FORM-20745`)

## Problem Statement

This milestone addresses **Question 1** of Eleonora Crestani and Andrea Lucchini, *Bias of group generators in finite and profinite groups: known results and open problems*, *International Journal of Group Theory* **4**, no. 2 (2015), pp. 49–67 (`https://doi.org/10.22108/ijgt.2015.9895`, Unsolved Science ID `FORM-20745`).

For a finite group $G$ and an integer $t \ge d(G)$ (where $d(G)$ is the minimum number of generators of $G$), let $Q_{G, t}$ be the probability distribution of the first entry $g_1$ of a uniformly random generating $t$-tuple $(g_1, \dots, g_t) \in G^t$, let $U_G$ be the uniform distribution on $G$, and let
$$\beta_t(G) := d_{\mathrm{TV}}(Q_{G, t}, U_G) = \frac{1}{2} \sum_{g \in G} \left|Q_{G, t}(g) - \frac{1}{|G|}\right| = \frac{1}{2|G|} \sum_{g \in G} |\sigma_{G, t}(g) - 1|,$$
where $\sigma_{G, t}(g) = |G| Q_{G, t}(g) = P_G(g, t-1)/P_G(t)$.

Crestani and Lucchini prove eventual monotonicity for sufficiently large $t$ (Proposition 1) and demonstrate via Table 1 ($G = C_{15}$, $g$ of order $3$) that $\sigma_{G, t}(g)$ fails to be pointwise monotone in $t$ ($15/16 < 1 < 405/403 < 837/832 > 94770/94501$), posing:

> **Question 1 (Section 2, p. 53):** *Is it true that $\beta_{t_1}(G) \le \beta_{t_2}(G)$ whenever $t_1 \ge t_2 \ge d(G)$?*

### Main Contributions Verified in Lean 4.36

All theorems below are formalized with zero `sorry` and standard axioms only in [`GeneratorBiasMonotonicity.lean`](GeneratorBiasMonotonicity.lean):

1. **Affirmative Resolution of Question 1 for ALL Finite Nilpotent Groups and ALL Finitely Generated Pronilpotent Groups (`finite_nilpotent_exists_kernel`, `finite_nilpotent_question1`, `pronilpotent_question1`):**
   - For **every** finite nilpotent group $G$ and **every** $t_1 \ge t_2 \ge d(G)$ (stated intrinsically as `0 < phiCount G t₂`), we construct an explicit **doubly stochastic Markov kernel** $K$ on $G$ such that $K(Q_{G, t_2}) = Q_{G, t_1}$ and $K(U_G) = U_G$.
   - This immediately yields **$\beta_{t_1}(G) \le \beta_{t_2}(G)$** for all finite nilpotent groups (including the survey's motivating example $C_{15}$, whose Table 1 pointwise non-monotonicity is also verified in `table1_C15_sigma_nonmonotone`) and extends via supremum over finite nilpotent quotients (Proposition 5) to **all finitely generated pronilpotent groups** (`pronilpotent_question1`).
   - **Stronger $f$-Divergence Monotonicity (`finite_nilpotent_fDiv_monotone`):** Because $K$ is doubly stochastic, by Jensen's inequality (`DoublyStochasticKernel.fDiv_apply_le`), **every convex $f$-divergence** from uniform decreases monotonically in $t$:
     $$\sum_{g \in G} f\bigl(\sigma_{G, t_1}(g)\bigr) \le \sum_{g \in G} f\bigl(\sigma_{G, t_2}(g)\bigr)$$
     for every convex $f : [0, \infty) \to \mathbb{R}$ (covering total variation, KL-divergence, $\chi^2$-divergence, Hellinger distance, and all $L^p$ norms).

2. **Coprime Product Closure & Non-Nilpotent Exact Cases:**
   - **Coprime Product Factorization & Closure (`genDist_prod_of_coprime`, `genDist_pi_of_coprime`, `coprime_prod_kernel_monotone`):** For finite groups of pairwise coprime orders (not necessarily nilpotent), $Q_{\prod G_i, t} = \bigotimes_i Q_{G_i, t}$, and the class of groups admitting uniform-preserving doubly stochastic monotonicity kernels is closed under coprime direct products via tensor products of kernels (`DoublyStochasticKernel.tensorProd`, `DoublyStochasticKernel.piProd`).
   - **Frattini Invariance (`bias_quotient_frattini`, `liftQuotientKernel`):** Formalizes Corollary 4 of Crestani–Lucchini ($\beta_t(G) = \beta_t(G / \Phi(G))$) for all finite groups and shows that any doubly stochastic kernel on $G / \Phi(G)$ lifts to $G$.
   - **Non-Nilpotent Exact Monotonicity (`frobenius_bias_strict_anti`, `sym4_bias_strict_anti`):** Verifies strict monotonicity of $\beta_t$ for Section 9 Frobenius groups $C_{p^a} \rtimes C_q$ and $\mathrm{Sym}(4)$ (with $\mathrm{Alt}(5)$ also verified in `check.py`).

3. **Exact Combinatorial Barrier Theorems (`barrier_K4_K33`, `barrier_pointed_algebraic`):**
   - Viewing group generation as the upward-closed set system $\mathcal{U}_G = \{S \subseteq G : \langle S \rangle = G\}$ (subsets not contained in any maximal subgroup), one might ask whether Question 1 holds for all finite upward-closed generating systems. We **disprove** this combinatorial generalization in two sharp ways:
     - On $10$ elements, the $3$-regular upward-closed system $K_4 \sqcup K_{3,3}$ satisfies **$\beta_2 = 0 < \frac{12}{545} = \beta_3$** (`barrier_K4_K33`).
     - Even requiring an **isolated identity element** $0$ (lying in no generating pair, mirroring $1 \in G$ in every non-cyclic group), the pointed family $H_m = K_{m+1} \sqcup K_{m,m} \sqcup \{0\}$ on $n = 3m + 2$ elements satisfies $\beta_2(H_m) = \frac{1}{3m + 2} < \beta_3(H_m)$ for **all $m \ge 10$** (`barrier_pointed_algebraic`, with explicit witness $\frac{1}{32} < \frac{223}{6240}$ at $m = 10$ in `barrier_pointed_m10_numbers`).
   - Thus any proof of Question 1 for arbitrary finite groups **must** exploit genuine group-theoretic structure beyond the lattice of maximal subsets.

---

## Method

### 1. Tensor-Product Depolarizing Markov Kernel for Nilpotent Groups

For a finite elementary abelian $p$-group $E = (\mathbb{F}_p)^d$ ($1 \le d \le t$):
1. Counting surjective linear maps $\mathbb{F}_p^t \to \mathbb{F}_p^d$ via row-space duality (`span_range_eq_top_iff_rows_linearIndependent`, `card_linearIndependent_zmod`) yields $\phi_E(t) = \prod_{j=0}^{d-1}(p^t - p^j)$ (`phiCount_elemAbelian`).
2. Using $\phi_E(1, t-1) = \phi_E(t-1)$ and $\mathrm{GL}_d(\mathbb{F}_p)$-transitivity on nonzero vectors (`exists_linearEquiv_send_nonzero`), we obtain exact closed forms (`elemAbelian_genDist_eq`):
   $$Q_{E, t}(1) = \frac{p^t - p^d}{p^d(p^t - 1)}, \qquad Q_{E, t}(g) = \frac{p^t}{p^d(p^t - 1)} \quad (g \neq 1).$$
3. Consequently, for any $t_1 \ge t_2 \ge d$, the **depolarizing doubly stochastic Markov kernel**
   $$K_\lambda(x, y) := \lambda \delta_{x, y} + \frac{1 - \lambda}{p^d}, \qquad \lambda := \frac{p^{t_2} - 1}{p^{t_1} - 1} \in (0, 1]$$
   satisfies $K_\lambda(Q_{E, t_2}) = Q_{E, t_1}$ identically (`elemAbelian_depolarizing_kernel`).
4. For an arbitrary finite $p$-group $P$, every maximal subgroup is normal of index $p$, so $P / \Phi(P)$ is elementary abelian (`pGroup_frattini_quotient_equiv`), and lifting $K_\lambda$ through `liftQuotientKernel` produces a doubly stochastic kernel on $P$ (`pGroup_exists_kernel`).
5. For an arbitrary finite nilpotent group $G$, decomposing $G \cong \prod_{p \mid |G|} P_p$ into its pairwise-coprime normal Sylow subgroups (`Group.isNilpotent_of_finite_tfae`), using `genDist_pi_of_coprime`, and taking the tensor product `DoublyStochasticKernel.piProd` yields an explicit doubly stochastic kernel on $G$ mapping $Q_{G, t_2} \mapsto Q_{G, t_1}$ (`finite_nilpotent_exists_kernel`).

### 2. Combinatorial Barrier via Triangle-Regularity Asymmetry

In any $r$-regular graph $H$ on $n$ vertices, every vertex has $r$ good ordered pairs, so $Q_2$ is uniform ($\beta_2 = 0$). At $t = 3$, the number of bad ordered pairs $(u, w)$ for a fixed $v$ depends linearly on the number of edges inside the non-neighborhood $V \setminus N[v]$, which varies with the triangle count of $v$. Taking $K_4 \sqcup K_{3,3}$ (or $K_{m+1} \sqcup K_{m,m} \sqcup \{0\}$ to include an isolated identity element) produces $\beta_2 < \beta_3$.

---

## Limitations

- **General non-nilpotent finite groups (Question 1):** Our kernel theorem establishes Question 1 (and all convex $f$-divergence monotonicity) for all finite nilpotent groups, all finitely generated pronilpotent groups, and coprime direct products of kernel-monotone groups; whether $\beta_{t_1}(G) \le \beta_{t_2}(G)$ holds for **every** arbitrary non-nilpotent finite group remains open.
- **Profinite PFG vs. PUG equivalence (Question 2, p. 62):** Question 2 of Crestani and Lucchini (whether every positively unbiased generated profinite group is positively finitely generated) is not addressed here and remains open.
- **Pointed barrier `H_m` for $m \ge 10$:** In `GeneratorBiasMonotonicity.lean`, `barrier_K4_K33` proves the exact `biasSys` definition directly on `Fin 10`, while `card_adjPointed` and `barrier_pointed_algebraic` prove the exact degree counts and algebraic closed-form inequality $\beta_2(H_m) = \frac{1}{3m+2} < \beta_3(H_m)$ for all $m \ge 10$ (with brute-force triple-count cross-checks at $m = 2, 3, 4, 10$ in `check.py`).

---

## Reproduction

1. **Lean 4.36 verification & kernel recheck:**
   ```bash
   python3 tools/lean_check.py --require-compile --require-kernel-recheck \
     solutions/FORM-20745/generator-bias-monotonicity/GeneratorBiasMonotonicity.lean
   ```
2. **Exact Python verification (standard library only):**
   ```bash
   python3 solutions/FORM-20745/generator-bias-monotonicity/check.py
   ```

---

## References

1. E. Crestani and A. Lucchini, *Bias of group generators in finite and profinite groups: known results and open problems*, *International Journal of Group Theory* **4**, no. 2 (2015), pp. 49–67. DOI: `https://doi.org/10.22108/ijgt.2015.9895` (Unsolved Science ID `FORM-20745`).
2. L. Babai and I. Pak, *Strong bias of group generators: an obstacle to the "product replacement algorithm"*, *Journal of Algorithms* **50**, no. 2 (2004), 215–231.
3. E. Crestani and A. Lucchini, *The generating graph of finite soluble groups*, *Israel Journal of Mathematics* **198** (2013), 63–74.
4. P. Hall, *The Eulerian functions of a group*, *Quarterly Journal of Mathematics* **7** (1936), 134–151.
