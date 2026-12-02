# Exact Closed Form and Asymptotics for Djakov–Mityagin Question 6 (`FORM-21885`)

## Problem Statement

This contribution addresses **Question 6** (and verifies **Eq. (26)**) of:

> Plamen Djakov and Boris Mityagin, *Combinatorial Identities Related to Eigenfunction Decompositions of Hill Operators: Open Questions*, *Integral Equations and Operator Theory* **73** (2012), 149–155 (`arXiv:1210.0835`), DOI: `10.1007/s00020-012-2016-2`.

For $n \in \mathbb{N}$ and step set $F = \{-2, +4\}$ ($R = 1, S = 2$ in Section 6), let $X_n(\kappa)$ denote the set of all admissible walks $x = (x(1), \dots, x(\nu + 1))$ from $-n$ to $+n$ using $\kappa$ negative steps (`-2`) and $q = (n + \kappa)/2$ positive steps (`+4`) whose intermediate vertices $j(t) = -n + \sum_{i=1}^t x(i)$ ($1 \le t \le \nu$) satisfy $j(t) \neq \pm n$. Each walk carries the weight

$$h_1(x) = \prod_{t=1}^{\nu} \frac{1}{n^2 - j(t)^2}, \qquad B_\kappa(n) = \sum_{x \in X_n(\kappa)} h_1(x).$$

For odd $n = 2m + 1$, $X_{2m+1}(\kappa) = \emptyset$ when $\kappa$ is even, and $B_1(2m + 1) = 0$ for all $m \ge 1$ (Eq. (26)). **Question 6 (p. 5)** asks to find an asymptotic formula for $B_3(2m + 1)$, or at least establish that for some absolute constant $C > 0$,

$$|B_3(2m + 1)| \ge \frac{C^m}{m!} \qquad \text{(Eq. (27))},$$

motivated by the basisness question for root functions of the antiperiodic Hill operator $Ly = -y'' + (a e^{-2ix} + b e^{4ix})y$ on $[0, \pi]$.

## Main Results

All theorems below are formally verified in Lean 4 (`DjakovMityaginWalks.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and independently checked with exact rational arithmetic (`check.py`):

1. **Exact Step-Count Constraint and Parity Vanishing (`admissible_length_eq`, `XWalkFinset_even_kappa_empty`):**
   Any admissible walk in $X_n(\kappa)$ of length $L$ satisfies $2(L - \kappa) = n + \kappa$, so $X_{2m+1}(2k) = \emptyset$, $L = m + 2$ for $\kappa = 1$, and $L = m + 5$ for $\kappa = 3$.

2. **Stage-1 Telescoping and Proof of Eq. (26) (`leftSum'_closed`, `B1_eq_zero`, `B1_zero_val`):**
   In the shifted vertex coordinate $k = (j + n)/2$ with $w(k) = (k(2m + 1 - k))^{-1}$, we prove by induction on $b$ that for every $m \ge 1$ and $0 \le b \le m + 1$,
   $$\sum_{a=0}^{b} \left(\prod_{i=1}^{a} w(2i)\right)\left(\prod_{i=a}^{b-1} w(2i - 1)\right) = \frac{(m + 1 - b)(2b - 1)(2b - m)}{m(m + 1)} \prod_{i=1}^{b} w(2i).$$
   Setting $b = m + 1$ immediately yields $B_1(2m + 1) = 0$ for every $m \ge 1$ (alongside the boundary case $B_1(1) = -1/4$).

3. **Exact Closed-Form Formula for $B_3(2m + 1)$ (`B3_closed_form`, `B3_m0`, `B3_m1`, `B3_pos`):**
   For every integer $m \ge 2$,
   $$B_3(2m + 1) = \frac{3(m + 2)}{2^{2m + 11}\, m^3 (m + 1)^3\, (2m - 1)(2m + 3)\, (2m - 1)!} > 0,$$
   with exact boundary values $B_3(1) = \frac{1}{36864}$ ($m = 0$) and $B_3(3) = \frac{1}{2949120}$ ($m = 1$).

4. **Exact Asymptotics and Refutation of Literal Eq. (27) (`B3_asymptotic_tendsto`, `B3_refutes_literal_eq27`):**
   - As $m \to \infty$,
     $$\frac{B_3(2m + 1)}{\dfrac{3}{2^{13}\, m^7\, 4^m\, (2m - 1)!}} \longrightarrow 1.$$
   - Because $(2m - 1)! \ge m!\, m^{m - 1}$ grows super-exponentially faster than $C^m m!$, the literal lower bound $|B_3(2m + 1)| \ge C^m / m!$ of Eq. (27) is **false** for every $C > 0$: for every $C > 0$, there exists $M$ such that $|B_3(2m + 1)| < C^m / m!$ for all $m \ge M$.

5. **Sharp $(2m)!$-Scale Lower Bound and Spectral-Ratio Decay (`B3_sharp_two_m_factorial_lower_bound`, `spectral_ratio_tendsto_zero`):**
   - For every $m \ge 2$, $B_3(2m + 1) \ge (1 / 2000)^m / (2m)!$.
   - Even though literal Eq. (27) fails at the $m!$ scale, the exact $(2m)!$-scale lower bound still dominates the competing antiperiodic term $|\beta_{2m+1}^-(0)| \asymp |a|^{2m+1} / (4^{2m} [(2m)!]^2)$ from Djakov–Mityagin (`arXiv:1210.3907`, Proposition 17): for every $a \neq 0$ and $b \neq 0$,
     $$\frac{|a|^{2m+1} / \bigl(4^{2m} [(2m)!]^2\bigr)}{|a|^3 |b|^{m+2} B_3(2m + 1)} \longrightarrow 0 \qquad (m \to \infty).$$

## Method

1. **Exact Walk-to-Triple Bijection (`walk3_admissible_iff`, `exists_unique_walk3_of_mem`, `walk3_injective`):**
   Any walk in $X_{2m+1}(3)$ has $3$ steps of $-2$ and $m + 2$ steps of $+4$, uniquely encoded by $0 \le a \le b \le c \le m + 2$ (the counts of $+4$ steps preceding the three $-2$ steps). Using the exact vertex formula `vertex_eq_of_neg_count`, we prove that admissibility holds if and only if $(a, b, c) \in \{(0, 0, 0), (m + 2, m + 2, m + 2)\}$ or $2 \le b \le m$ (with arbitrary $0 \le a \le b \le c \le m + 2$).
2. **Symmetric Factorization (`B3_decomp`, `walk3_mid_weight`):**
   For $2 \le b \le m$, the vertex weight factors into an $a$-dependent left factor and a $c$-dependent right factor mapped to the same form under $k \mapsto 2m + 1 - k$. Applying `leftSum_closed` cancels both $(2b - 1)$ and $(m + 1 - b)$ cleanly, reducing the middle summand to
   $$U(m, b) = \frac{(2b - m)(m + 4 - 2b)}{4 m^2 (m + 1)^2}\, T(m, b), \qquad T(m, b) = \left(\prod_{i=1}^{b} w(2i)\right)\left(\prod_{i=1}^{m+2-b} w(2i)\right).$$
3. **Stage-2 Explicit Gosper Telescoping (`stage2_telescope_step`, `sum_U_eq_endpoints`):**
   We exhibit an explicit rational function $Q(m, b) = P_{\mathrm{num}}(m, b) / D_{\mathrm{den}}(m)$ of degree $5$ in $b$ (with denominator $12 m^3 (m + 1)^3 (m - 1)(m + 2)(2m - 1)(2m + 3)$) such that
   $$U(m, b) = Q(m, b)\, T(m, b) - Q(m, b - 1)\, T(m, b - 1)$$
   for all $2 \le b \le m$. Telescoping collapses $\sum_{b=2}^{m} U(m, b)$ to $Q(m, m) T(m, m) - Q(m, 1) T(m, 1)$. Using `prodWEven_m_eq_inv_factorial` ($\prod_{i=1}^m w(2i) = 1/(2m)!$) and adding the two boundary walks $2 \cdot \mathrm{boundaryWeight}(m)$ yields the closed form `B3_closed_form` via exact rational algebra. Notably, for $m \ge 5$, the middle sum is negative and cancels the two boundary terms to order $O(m^{-3})$, leaving the positive residual of order $\Theta(m^{-7} / (4^m (2m - 1)!))$.

## Limitations and Open Scope

- This milestone establishes an exact closed form, exact asymptotics, and a disproof/replacement of literal Eq. (27) for **Question 6**, and verifies **Eq. (26)** of Djakov–Mityagin (`arXiv:1210.0835`).
- The other open questions in the same paper — **Question 2** (general walk-sum polynomials $P_{m,n}(z)$ for $F_m$ beyond $m = 2$) and **Question 5** (the measure and exceptional set $W = \{z : C(z) = \infty\}$ for Eq. (19)) — remain open and are not addressed here.
- For the spectral application to antiperiodic Hill operators with $v(x) = a e^{-2ix} + b e^{4ix}$, we prove the combinatorial closed form for $B_3(2m + 1)$ and the resulting leading-term ratio decay (`spectral_ratio_tendsto_zero`); we do not formalize the analytic perturbation remainder estimates ($\kappa \ge 5$ walk sums or Lyapunov–Schmidt Criterion 3) needed to turn the leading term into an end-to-end operator-theoretic non-basis theorem.
- In a subsequent paper (*J. Funct. Anal.* 2013, `arXiv:1210.3907`), Djakov and Mityagin settled divergence of spectral decompositions for antiperiodic two-exponential potentials $v(x) = a e^{-2irx} + b e^{2isx}$ when $r, s$ are odd or $r = 1, s \ge 3$, leaving the $r = 1, s = 2$ antiperiodic case governed by $B_3(2m + 1)$ unaddressed.

## Reproduction

Run the exact rational Python verification script (pure Python 3 standard library):

```bash
python3 check.py
```

Verify the Lean 4 proof with compilation, kernel recheck, and axiom audit (from the `unsolved-science` repository root):

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck <path/to/DjakovMityaginWalks.lean>
```

Expected outputs:
- `check.py` prints `ALL CHECKS PASSED` with exit code `0`.
- `lean_check.py` reports `[PASS]` with zero `sorry`, `leanchecker` kernel recheck PASS, and only standard axioms `[propext, Classical.choice, Quot.sound]`.

## References

1. P. Djakov and B. Mityagin, *Combinatorial Identities Related to Eigenfunction Decompositions of Hill Operators: Open Questions*, *Integral Equations and Operator Theory* **73** (2012), 149–155. DOI: `10.1007/s00020-012-2016-2`, `arXiv:1210.0835`.
2. P. Djakov and B. Mityagin, *Divergence of spectral decompositions of Hill operators with two exponential term potentials*, *Journal of Functional Analysis* **265** (2013), no. 4, 660–685. `arXiv:1210.3907`.
3. P. Djakov and B. Mityagin, *Convergence of spectral decompositions of Hill operators with trigonometric polynomial potentials*, *Mathematische Annalen* **351** (2011), 509–540.
4. P. Djakov and B. Mityagin, *Criteria for existence of Riesz bases consisting of root functions of Hill and 1D Dirac operators*, *Journal of Functional Analysis* **263** (2012), 2300–2332. `arXiv:1106.5774`.
