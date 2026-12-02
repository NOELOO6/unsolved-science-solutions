# Complete Classification of the Yang–Chen–Shi / Rabago Product-Type Difference System (`FORM-21828`)

## Problem Statement

This contribution addresses the open question of Yang, Chen, and Shi (*Acta Math. Univ. Comenianae* **80**(1), 2011, 63–70) and the subsequent paper:

> Julius Fergy T. Rabago, *On an Open Question Concerning Product-Type Difference Equations*, *Iranian Journal of Science and Technology, Transactions A: Science* **41** (2017), 1139–1145 (`arXiv:1511.00359`), DOI: `10.1007/s40995-017-0427-2`.

For positive integers $1 \le p < q$ and nonzero real parameters $a, b \in \mathbb{R} \setminus \{0\}$, consider the nonlinear product-type system of difference equations

$$x_n = \frac{a}{y_{n-p}}, \qquad y_n = \frac{b\, y_{n-p}}{x_{n-q}\, y_{n-q}} \qquad (n \ge q)$$

with nonzero real initial values $x_0, \dots, x_{q-1}, y_0, \dots, y_{q-1} \in \mathbb{R} \setminus \{0\}$. Yang, Chen, and Shi settled the odd-$p$ case and asked for the dynamical behavior when $p$ is even. Rabago (`arXiv:1511.00359`) claimed in Theorem 1(i) and Theorem 1(iii) that whenever $p$ is even and $p / \gcd(p, q)$ is even (including $\gcd(p, q) = 1$, i.e. $q$ odd), every positive solution for $b = a$ is non-periodic and has an exponentially diverging subsequence "irrespective of the choice of positive initial values."

## Main Results

All theorems below are formally verified in Lean 4 (`ProductDifferenceClassification.lean`, zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]` only) and independently checked with exact rational arithmetic (`check.py`):

Let $d = \gcd(p, q)$, $s = p / d$, $t = q / d$, $M = \mathrm{lcm}(p, q) = s q = t p$, $W_n = x_n x_{n-q}$, and define the exact multiplicative invariant

$$\Gamma(n) = \prod_{j=0}^{s-1} W_{n + (j + 1) q}^{(-1)^j}, \qquad \rho(n) = \Gamma(n)^{-1} \in \mathbb{R}^\times.$$

1. **Exact Closed-Form Evolution for $s = p / \gcd(p, q)$ Odd (`odd_s_closed_form`, `odd_s_periodic_of_abs_eq`, `odd_s_asymptotics_lt`, `odd_s_asymptotics_gt`, `two_mul_lcm_eq_lcm_two_of_odd_s`):**
   - For every nonzero real solution (positive or signed), every $n \ge q - p$, and every $k \in \mathbb{N}$,
     $$x_{n + 2kM} = (a / b)^{kt}\, x_n, \qquad y_{n + 2kM} = (b / a)^{kt}\, y_n.$$
   - When $|a| = |b|$, every solution is eventually periodic with period dividing $2M = \mathrm{lcm}(p, 2q)$ if $(a/b)^t = 1$ (including $a = b$), and dividing $4M$ in all cases (including $a = -b$ with $t$ odd).
   - When $|a| < |b|$ (resp. $|a| > |b|$), $|x_{r + 2kM}| \to 0$ and $|y_{r + 2kM}| \to \infty$ (resp. $|x_{r + 2kM}| \to \infty$ and $|y_{r + 2kM}| \to 0$) geometrically along every residue class modulo $2M = \mathrm{lcm}(p, 2q)$, correcting the misprint `m = gcd(p, 2q)` in Rabago's Theorems 2 and 3 (and the Appendix misprint $A = \ln(c / 2p)$ vs. $\frac{\ln c}{2p}$).

2. **Exact Closed-Form Evolution and Necessary-and-Sufficient Periodicity Criterion for $s = p / \gcd(p, q)$ Even (`even_s_closed_form`, `even_s_rho_mul_shift_d`, `even_s_periodic_iff`, `even_s_diverging_and_decaying`):**
   - For every nonzero real solution, every $n \ge q - p$, and every $k \in \mathbb{N}$,
     $$x_{n + kM} = \rho(n)^k\, x_n, \qquad y_{n + kM} = \rho(n)^{-k}\, y_n,$$
     with $\rho(n + p) = \rho(n)$, $\rho(n + M) = \rho(n)$, and the exact step-$d$ duality
     $$\rho(n)\,\rho(n + d) = (a / b)^t.$$
   - **Necessary and sufficient criterion (`even_s_periodic_iff`):** A nonzero real solution is eventually periodic **if and only if** $|a| = |b|$ **and** $|\rho(r)| = 1$ for every $r \in \{q, \dots, q + d - 1\}$ (a codimension-$d$ invariant hypersurface in initial-condition space).
   - Whenever $|a| = |b|$ and $|\rho(r)| \neq 1$ for some $r \ge q$, the step-$d$ duality $|\rho(r)|\,|\rho(r + d)| = 1$ forces $\{|x_n|\}$ to simultaneously contain both an exponentially diverging subsequence ($\to \infty$) and an exponentially decaying subsequence ($\to 0$).

3. **Explicit Positive Counterexamples Refuting Rabago Theorem 1(i) and 1(iii) (`refute_rabago_thm1_constant`, `refute_rabago_thm1_two_periodic`, `refute_rabago_p2_q3_six_periodic`):**
   - **Universal constant counterexample:** For every $1 \le p < q$ and every $a = b > 0$, $(x_n, y_n) = (\sqrt{a}, \sqrt{a})$ is a strictly positive 1-periodic solution.
   - **Universal non-constant 2-periodic family:** For every even $p \ge 2$, every $q > p$ (covering both $\gcd(p, q) = 1$ and $\gcd(p, q) > 1$ with $p / \gcd(p, q)$ even), every $a = b > 0$, and every $r > 0$ with $r \neq 1$, the sequence $x_n = r$ ($n$ even), $1$ ($n$ odd) and $y_n = a / r$ ($n$ even), $a$ ($n$ odd) is a strictly positive, non-constant 2-periodic solution.
   - **Flagship 6-periodic counterexample:** For $p = 2, q = 3, a = b = 1$ (Figures 1–2 of Rabago), initial data $(x_0, x_1, x_2) = (2, 6, 3)$, $(y_0, y_1, y_2) = (1, 1, 1)$ yields the exact non-constant 6-periodic positive orbit $x_{3..8} = (1, 1, 2, 6, 6, 3)$.

4. **Mixed Diverging/Decaying Dynamics for $|a| \neq |b|$ and $s$ Even (`even_s_mixed_witness_p2_q3`):**
   - When $s$ is even and $|a| \neq |b|$, no solution is ever eventually periodic, and unlike the odd-$s$ case, diverging and decaying subsequences can coexist in $\{x_n\}$: for $p = 2, q = 3, a = 2, b = 1$ ($a/b = 2 > 1$) with initial data $(1, 100, 1; 1, 1, 1)$, we have $\rho(4) = 400 > 1$ and $\rho(3) = 1/50 < 1$ (with $400 \cdot (1/50) = 8 = 2^3$), so $x_{4 + 6k} = 2 \cdot 400^k \to \infty$ while $x_{3 + 6k} = 2 \cdot (1/50)^k \to 0$.

## Method

Rather than passing through logarithms and complex roots of the characteristic polynomial $(\lambda^p - 1)(\lambda^q + 1)$ (which restricts to positive solutions and obscures the double-root projection), we work directly in the multiplicative group $\mathbb{R}^\times$:
1. Eliminating $y_n = a / x_{n+p}$ yields $W_{n + p} = (a / b)\, W_n$ for $W_n = x_n x_{n-q}$ (`W_step`, `W_shift_mul`).
2. The alternating telescoping product `alternating_W_prod` evaluates $\Gamma(n)$ directly as $x_{n+M} x_n$ ($s$ odd) or $x_n / x_{n+M}$ ($s$ even), while shifting by $M = t p$ multiplies $\Gamma$ by $(a/b)^t$ ($s$ odd) or $1$ ($s$ even) (`Gamma_shift_lcm`).
3. For $s$ even, peeling the boundary factors of $\Gamma(n) \Gamma(n + q)$ yields $\rho(n) \rho(n + q) = (a / b)^t$ (`even_s_rho_mul_shift_q`), and Bézout's identity $v q = u p + d$ with $v$ odd upgrades this to the exact step-$d$ duality $\rho(n) \rho(n + d) = (a / b)^t$ (`even_s_rho_mul_shift_d`).

## Limitations and Scope

- The theorems cover all positive integer pairs $1 \le p < q$, all nonzero real parameters $a, b \in \mathbb{R} \setminus \{0\}$, and all nonzero real initial conditions for System (1) (extending beyond Rabago's restriction to positive initial values and $b = a$).
- The boundary case $p = q$ (or $p > q$) and generalized systems with arbitrary exponents or non-constant coefficients are outside the scope of System (1) as studied by Yang–Chen–Shi and Rabago.
- While we characterize eventual periodicity and exact step-$M$ / step-$2M$ geometric evolution for all $(p, q, a, b)$, we do not compute the minimal (primitive) period of every periodic orbit in terms of the initial vector; our period bounds ($M$, $2M$, $4M$) are exact upper bounds dividing the true period.

## Reproduction

Run the exact rational Python verification script (pure Python 3 standard library):

```bash
python3 check.py
```

Verify the Lean 4 proof with compilation, kernel recheck, and axiom audit (from the `unsolved-science` repository root):

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck <path/to/ProductDifferenceClassification.lean>
```

Expected outputs:
- `check.py` prints `ALL CHECKS PASSED` with exit code `0`.
- `lean_check.py` reports `[PASS]` with zero `sorry`, `leanchecker` kernel recheck PASS, and only standard axioms `[propext, Classical.choice, Quot.sound]`.

## References

1. J. F. T. Rabago, *On an Open Question Concerning Product-Type Difference Equations*, *Iranian Journal of Science and Technology, Transactions A: Science* **41** (2017), no. 4, 1139–1145. DOI: `10.1007/s40995-017-0427-2`, `arXiv:1511.00359`.
2. Y. Yang, L. Chen, and Y.-G. Shi, *On solutions of a system of rational difference equations*, *Acta Mathematica Universitatis Comenianae* **80** (2011), no. 1, 63–70.
3. B. D. Iričanin and W. Liu, *On a higher-order difference equation*, *Discrete Dynamics in Nature and Society* (2010), Article ID 891564, 6 pp.
4. A. Y. Özban, *On the system of rational difference equations $x_n = a/y_{n-3}$, $y_n = b y_{n-3}/(x_{n-q} y_{n-q})$*, *Applied Mathematics and Computation* **188** (2007), no. 1, 833–837.
