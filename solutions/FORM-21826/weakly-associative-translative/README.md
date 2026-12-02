# Weakly Associative Translative and Homogeneous Functions (Matkowski 2025, `FORM-21826`)

## Problem Statement

This submission addresses the open questions posed in Janusz Matkowski, *Weakly associative functions and means — new examples and open questions*, *Aequationes Mathematicae* **99** (2025), 2581–2597 (`https://doi.org/10.1007/s00010-025-01228-8`, Unsolved Science ID `FORM-21826`).

A binary function $M : X^2 \to X$ is **weakly associative** if $M(M(x, y), x) = M(x, M(y, x))$ for all $x, y \in X$. Matkowski (2025) studies translative functions of order $r$ ($M(x + t, y + t) = M(x, y) + rt$, equivalently $M(x, y) = g(x - y) + ry$) and homogeneous functions of order $p$ ($M(tx, ty) = t^p M(x, y)$ on $(0, \infty)^2$), and formulates the following open questions:

1. **Section 7 / Remark 12 (pp. 2583, 2595–2596 — Equation (7) for $r \neq 1$):** Weak associativity of $M(x, y) = g(x - y) + ry$ is equivalent to the functional equation
   $$g\bigl(g(x - y) + ry - x\bigr) = g\bigl(-g(y - x) + (1 - r)x\bigr) + r g(y - x) + r(r - 1)x \qquad (x, y \in \mathbb{R}). \tag{7}$$
   Matkowski solves $r = 0$ (even $g$) and explicitly notes (*"No solutions are known if $r \notin \{0, 1\}$"*, p. 2583; *"If $r \notin \{0, 1\}$, we do not know the solutions of equation (4) [typo for (7)]"*, p. 2596).
2. **Problem 1 & Problem 2 (pp. 2593, 2595 — Equations (1) and (6) for order $1$):** Determine all (continuous) solutions of
   $$g\bigl(g(-t) + t\bigr) = g\bigl(-g(t)\bigr) + g(t) \quad (t \in \mathbb{R}) \tag{1}$$
   and its multiplicative counterpart $g(t g(1/t)) = g(t) g(1/g(t))$ on $(0, \infty)$ (Equation (6)), alongside Conjecture 1 (formal power series, p. 2586) and Conjecture 2 (continuous solutions of (1), p. 2593).

### Honest Scope & Attribution of Prior Work

Before claiming any novelty, we explicitly note that **two 2026 papers have already disproved Conjectures 1 and 2**:
- Amr Zakaria (*Aequationes Mathematicae* **100** (2026)) disproved **Conjecture 1** for formal power series / real-analytic functions.
- Tibor Kiss (*Aequationes Mathematicae* (2026)) disproved **Conjecture 2** by constructing non-piecewise-linear continuous solutions of Equation (1).

Accordingly, we claim **no priority** for disproving Conjecture 1 or Conjecture 2. Our **new, completely formalized contributions** (all verified in Lean 4.36 with zero `sorry` and standard axioms only in [`WeaklyAssociativeTranslative.lean`](WeaklyAssociativeTranslative.lean)) are:

1. **Complete General Resolution of Section 7 / Equation (7) for ALL $r \neq 1$ (zero regularity assumptions):**
   - Over **any** commutative ring $K$ in which $r - 1$ is a unit (`eq7_iff_sub_neg_eq`, `translative_weaklyAssociative_iff_symmetric`), a function $M(x, y) = g(x - y) + ry$ is weakly associative $\iff g$ solves Equation (7) $\iff g(z) - g(-z) = rz$ for all $z \in K \iff M$ is **symmetric**.
   - Over any characteristic-$0$ field $K$ (in particular $\mathbb{R}$ and $\mathbb{C}$) and every $r \neq 1$ (`eq7_iff_even_add_half`, `eq7_even_part_unique`, `translative_real_weaklyAssociative_iff`), the complete general solution is
     $$g(t) = E(t) + \frac{r}{2} t, \qquad M(x, y) = E(x - y) + \frac{r}{2}(x + y)$$
     for a **unique even function** $E : K \to K$ ($E(-t) = E(t)$). In particular, there exist **no** non-symmetric translative weakly associative functions of any order $r \neq 1$ over $\mathbb{R}$ or $\mathbb{C}$.
   - **Sharpness of `IsUnit (r - 1)` (`zmod6_r4_sharpness`):** Over $K = \mathbb{Z}/6\mathbb{Z}$ with $r = 4 \neq 1$ ($r - 1 = 3$ is a zero-divisor), $M(x, y) = 4x$ is translative of order $4$, weakly associative, and **not symmetric**.

2. **Complete Homogeneous Classification for ALL Orders $p \neq 1$ on $(0, \infty)^2$:**
   - Via exponential conjugation $N(x, y) = \ln M(e^x, e^y)$, a positive function $M : (0, \infty)^2 \to (0, \infty)$ homogeneous of order $p \neq 1$ is weakly associative $\iff M$ is symmetric (`homogeneous_order_ne_one_weaklyAssociative_iff`) $\iff M(x, y) = (xy)^{p/2} F(x/y)$ for a positive function $F$ with $F(u^{-1}) = F(u)$ (`homogeneous_order_ne_one_rep_iff`).

3. **Complete Classification of ALL Polynomial Solutions of Equation (1) (Problem 1 in $K[X]$, arbitrary degree):**
   - Over **any** field $K$ of characteristic $0$ (`poly_matkowskiEq1_iff`), a polynomial $g \in K[X]$ satisfies $g(g(-X) + X) = g(-g(X)) + g(X)$ if and only if either:
     - $g(X) = a X$ for some $a \in K$ (linear weighted arithmetic function $M(x, y) = ax + (1 - a)y$), or
     - $g(X) = E(X) + \frac{1}{2} X$ for an even polynomial $E \in K[X]$ (symmetric function $M(x, y) = E(x - y) + \frac{1}{2}(x + y)$).
   - Consequently, **no non-symmetric translative real polynomial of degree $\ge 2$ is weakly associative** (`real_poly_eval_eq1_iff`, `real_poly_translative_deg_ge_two_symmetric`).

4. **Formal Audit of Remarks 6 & 8, Corollary 3, and Formalized Nonlinear / Rational Families:**
   - Exact piecewise-linear characterization (`g_pw_eq1_iff`): $g_{a,b}(t) = at$ ($t \ge 0$), $bt$ ($t < 0$) satisfies Equation (1) iff $(a, b \in [0, 1]) \lor (a = b) \lor (a + b = 1)$. This formally proves Remark 8 (p. 2592), identifies two non-mean families omitted by Remark 6 (p. 2587, e.g., $a = 2, b = -1$ in `remark6_counterexample_symmetric`), and refutes the misstated hypothesis of Corollary 3 (p. 2593, $a = -1, b = 1/2$ in `corollary3_counterexample`).
   - Formalizes infinite continuous non-symmetric nonlinear solution families for Equation (1) (`nonlinear_family_zero_neg`, `nonlinear_family_id_neg`, `g_nl_solves_eq1`, `g_nl_continuous`, `g_nl_not_piecewiseLinear`) and Equation (6) (`G_nl_solves_eq6`, `G_nl_continuousOn`, `G_nl_not_piecewisePower`), a real-analytic symmetric strict mean (`g_an_solves_eq1`, `g_an_strict_mean`), and an explicit rational real-analytic strict-mean counterexample $M(x, y) = \frac{x + 2y - 3xy}{3 - 2x - y}$ to Conjecture 1 and Corollary 1(i) on $(-1/2, 1/2)^2$ (`M_rat_weaklyAssociative`, `M_rat_strict_mean`, `M_rat_not_symmetric`, `M_rat_not_weighted_arithmetic`), crediting Zakaria (2026) and Kiss (2026) for the first published disproofs of Conjectures 1 and 2.

---

## Method

### 1. Diagonal Collapse of Equation (7) for $r - 1 \in K^\times$

Setting $y = x$ in Equation (7) yields
$$g\bigl(g(0) + (r - 1)x\bigr) = g\bigl(-g(0) - (r - 1)x\bigr) + r g(0) + r(r - 1)x.$$
Whenever $r - 1$ is invertible in $K$, substituting $x = (r - 1)^{-1}(z - g(0))$ collapses the arguments identically to $z$ and $-z$ and the trailing terms to $r g(0) + r(z - g(0)) = rz$, giving $g(z) - g(-z) = rz$ for every $z \in K$. Conversely, $g(z) - g(-z) = rz$ implies $M(x, y) - M(y, x) = g(x - y) - g(y - x) - r(x - y) = 0$, so $M$ is symmetric and hence weakly associative.

### 2. Exponential Conjugation for Homogeneous Functions ($p \neq 1$)

For $M : (0, \infty)^2 \to (0, \infty)$ homogeneous of order $p$, define $N(x, y) = \ln M(e^x, e^y)$ on $\mathbb{R}^2$. Then $N$ is translative of order $p$, and $N$ is weakly associative (resp. symmetric) iff $M$ is weakly associative (resp. symmetric) on $(0, \infty)^2$. Applying Theorem 1 yields $M(x, y) = M(y, x)$, and setting $F(u) = u^{-p/2} M(u, 1)$ gives $F(u^{-1}) = F(u)$ and $M(x, y) = (xy)^{p/2} F(x/y)$.

### 3. Exact Leading-Term Degree Comparison for Polynomials in Equation (1)

In `natDegree_comp_add_sub_comp`, we prove over any characteristic-$0$ field $K$ that for $\deg g = d \ge 2$, $\deg Q = q \ge 1$, and $0 \neq D$ with $\deg D = m < q$, expanding $g(Q + D) - g(Q)$ via the binomial theorem produces a unique top-degree term $d \cdot \operatorname{lc}(g) \cdot Q^{d-1} D$ of exact degree $(d - 1)q + m$, strictly dominating all remaining terms.

Splitting $g = E + O$ into even and odd parts:
- **Odd degree $d \ge 3$:** Set $Q = -g$ and $D = g(-X) + g + X = 2E + X$. Since $E$ has zero coefficient at $X^1$, $D$ has coefficient $1$ at $X^1$, so $1 \le \deg D \le d - 1$. Then $\deg g = \deg(g(Q + D) - g(Q)) = (d - 1)d + \deg D > d$, contradiction.
- **Even degree $d \ge 2$:** Using $E(-g) = E(g)$ and $O(-g) = -O(g)$, Equation (1) rearranges to $E(P + D) - E(P) = O(P) + O(g) - g$, where $P = g(-X) + X$ and $D = g - P = 2O - X$. If $D \neq 0$, then $D(0) = 0$ forces $1 \le \deg D \le d - 1$ and $\deg O \le \deg D$, so LHS has degree $(d - 1)d + \deg D$ whereas RHS has degree at most $d \cdot \deg D < (d - 1)d + \deg D$ because $(d - 1)(d - \deg D) \ge 1$, contradiction. Hence $D = 0$, i.e., $O = \frac{1}{2} X$ and $g = E + \frac{1}{2} X$.
- **Degree $\le 1$:** Writing $g(X) = c + aX$, the constant term of Equation (1) gives $c(2a - 1) = 0$, yielding $c = 0$ ($g = aX$) or $a = \frac{1}{2}$ ($g = c + \frac{1}{2} X$).

---

## Limitations

- **Order $r = 1$ (Equations (1) and (6)) beyond polynomials:** While our work determines all solutions of Equation (7) for every $r \neq 1$, classifies all homogeneous solutions of every order $p \neq 1$, classifies all polynomial solutions of Equation (1) of arbitrary degree over characteristic-$0$ fields, and exhibits explicit infinite nonlinear continuous families for Equations (1) and (6), a **full classification of all arbitrary continuous (or general discontinuous) non-polynomial solutions of Equation (1) / Equation (6)** remains an open problem (in line with Problem 1 and Problem 2 of Matkowski 2025 and the subsequent constructions of Kiss 2026).
- **Characteristic $p > 0$ for polynomials:** Theorem 3 (`poly_matkowskiEq1_iff`) assumes `[CharZero K]` because division by $2$ and non-vanishing of the derivative factor $(d : K)$ are used; finite-characteristic polynomial solutions of Equation (1) are outside our theorem hypotheses.
- **Conjectures 1 and 2 attribution:** Our rational counterexample `M_rat` and continuous nonlinear witness `g_nl` provide self-contained Lean-verified disproofs of Conjectures 1 and 2, but priority for disproving Conjectures 1 and 2 belongs to Zakaria (2026) and Kiss (2026), respectively.

---

## Reproduction

All claims are independently verified by both Lean 4.36 (with full kernel recheck via `leanchecker`) and a pure-stdlib Python symbolic/rational checker.

1. **Lean 4.36 verification & kernel recheck:**
   ```bash
   python3 tools/lean_check.py --require-compile --require-kernel-recheck \
     solutions/FORM-21826/weakly-associative-translative/WeaklyAssociativeTranslative.lean
   ```
2. **Exact Python symbolic & rational verification (standard library only):**
   ```bash
   python3 solutions/FORM-21826/weakly-associative-translative/check.py
   ```

---

## References

1. J. Matkowski, *Weakly associative functions and means — new examples and open questions*, *Aequationes Mathematicae* **99** (2025), 2581–2597. DOI: `https://doi.org/10.1007/s00010-025-01228-8` (Unsolved Science ID `FORM-21826`).
2. D. Głazowska and J. Matkowski, *Weakly associative functions*, *Aequationes Mathematicae* (2025).
3. W. Jarczyk, *On continuous functions which are additive on their graphs*, Selected Topics in Functional Equations (Graz, 1986), Ber. Math.-Statist. Sekt. Forschungsgesellsch. Joanneum **285–296** (1988).
4. G. L. Forti, *On some conditional Cauchy equations on thin sets*, Boll. Un. Mat. Ital. B (6) **2** (1983), 391–402.
5. A. Zakaria, *On Matkowski's conjecture for weakly associative formal power series*, *Aequationes Mathematicae* **100**(5) (2026).
6. T. Kiss, *A Counterexample to Matkowski's Conjecture for Quasi Graph-Additive Functions*, *Aequationes Mathematicae* (2026).
