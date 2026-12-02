# Complete Resolution of Conjecture 8 (and Bonus Partial Results on Conjectures 2 & 3) of Ladas, Lugo, and Palladino (2012) (`FORM-20501`)

## Problem Statement

In their 2012 paper *Open problems and conjectures on rational systems in three dimensions* (*Sarajevo Journal of Mathematics* **8**(21), No. 2, 311–321; DOI `10.5644/SJM.08.2.11`), G. Ladas, G. Lugo, and F. J. Palladino posed several open problems and conjectures concerning the global boundedness and convergence character of three-dimensional rational difference systems and their associated higher-order scalar rational difference equations.

In particular, **Conjecture 8** (p. 315, Equation (12)) states:

> **Conjecture 8.** *Assume $\alpha, \beta, \gamma \in [0, \infty)$. Then every positive solution of the difference equation*
> $$z_{n+1} = \frac{\alpha + \beta z_n + \gamma z_{n-1}}{z_{n-2}}, \qquad n = 0, 1, \dots$$
> *is bounded, if and only if, $\beta = \gamma$.*

(Shifting indices by $2$ writes the recurrence as $z_{n+3} = \frac{\alpha + \beta z_{n+2} + \gamma z_{n+1}}{z_n}$ for all $n \ge 0$, with positive initial values $z_0, z_1, z_2 > 0$.)

We **completely and unconditionally prove Conjecture 8 in full generality** for all $\alpha, \beta, \gamma \in [0, \infty)$, and formalize the entire proof in Lean 4.36 with zero `sorry` and standard axioms only. This simultaneously refutes the subsequent claim in Zeraoulia & Salas (`arXiv:2101.07796`, 2021 / *J. Numer. Math. Stoch.* 2022) that Conjecture 8 fails when $\beta = \gamma$.

In addition, we establish two bonus results from Section 2 of the same paper:
- **Conjecture 2 ($k = 1$):** Every positive solution of $z_{n+2} = \frac{\alpha}{1 + z_n}$ ($\alpha > 0$) converges globally at explicit geometric rate $q^{\lfloor n/4 \rfloor}$ to the unique positive equilibrium $x_* = \frac{\sqrt{1 + 4\alpha} - 1}{2}$ (a period-4 solution).
- **Conjecture 3 (full diagonal family $l = k \ge 0$):** For every $\alpha > 0$ and $k \in \mathbb{N}$, every positive solution of $z_{n+k+1} = \frac{\alpha}{1 + z_n^2}$ converges to a (not necessarily prime) positive period-$(2k + 2)$ solution.

---

## Proof Method

### 1. Sufficiency ($\beta = \gamma \implies$ Every Positive Solution Is Bounded)

- **Case $\beta = \gamma = 0$ (`bounded_of_eq`):**
  - If $\alpha = 0$, then $z_3 = 0$, so no positive solution exists and boundedness holds vacuously.
  - If $\alpha > 0$, then $z_{n+6} = \alpha / (\alpha / z_n) = z_n$ for all $n \ge 0$, so every positive solution is strictly period-6 and therefore bounded by $\max_{0 \le r < 6} z_r$.
- **Case $\beta = \gamma > 0$, $\alpha \ge 0$ (`lynessInv_step`, `fst_lt_lynessInv_div`, `bounded_of_eq`):**
  Consider the exact third-order Lyness-type invariant
  $$I(u, v, w) := \frac{(\beta + u)(\beta + v)(\beta + w)\bigl(\alpha + \beta(u + v + w)\bigr)}{u v w}.$$
  Setting $x = (\alpha + \beta w + \beta v) / u$, the two exact identities
  $$\beta + x = \frac{\alpha + \beta(u + v + w)}{u}, \qquad \alpha + \beta(v + w + x) = x(\beta + u)$$
  yield $I(v, w, x) = I(u, v, w)$ identically. Hence $I(z_n, z_{n+1}, z_{n+2}) = I(z_0, z_1, z_2)$ for all $n \ge 0$. Moreover, since $u < \beta + u$, $v < \beta + v$, $w < \beta + w$, and $\beta u < \alpha + \beta(u + v + w)$, we obtain the strict explicit global bound
  $$0 < z_n < \frac{I(z_0, z_1, z_2)}{\beta} \qquad \forall n \ge 0.$$
  This proves Conjecture 8's sufficiency direction unconditionally for all $\alpha \ge 0$ and $\beta = \gamma > 0$, directly refuting the subenergy counterexample claimed by Zeraoulia & Salas (2021/2022).

### 2. Necessity for $0 \le \beta < \gamma$ via Explicit Open-Box Escaping Trapping Regions

To support both $0 \le \beta < \gamma$ directly and $0 \le \gamma < \beta$ via time-reversal, we construct for every $0 \le \beta < \gamma$ and $\alpha \ge 0$ a non-empty **open box** $U = (a_1, b_1) \times (a_2, b_2) \times (a_3, b_3) \subset (0, \infty)^3$ and an integer $N_0 \ge 1$ such that every orbit starting in $U$ diverges exponentially to $+\infty$ and satisfies $F^n(U) \cap U = \emptyset$ for all $n \ge N_0$:

- **Case $\beta = 0 < \gamma$ (`escapingBox_beta_zero`):**
  Set $m := \min(1, \gamma/2)$ and $R := \max\bigl(2m + 1,\; 2(\alpha + \gamma)/m\bigr)$, with $U = (m/2, m) \times (R, 2R) \times (m/2, m)$. By induction, every orbit from $U$ satisfies $z_{2k} < m$ and $z_{2k+1} > 2^k R \to +\infty$, whence $F^n(U) \cap U = \emptyset$ for all $n \ge 2$.
- **Case $0 < \beta < \gamma$ (`escapingBox_beta_pos`):**
  Set $c := \sqrt{\beta\gamma}$, $\rho := \gamma/c = \sqrt{\gamma/\beta} > 1$, $\lambda := (1+\rho)/2 \in (1, \rho)$, $\lambda_0 := (1+\lambda)/2 \in (1, \lambda)$, and $q := \gamma / (c \lambda) = \rho/\lambda > 1$. Define the strictly increasing envelope $\lambda_k := \lambda - (\lambda - \lambda_0) q^{-k} \in [\lambda_0, \lambda)$, constant $K := \alpha + \gamma c \lambda + \frac{\beta \lambda}{c}(\alpha + \beta c \lambda)$, and $R_0 := \max\bigl(c\lambda + 1,\; \frac{K}{c(\lambda - \lambda_0)(1 - q^{-2})} + 1\bigr)$. On $U = (c/\lambda_0, c\lambda_0) \times (R_0, 2R_0) \times (c/\lambda_0, c\lambda_0)$, substituting $z_{2k+3}$ into $z_{2k+4}$ gives the exact decomposition
  $$z_{2k+4} = \frac{c^2}{z_{2k}} + \frac{E_k}{z_{2k+1}}, \qquad 0 < E_k := \alpha + \gamma z_{2k+2} + \frac{\beta(\alpha + \beta z_{2k+2})}{z_{2k}} < K,$$
  which inductively maintains $c/\lambda_k < z_{2k} < c\lambda_k$ and $z_{2k+1} > R_0 q^k \to +\infty$, giving $F^n(U) \cap U = \emptyset$ for all $n \ge 2 N_1$ (where $q^{N_1} \ge 2$).

### 3. Necessity for $0 \le \gamma < \beta$ via Persistence, Measure Preservation, and Poincaré Recurrence

Both $\gamma = 0 < \beta$ and $0 < \gamma < \beta$ are handled simultaneously by a single three-step argument (`exists_unbounded_of_gt`):

1. **Uniform Persistence Lower Bound (`persistence_lower_bound`):**
   If $\beta > 0$, $\alpha, \gamma \ge 0$, and $0 < z_n \le M$ for all $n \ge 0$, then multiplying the three lower estimates $z_{k+3} \ge \beta z_{k+2}/z_k$, $z_{k+4} \ge \beta z_{k+3}/z_{k+1}$, $z_{k+5} \ge \beta z_{k+4}/z_{k+2}$ cancels $z_{k+2} z_{k+3} z_{k+4} > 0$ and yields
   $$z_k \ge \frac{\beta^3}{M^2} \qquad \forall k \ge 0$$
   (valid even when $\alpha = 0$).
2. **Exact Lebesgue Measure Preservation in Log Coordinates (`measurePreserving_stepG`):**
   Under $(u, v, w) = (\ln x, \ln y, \ln z) \in \mathbb{R}^3$, the forward map $G_{\alpha,\beta,\gamma}(u, v, w) = (v, w, \ln(\alpha + \beta e^w + \gamma e^v) - u)$ is a homeomorphism factoring as $G = S \circ P$, where $P(u, v, w) = (v, w, -u)$ preserves Lebesgue measure on $\mathbb{R}^3$ by Tonelli's theorem and reflection invariance, and $S(x, y, z) = (x, y, z + \ln(\alpha + \beta e^y + \gamma e^x))$ preserves Lebesgue measure by Tonelli's theorem and one-dimensional translation invariance.
3. **Time-Reversal & Poincaré Recurrence Contradiction (`exists_unbounded_of_gt`):**
   The involution $\mathrm{rev}(u, v, w) = (w, v, u)$ conjugates $G_{\alpha,\beta,\gamma}^{-1}$ to $G_{\alpha,\gamma,\beta}$ (where $0 \le \gamma < \beta$). Pulling back the escaping box $B$ for $(\alpha, \gamma, \beta)$ via $\mathrm{rev} \circ \exp^{-1}$ produces an open box $V \subset \mathbb{R}^3$ with $0 < \mathrm{vol}(V) < \infty$ such that $G_{\alpha,\beta,\gamma}^n(V) \cap V = \emptyset$ for all $n \ge N_0$. Consequently, the iterates $W_k = G^{k N_0}(V)$ ($k \in \mathbb{N}$) are pairwise disjoint. If every positive solution from $\exp(V)$ were bounded, then by persistence $V = \bigcup_{M=0}^\infty V_M$ where $V_M$ consists of points whose entire forward orbit stays in the compact box $[\ln(\beta^3/(M+1)^2), \ln(M+1)]^3$. By countable subadditivity some $V_M$ has $\mathrm{vol}(V_M) > 0$, yet $\bigsqcup_{k=0}^\infty G^{k N_0}(V_M)$ would have infinite Lebesgue measure inside a finite-measure compact box — contradiction.

### 4. Bonus Results on Conjectures 2 and 3

- **Conjecture 2 ($k = 1$, `conjecture2_k1`):** For $z_{n+2} = \frac{\alpha}{1 + z_n}$, the two-step recurrence satisfies the exact identity
  $$z_{n+4} - x_* = \frac{x_*^2}{1 + \alpha + z_n}(z_n - x_*), \qquad x_* = \frac{\sqrt{1 + 4\alpha} - 1}{2},$$
  giving global geometric contraction with factor $q = \frac{x_*^2}{1 + \alpha} < 1$ on all four mod-4 residue classes.
- **Conjecture 3 ($l = k$, `conjecture3_diagonal`):** For $z_{n+k+1} = \frac{\alpha}{1 + z_n^2}$, the $k + 1$ residue classes modulo $k + 1$ decouple into independent orbits of the strictly decreasing continuous map $f(x) = \frac{\alpha}{1 + x^2}$. Because $f \circ f$ is monotone increasing and maps $(0, \infty)$ into $(0, \alpha]$, every even/odd subsequence of each residue class converges monotonically to a 2-cycle of $f$, yielding a positive period-$(2k + 2)$ limit solution.

---

## Limitations and Scope

- **Completely resolved in this submission:** **Conjecture 8** of Ladas, Lugo, & Palladino (2012) is proved completely and unconditionally for all $(\alpha, \beta, \gamma) \in [0, \infty)^3$ (`conjecture8_iff`). In addition, **Conjecture 2 at $k = 1$** (`conjecture2_k1`) and the **infinite diagonal family $l = k \ge 0$ of Conjecture 3** (`conjecture3_diagonal`) are proved completely for all $\alpha > 0$.
- **Open problems in the same paper NOT claimed here:** Ladas, Lugo, & Palladino (2012) also pose Open Problem 1 (the 225 special cases of Eq. (5)), Conjecture 2 for $k \ge 2$, Conjecture 3 for $l \ne k$, and Conjectures 4, 5, 6, and 7 (note that Conjecture 1 was already proved in Section 3 of the paper itself). Those remaining problems remain open outside the scope of this work.
- **Constructive vs. existential witness for $0 \le \gamma < \beta$:** For $0 \le \beta < \gamma$, we construct explicit initial values in an explicit open trapping box whose forward orbits diverge exponentially. For $0 \le \gamma < \beta$, our Poincaré-recurrence proof establishes the existence of an unbounded orbit starting in an explicit open box $\exp(V)$ of positive Lebesgue measure (in fact, a positive-measure set of points in $\exp(V)$ must have unbounded forward orbits), rather than an explicit closed-form initial triple.

---

## Verification and Reproduction

- **Lean 4.36 formal proof:** [`RationalBoundednessConjecture8.lean`](RationalBoundednessConjecture8.lean) — complete machine-checked proof of `conjecture8_iff`, `bounded_of_eq`, `escapingBox_beta_zero`, `escapingBox_beta_pos`, `persistence_lower_bound`, `measurePreserving_stepG`, `exists_unbounded_of_gt`, `conjecture2_k1`, and `conjecture3_diagonal`, with zero `sorry`, zero custom axioms, and standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Python verification script:** [`check.py`](check.py) — exact `fractions.Fraction` verification of the Lyness invariant, persistence bound, period-6 dynamics, and trapping-region inequalities, plus numerical checks of the log-coordinate conjugacy and bonus theorems.

To reproduce all verification checks:

```bash
python3 solutions/FORM-20501/rational-system-boundedness-conjecture/check.py
python3 tools/lean_check.py --require-compile --require-kernel-recheck solutions/FORM-20501/rational-system-boundedness-conjecture/RationalBoundednessConjecture8.lean
```

---

## References

1. G. Ladas, G. Lugo, and F. J. Palladino, *Open problems and conjectures on rational systems in three dimensions*, Sarajevo Journal of Mathematics **8**(21) (2012), No. 2, 311–321. DOI: [10.5644/SJM.08.2.11](https://doi.org/10.5644/SJM.08.2.11)
2. E. Camouzis and G. Ladas, *Dynamics of Third-Order Rational Difference Equations; With Open Problems and Conjectures*, Chapman & Hall/CRC Press, 2007.
3. G. Lugo and F. J. Palladino, *Unboundedness for some classes of rational difference equations*, Int. J. Difference Equ. **4** (2009), 97–113.
4. E. Zeraoulia and Á. H. Salas, *On the counterexample of Ladas, Lugo and Palladino conjecture* (preprint `arXiv:2101.07796`, 2021; *J. Numer. Math. Stoch.* 2022) — claimed disproof of Conjecture 8 refuted here via the exact Lyness invariant `lynessInv`.
