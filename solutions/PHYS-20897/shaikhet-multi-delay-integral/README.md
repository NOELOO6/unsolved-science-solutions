# Non-Elementarity and Dense Derivative Singularities of Shaikhet's Multi-Delay Stability Integral (`PHYS-20897`)

## Abstract

We give a rigorous negative answer to **Problem 1** of Leonid Shaikhet, *"Two unsolved problems in the stability theory of stochastic differential equations with delay"* (*Applied Mathematics Letters* **25**(3), 636–637, 2012; restated in *Mathematics* **10**(3), 474, 2022). For $m \ge 2$ discrete delays $\tau_1, \dots, \tau_m > 0$, drift $A < 0$, and weights $B_1, \dots, B_m \in \mathbb{R}$ in the absolute stability domain $\sum_{i=1}^m |B_i| < -A$, consider Shaikhet's spectral stability integral

$$G_m(A, B, \tau) = \frac{2}{\pi} \int_0^\infty \frac{dt}{\left(A + \sum_{i=1}^m B_i \cos(\tau_i t)\right)^2 + \left(t + \sum_{i=1}^m B_i \sin(\tau_i t)\right)^2}.$$

Whereas for $m = 1$ this integral evaluates in closed form via elementary hyperbolic or trigonometric functions, we prove unconditionally that for **every** $m \ge 2$ and nonzero weights $B_1, B_2 \neq 0$, the function $\tau_1 \mapsto G_m(A, B, \tau)$ has a **nonzero jump discontinuity in its $(p+q+1)$-st derivative** at every rational resonance $\tau_1 = \frac{p}{q}\tau_2$ ($\gcd(p, q) = 1$, $p, q \ge 1$) avoiding finitely many other degree-$\le(p+q)$ delay hyperplanes:

$$\left.\frac{\partial^{p+q+1} G_m}{\partial \tau_1^{p+q+1}}\right|_{\tau_1 = (\frac{p}{q}\tau_2)^+} - \left.\frac{\partial^{p+q+1} G_m}{\partial \tau_1^{p+q+1}}\right|_{\tau_1 = (\frac{p}{q}\tau_2)^-} = 4 (-1)^{q+1} q^{p+q+1} B_1^q B_2^p \neq 0.$$

Because rational ratios $\frac{p}{q} \in \mathbb{Q}_{>0}$ are dense in $(0, \infty)$, $G_m$ fails to be $C^\infty$ on every nonempty open subset of the stability domain. Consequently, for every $m \ge 2$, **no elementary function, no real-analytic function, and no finite piecewise-elementary or piecewise-$C^\infty$ formula** can represent $G_m(A, B, \tau)$ on any nonempty open subset of parameter space. As a positive complement explaining why fixed commensurate slices behave differently, we also exhibit the exact $4 \times 4$ biquadratic delay-Lyapunov boundary-value reduction on the slice $\tau_2 = 2\tau_1$, whose characteristic polynomial is explicitly solvable by nested square roots. All main theorems for $m = 2$ and general $m \ge 2$ are formally verified in Lean 4.36.0 (`ShaikhetIntegral.lean`) with zero `sorry` and standard axioms only, and corroborated by exact rational and numerical checks in `check.py`.

---

## 1. Problem Statement and Background

In the stability theory of scalar linear Itô stochastic differential equations with $m$ discrete delays,

$$dx(t) = \left(A x(t) + \sum_{i=1}^m B_i x(t - \tau_i)\right) dt + \sigma x(t - h)\, dw(t), \qquad t \ge 0,$$

exact necessary and sufficient conditions for asymptotic mean-square stability reduce, via Parseval's identity applied to the deterministic fundamental solution $x_0(t)$ (satisfying $\dot{x}_0(t) = A x_0(t) + \sum_{i=1}^m B_i x_0(t - \tau_i)$ for $t > 0$, $x_0(0) = 1$, $x_0(t) = 0$ for $t < 0$), to the condition $\sigma^2 G_m(A, B, \tau) < 2$, where

$$G_m(A, B, \tau) = \frac{2}{\pi} \int_0^\infty \frac{dt}{\left(A + \sum_{i=1}^m B_i \cos(\tau_i t)\right)^2 + \left(t + \sum_{i=1}^m B_i \sin(\tau_i t)\right)^2} = 2 \int_0^\infty x_0(t)^2\, dt.$$

For a single delay ($m = 1$, $B_1 = B$, $\tau_1 = \tau$), Shaikhet (and earlier Kolmanovskii–Shaikhet) obtained an explicit closed-form evaluation in elementary functions:

$$G_1(A, B, \tau) = \begin{cases} \dfrac{B q^{-1} \sinh(q\tau) - 1}{A + B \cosh(q\tau)}, & A + |B| < 0,\; q = \sqrt{A^2 - B^2}, \\[10pt] \dfrac{B q^{-1} \sin(q\tau) - 1}{A + B \cos(q\tau)}, & B + |A| < 0,\; q = \sqrt{B^2 - A^2}. \end{cases}$$

In **Problem 1** of Shaikhet (2012) (`PHYS-20897`, *Applied Mathematics Letters* **25**(3), pp. 636–637; reiterated as Problem 1 in *Mathematics* **10**(3), 474, 2022), the author posed the open question (dating back more than four decades):

> **Problem 1 (Shaikhet, 2012).** *Calculate the integral $G_m(A, B, \tau)$ in the form of elementary functions for $m \ge 2$, and in particular for $m = 2$.*

---

## 2. Main Results

Let $a = -A > 0$ and suppose $\sum_{i=1}^m |B_i| < a$.

### Theorem 1 (Exact Derivative Jump Formula for $m = 2$ and General $m \ge 2$)

Let $m \ge 2$, $A < 0$, $B \in \mathbb{R}^m$ with $\sum_{i=1}^m |B_i| < -A$, and $\tau \in \mathbb{R}^m$. Let $p, q \ge 1$ be coprime integers ($\gcd(p, q) = 1$), and set $s_0 = \frac{p}{q} \tau_2$ (indexed as $\tau_1$ in zero-based Lean notation). Assume that the remaining delays avoid the finitely many non-proportional integer resonances of total degree $\le p + q$: whenever $v \in \mathbb{Z}^m$ satisfies $\sum_{i=1}^m |v_i| \le p + q$ and $v_1 s_0 + \sum_{i=2}^m v_i \tau_i = 0$, we have $v_i = 0$ for all $i \ge 3$ and $p v_1 + q v_2 = 0$. (For $m = 2$ and $\tau_2 > 0$, this condition holds automatically without restriction.)

Then the one-dimensional slice $g(s) := G_m(A, B, (s, \tau_2, \dots, \tau_m))$ is $C^{p+q}$ in a neighborhood of $s_0$, admits finite right and left derivatives of order $p + q + 1$ at $s_0$, and satisfies the exact jump identity

$$g^{(p+q+1)}(s_0^+) - g^{(p+q+1)}(s_0^-) = 4 (-1)^{q+1} q^{p+q+1} B_1^q B_2^p.$$

In particular, whenever $B_1 \neq 0$ and $B_2 \neq 0$, $g$ is **not** $C^{p+q+1}$ (and hence not $C^\infty$) at $s_0$.

### Theorem 2 (Nowhere Locally $C^\infty$ and Impossibility of Elementary Closed Forms)

1. **Two delays ($m = 2$):** For every $A < 0$, $B_1 \neq 0$, $B_2 \neq 0$ with $|B_1| + |B_2| < -A$, $\tau_2 > 0$, and every nonempty open interval $(u, v) \subset (0, \infty)$, the function $\tau_1 \mapsto G_2(A, B_1, B_2, \tau_1, \tau_2)$ is **not** $C^\infty$ on $(u, v)$. No function $F : \mathbb{R} \to \mathbb{R}$ that is $C^\infty$ on even a single nonempty open subinterval $(u', v') \subseteq (u, v)$ can agree with $\tau_1 \mapsto G_2(A, B_1, B_2, \tau_1, \tau_2)$ on $(u, v)$.
2. **Arbitrary $m \ge 2$:** For every $m \ge 2$, $A < 0$, $B \in \mathbb{R}^m$ with $\sum_{i=1}^m |B_i| < -A$ and $B_1, B_2 \neq 0$, and every nonempty open subset $U \subset \mathbb{R}^m$ containing a point with $\tau_1, \tau_2 > 0$, the map $\tau \mapsto G_m(A, B, \tau)$ is **not** $C^\infty$ on $U$.

Because every elementary function — as well as every real-analytic, Liouvillian, Pfaffian, o-minimal, or finite piecewise-elementary expression — is $C^\infty$ on at least one nonempty open subset of any nonempty open domain $U$, **no such closed-form expression can represent $G_m(A, B, \tau)$ for any $m \ge 2$**.

### Proposition 3 (Positive Complement on the Commensurate Slice $\tau_2 = 2\tau_1$)

When the delay ratio is frozen to a fixed rational value $\tau_2 = 2\tau_1 = 2h$, the slice $h \mapsto G_2(A, B_1, B_2, h, 2h)$ never crosses transverse rational resonance lines. Via the delay-Lyapunov autocorrelation function $U(s) = \int_0^\infty x_0(t) x_0(t+s)\, dt$ satisfying $U'(s) = A U(s) + B_1 U(s-h) + B_2 U(s-2h)$ ($s > 0$), $U(-s) = U(s)$, and $U'(0^+) = -\tfrac{1}{2}$, folding onto $[0, h]$ via $(u_1(s), u_2(s), v_1(s), v_2(s)) = (U(s), U(h+s), U(h-s), U(2h-s))$ yields the constant-coefficient $4 \times 4$ linear ODE system $\mathbf{w}'(s) = M \mathbf{w}(s)$ with

$$M = \begin{pmatrix} A & 0 & B_1 & B_2 \\ B_1 & A & B_2 & 0 \\ -B_1 & -B_2 & -A & 0 \\ -B_2 & 0 & -B_1 & -A \end{pmatrix}.$$

Its characteristic polynomial is explicitly **biquadratic**:

$$\det(\lambda I - M) = \lambda^4 - (2A^2 - B_1^2 - 2B_2^2)\lambda^2 + (A - B_2)^2\bigl((A + B_2)^2 - B_1^2\bigr),$$

with discriminant $B_1^2\bigl(B_1^2 + 8B_2(B_2 - A)\bigr)$ and eigenvalues given by nested square roots:

$$\lambda^2 = A^2 - B_2^2 - \frac{B_1^2}{2} \pm \frac{|B_1|}{2}\sqrt{B_1^2 + 8B_2(B_2 - A)}.$$

Thus $G_2(A, B_1, B_2, h, 2h) = 2 u_1(0)$ is an elementary function of $(A, B_1, B_2, h)$ along this 1D commensurate slice (and similarly for $\tau_2/\tau_1 \in \{2, 3, 4, \frac{3}{2}, \frac{4}{3}\}$ where the reduced degree in $\lambda^2$ is $\le 4$), whereas as a function on any open set of unrestricted delays $(\tau_1, \tau_2)$ the dense cascade of rational resonances prevents any elementary or locally smooth closed form.

---

## 3. Method and Proof Strategy

Our proof avoids infinite-series termwise differentiation and contour integration altogether by combining an **exact finite bivariate geometric truncation** with **real Fourier inversion**:

1. **Evenness and Complex Factorization:** Setting $a = -A > 0$, $z_\pm(t) = a \pm it$, and $w_\pm(\tau, t) = \sum_{i=1}^m B_i e^{\mp i\tau_i t}$, the integrand is even in $t$ and factors exactly as

   $$\text{integrand}(t) = \bigl((z_+(t) - w_+(\tau, t))(z_-(t) - w_-(\tau, t))\bigr)^{-1},$$

   with $|w_\pm(\tau, t)| \le \sum_i |B_i| < a \le |z_\pm(t)|$.

2. **Exact Finite Truncation of Order $N = p + q + 1$:** For any $N \ge 1$, the elementary algebraic identity $(z - w)^{-1} = \sum_{n=0}^{N-1} w^n z^{-(n+1)} + w^N z^{-N}(z - w)^{-1}$ multiplies to an exact finite decomposition

   $$\frac{1}{(z_+ - w_+)(z_- - w_-)} = \sum_{n_1 + n_2 < N} \frac{w_+^{n_1} w_-^{n_2}}{z_+^{n_1+1} z_-^{n_2+1}} + \mathcal{E}_N(\tau, t),$$

   where every term of the closed-form remainder $\mathcal{E}_N$ has denominator decay $O((1+|t|)^{-(N+2)})$.

3. **Uniform $C^N$ Regularity of the Remainder Integral:** We introduce the algebraic closure predicate `HasPolyDerivBound F d`, requiring $\|\partial_s^k F(s, t)\| \le C_k (1+|t|)^k / (1+|t|)^d$. We prove closure under addition, multiplication (Leibniz rule), powers, and reciprocals $(Z(t) - W(s, t))^{-1}$ (strong induction on $k$), showing `HasPolyDerivBound (remIntegrand) (N + 2)`. Repeated differentiation under the integral sign yields that $s \mapsto \frac{1}{\pi}\int_{-\infty}^\infty \mathcal{E}_N(s, t)\, dt$ is globally $C^N$ on $\mathbb{R}$.

4. **Off-Zero $C^\infty$ Smoothness of Basic Kernels $J_{n_1, n_2}$:** Define

   $$J_{n_1, n_2}(\Delta) := \frac{1}{\pi} \int_{-\infty}^\infty \frac{e^{-it\Delta}}{(a+it)^{n_1+1}(a-it)^{n_2+1}}\, dt.$$

   Using Fourier inversion on $e^{-a|x|}$ and causal kernels $\mathbf{1}_{x \ge 0} \frac{x^{r-1}}{(r-1)!} e^{-ax}$ ($r \ge 2$), together with the Pascal partial-fraction recurrence

   $$\frac{1}{(a+it)^{n_1+1}(a-it)^{n_2+1}} = \frac{1}{2a}\left(\frac{1}{(a+it)^{n_1+1}(a-it)^{n_2}} + \frac{1}{(a+it)^{n_1}(a-it)^{n_2+1}}\right),$$

   induction on $n_1 + n_2$ shows that $J_{n_1, n_2}$ is $C^\infty$ at every $\Delta \neq 0$.

5. **Unique Minimal Resonance and Exact Jump of $J_{q, p}$ at $\Delta = 0$:** Expanding $w_+^{n_1} w_-^{n_2}$ via maps $f : \operatorname{Fin} n_1 \to \operatorname{Fin} m$ and $g : \operatorname{Fin} n_2 \to \operatorname{Fin} m$, coprimality $\gcd(p, q) = 1$ forces **exactly two** non-constant terms with total degree $n_1 + n_2 \le p + q$ whose delay $\Delta(f, g)$ vanishes at $s_0 = \frac{p}{q}\tau_2$: $(q, p, \mathbf{0}, \mathbf{1})$ and $(p, q, \mathbf{1}, \mathbf{0})$. By symmetry $J_{p, q}(-\Delta) = J_{q, p}(\Delta)$, these two terms are identical and add constructively to $2 B_1^q B_2^p J_{q, p}(q s - p \tau_2)$. Finally, subtracting the exact Lorentzian singularity $(-1)^q J_{0, 0}(\Delta) = (-1)^q a^{-1} e^{-a|\Delta|}$ from $J_{q, p}^{(p+q)}(\Delta)$ cancels the leading $(-it)^{p+q}$ numerator term, leaving an $O(|t|^{-3})$ kernel whose Fourier integral is $C^1$ at $\Delta = 0$. Since $a^{-1} e^{-a|\Delta|}$ has right-minus-left derivative $(-1) - (+1) = -2$ at $0$, scaling by $q^{p+q+1}$ and $2 B_1^q B_2^p$ yields the exact jump $4(-1)^{q+1} q^{p+q+1} B_1^q B_2^p$.

6. **General-$m$ Hyperplane Avoidance:** For $m \ge 3$ and any open set $U \subset \mathbb{R}^m$ containing a point with $\tau_1, \tau_2 > 0$, we choose a coprime rational $p/q$ near $\tau_1/\tau_2$ and perturb $(\tau_2, \dots, \tau_m)$ inside a small ball in $\mathbb{R}^{m-1}$ to avoid the finitely many proper hyperplanes arising from integer vectors $v \in \mathbb{Z}^m$ with $\sum |v_i| \le p+q$ not proportional to $(q, -p, 0, \dots, 0)$, applying Theorem 1 to the resulting 1D slice inside $U$.

---

## 4. Scope and Limitations

- **Scope of resolution:** This work settles **Problem 1** of Shaikhet (2012) negatively in full generality for every $m \ge 2$ on every nonempty open subset of the stability domain $\sum_{i=1}^m |B_i| < -A$ with $B_1, B_2 \neq 0$ (and $\tau_1, \tau_2 > 0$). The Lean 4 proof covers the exact integral `shaikhetG` and two-delay specialization `shaikhetG2` directly from Lebesgue integration with zero approximations and zero custom axioms.
- **What remains open in `PHYS-20897`:** Shaikhet's 2012 note contains *two* problems. **Problem 2** — obtaining sharp necessary and sufficient delay-dependent mean-square stability conditions for the varying-delay SDE $dx(t) = -b x(t - \tau(t))\, dt + \sigma x(t)\, dw(t)$ with $\tau(t) \in [0, h]$ — is a distinct question and is not resolved by this submission.
- **Commensurate-slice boundary:** While Proposition 3 establishes an explicit elementary evaluation on the 1D commensurate slice $\tau_2 = 2\tau_1$ (and similarly for small rational ratios with reduced degree $\le 4$), determining whether the algebraic eigenvalues on higher commensurate slices $\tau_2 = q \tau_1$ ($q \ge 5$) have non-solvable Galois groups (obstructing radical-elementary formulas even along individual rational rays) is left as a natural follow-up question.

---

## 5. Formal Verification and Reproduction

### Lean 4.36.0 Verification (`ShaikhetIntegral.lean`)

All main theorems are formally verified in Lean 4.36.0 against Mathlib (`upstream-us/formal`) with zero `sorry`, zero `admit`, zero custom `axiom`, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

- `ShaikhetIntegral.shaikhetG_exact_jump` — exact $(p+q+1)$-st derivative jump formula for general $m \ge 2$
- `ShaikhetIntegral.shaikhetG2_exact_jump` — exact jump formula for $m = 2$
- `ShaikhetIntegral.shaikhetG2_not_contDiffAt_rational` — failure of $C^{p+q+1}$ at every rational resonance $\tau_1 = (p/q)\tau_2$
- `ShaikhetIntegral.shaikhetG2_not_contDiffOn_Ioo` — nowhere locally $C^\infty$ on $(0, \infty)$ for $m = 2$
- `ShaikhetIntegral.shaikhetG2_no_locally_smooth_closed_form` — impossibility of any locally $C^\infty$ / elementary / analytic / finite piecewise-smooth closed form on any open interval
- `ShaikhetIntegral.shaikhetG_multi_not_contDiffOn_open` — nowhere locally $C^\infty$ on any nonempty open set $U \subset \mathbb{R}^m$ for every $m \ge 2$

Reproduction command (Lean 4 compile + kernel recheck + axiom audit):

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck ShaikhetIntegral.lean
```

### Exact Rational & Numerical Verification (`check.py`)

Run the zero-dependency Python 3 verification script:

```bash
python3 check.py
```

Verified output:

```text
=== 1. Single-delay (m = 1) Shaikhet formula check ===
  A=-3.0, B=1.0, tau=0.7: exact=0.370712205129, quad=0.370712157553, err=4.76e-08
  A=-2.5, B=-1.2, tau=1.1: exact=0.435538416665, quad=0.435538413423, err=3.24e-09
  A=-4.0, B=1.5, tau=0.4: exact=0.294595603926, quad=0.294595546047, err=5.79e-08

=== 2. Two-delay (m = 2) Neumann-Parseval expansion check ===
  A=-3.0, B=(0.5,0.4), tau=(0.7,1.3): series=0.355001420560, quad=0.355001404169, err=1.64e-08
  A=-4.0, B=(-0.6,0.5), tau=(0.5,1.7): series=0.249513568846, quad=0.249513583360, err=1.45e-08
  A=-3.5, B=(0.4,-0.7), tau=(1.2,0.8): series=0.286622187756, quad=0.286622167081, err=2.07e-08

=== 3. Exact Q-arithmetic verification of J_{q,p} smoothness & jump at Delta = 0 ===
  (p=1, q=1): C^2 jump = 0 (exact); order-3 jump of J_1,1 = 2 (exact); G_2 jump coeff = 4 * B1^1 * B2^1
  (p=2, q=1): C^3 jump = 0 (exact); order-4 jump of J_1,2 = 2 (exact); G_2 jump coeff = 4 * B1^1 * B2^2
  (p=1, q=2): C^3 jump = 0 (exact); order-4 jump of J_2,1 = -2 (exact); G_2 jump coeff = -64 * B1^2 * B2^1
  (p=3, q=1): C^4 jump = 0 (exact); order-5 jump of J_1,3 = 2 (exact); G_2 jump coeff = 4 * B1^1 * B2^3
  (p=1, q=3): C^4 jump = 0 (exact); order-5 jump of J_3,1 = 2 (exact); G_2 jump coeff = 972 * B1^3 * B2^1
  (p=2, q=3): C^5 jump = 0 (exact); order-6 jump of J_3,2 = 2 (exact); G_2 jump coeff = 2916 * B1^3 * B2^2
  (p=3, q=2): C^5 jump = 0 (exact); order-6 jump of J_2,3 = -2 (exact); G_2 jump coeff = -256 * B1^2 * B2^3

=== 4. Exact unique-minimal-resonance check for m = 2 ===
  Verified unique minimal resonant pair {(q,0,0,p), (0,p,q,0)} across all 9 test coprime pairs.

=== 5. Positive complement: exact biquadratic 4x4 BVP on tau_2 = 2*tau_1 ===
  Exact Q-polynomial identity det(lam I - M) = lam^4 - (2A^2-B1^2-2B2^2)lam^2 + (A-B2)^2((A+B2)^2-B1^2) verified.
  A=-3.0, B=(0.5,0.4), h=0.7: BVP=0.354153123559, quad=0.354153107750, diff=1.58e-08, BC_res=2.78e-17
  A=-4.0, B=(-0.8,0.6), h=0.5: BVP=0.249226072634, quad=0.249226070152, diff=2.48e-09, BC_res=4.34e-18
  A=-3.5, B=(0.7,-0.5), h=1.1: BVP=0.294067307183, quad=0.294067272579, diff=3.46e-08, BC_res=1.51e-15

ALL CHECKS PASSED.
```

---

## 6. References

1. L. Shaikhet, *"Two unsolved problems in the stability theory of stochastic differential equations with delay"*, Applied Mathematics Letters **25**(3), 636–637 (2012). DOI: `https://doi.org/10.1016/j.aml.2011.10.002`
2. L. Shaikhet, *"Lyapunov Functionals and Stability of Stochastic Functional Differential Equations"*, Springer, Cham (2013).
3. L. Shaikhet, *"Some Unsolved Problems in Stability and Optimal Control Theory of Stochastic Systems"*, Mathematics **10**(3), 474 (2022). DOI: `https://doi.org/10.3390/math10030474`
4. V. L. Kharitonov and E. Plischke, *"Lyapunov matrices for time-delay systems"*, Systems & Control Letters **55**(9), 697–706 (2006). DOI: `https://doi.org/10.1016/j.sysconle.2006.02.001`
5. Repository archive: `https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/PHYS-20897/shaikhet-multi-delay-integral`
