# Resolution of Open Problems 1a, 3a–3c, and 5/5b on GKK $\tau$-Matrices (`FORM-20124`)

## Abstract

We resolve four of the main open problems from Olga Holtz and Hans Schneider's paper *"Open problems on GKK $\tau$-matrices"* (*Linear Algebra and its Applications* 345(1–3):263–267, 2002; `arXiv:math/0109030`; cataloged as `FORM-20124`, and highlighted in the community spec audit `FORM-20124-B1`) via a single unified construction of structured matrices with diagonally symmetrizable leading blocks:

1. **Resolution of Problem 5 and Problem 5b (*Newton's inequalities for GKK $\tau$-matrices and stable GKK $\tau$-matrices*) — sharp threshold at $n = 4$:**
   - **Positive sharpness for $n \le 3$ (`gkk_order1_newton`, `gkk_order2_newton`, `gkk_order3_newton`):** Every real GKK matrix of order $n \in \{1, 2, 3\}$ unconditionally satisfies all Newton inequalities $c_j^2 \ge c_{j-1} c_{j+1}$.
   - **Negative resolution at minimal order $n = 4$ (`B4_refutes_newton_strict_gkk_stable_tau`):** We construct an explicit $4 \times 4$ integer matrix $B_4$ that is **strict GKK**, a **$\tau$-matrix**, and **positively stable**, yet strictly violates Newton's inequality $c_2^2 < c_1 c_3$.
   - **Negative resolution for every order $n \ge 4$ (`newton_fails_all_n_ge_4`):** Using block-diagonal padding $B_4 \oplus \delta I_{n-4}$ for small $\delta > 0$, we prove that positively stable GKK $\tau$-matrices violating Newton's inequalities exist in **every** dimension $n \ge 4$.

2. **Resolution of Problem 1a (*Are strict GKK / strict GKK $\tau$-matrices stable?*) and Problems 3a(ii–iv) & 3b(ii–iv) (*Exact maximum order $n$ for stability and Varga's inequality*) — sharp threshold at $n = 5$:**
   - **Negative resolution at minimal order $n = 5$ (`B5_refutes_strict_gkk_tau_stability`):** We construct an explicit $5 \times 5$ integer matrix $B_5$ that is **strict GKK** (all $31$ principal minors $> 0$ and all $80$ dispersal-$1$ almost-principal minor products $> 0$) and a **$\tau$-matrix**, yet is **unstable** (possessing a complex conjugate eigenvalue pair with $\operatorname{Re}(\lambda) < 0$), hence also violating Varga's sector bound $|\arg(\lambda - l(B_5))| \le \frac{\pi}{2} - \frac{\pi}{5}$.
   - Combined with the theorems of Carlson (1974) (all GKK matrices of order $n \le 4$ are positively stable) and Mehrmann (1984) (all $\tau$-matrices of order $n \le 4$ satisfy Varga's inequality, hence are positively stable), this settles **$\max n = 4$** for both Problem 3a and Problem 3b across all three matrix classes (ii) GKK $\tau$-matrices, (iii) GKK matrices, and (iv) $\tau$-matrices, sharpening Holtz's (1999) $44 \times 44$ bound to the exact minimum $n = 5$.
   - **Universal extension for every $n \ge 5$ (`unstable_gkk_tau_all_n_ge_5`):** Padding $B_5 \oplus I_{n-5}$ yields an unstable GKK $\tau$-matrix of every order $n \ge 5$.

3. **Resolution of Problem 3c(ii–iv) at $n = 5$ (*Do stable matrices in $\mathcal{C}_n$ satisfy Varga's sector inequality?*):**
   - **Negative resolution (`S5_refutes_varga_for_stable_strict_gkk_tau`):** We construct an explicit $5 \times 5$ integer matrix $S_5$ that is **strict GKK**, a **$\tau$-matrix**, and **positively stable** (every complex eigenvalue has $\operatorname{Re}(\lambda) > 0$), yet has a complex eigenvalue $\lambda$ with $|\arg(\lambda - l(S_5))| > \frac{\pi}{3} > \frac{3\pi}{10} = \frac{\pi}{2} - \frac{\pi}{5}$.

All definitions strictly match Holtz & Schneider (2002) and the `FORM-20124-B1` anti-loophole audit (verifying all dispersal-$1$ almost-principal minors directly and enforcing exact real-eigenvalue monotonicity across all nonempty principal submatrices). Every theorem is machine-verified in Lean 4.36.0 (`GKKTauCounterexamples.lean`, zero `sorry`, zero `axiom`, zero `native_decide`, standard axioms only) and cross-checked with zero floating-point arithmetic in `check.py`.

---

## 1. Problem Statement

Let $A \in \mathbb{R}^{n \times n}$ and let $\langle n \rangle$ denote the collection of increasing index sequences from $\{1, \dots, n\}$. Write $A[\alpha, \beta] = \det A(\alpha, \beta)$ for $\#\alpha = \#\beta$ and $A[\alpha] = A[\alpha, \alpha]$ (with $A[\emptyset] = 1$). Following Holtz & Schneider (2002):

- $A$ is a **$P$-matrix** if $A[\alpha] > 0$ for all $\alpha \in \langle n \rangle$.
- The **dispersal** of $A[\alpha, \beta]$ is $\#\alpha - \#(\alpha \cap \beta)$; minors of dispersal $1$ are called **almost principal**.
- $A$ is **weakly sign-symmetric** (resp. **strictly weakly sign-symmetric**) if $A[\alpha, \beta] A[\beta, \alpha] \ge 0$ (resp. $> 0$) for all almost principal minors. A weakly sign-symmetric $P$-matrix is called **GKK** (resp. **strict GKK**).
- Letting $l(M) = \min (\sigma(M) \cap \mathbb{R})$ (with $\min \emptyset = \infty$), $A$ is a **$\tau$-matrix** if $A$ is a $P$-matrix with $l(A(\alpha)) \le l(A(\beta)) < \infty$ whenever $\emptyset \neq \beta \subseteq \alpha \in \langle n \rangle$, and $l(A) \ge 0$.
- $A$ is **(positively) stable** if $\operatorname{Re}(\lambda) > 0$ for all $\lambda \in \sigma(A)$, and satisfies **Varga's inequality** if

$$|\arg(\lambda - l(A))| \le \frac{\pi}{2} - \frac{\pi}{n} \qquad \text{for all } \lambda \in \sigma(A).$$

- With normalized characteristic polynomial coefficients $c_j(A) = \binom{n}{j}^{-1} \sum_{\#\alpha = j} A[\alpha]$, $A$ satisfies **Newton's inequalities** if

$$c_j(A)^2 \ge c_{j-1}(A) c_{j+1}(A) \qquad \text{for all } j = 1, \dots, n - 1.$$

Holtz & Schneider (2002) posed five open problems; we address the following still-open questions (noting that Problem 5a for $M$-matrices was previously settled by Holtz, 2005, and Problem 4 was extensively studied via hyperdeterminantal equations in 2006–2011):

- **Problem 1a:** *Are strict GKK matrices stable? Are strict GKK $\tau$-matrices stable?*
- **Problem 3a / 3b:** *For $\mathcal{C}$ equal to (ii) GKK $\tau$-matrices, (iii) GKK matrices, or (iv) $\tau$-matrices, what is the maximum $n$ such that all matrices in $\mathcal{C}_n$ are stable (3a), or satisfy Varga's inequality (3b)?*
- **Problem 3c:** *For given $n$, do the stable matrices in $\mathcal{C}_n$ satisfy Varga's inequality?*
- **Problem 5 / 5b:** *Does any GKK $\tau$-matrix (5), or any stable GKK $\tau$-matrix (5b), satisfy Newton's inequalities?*

---

## 2. Method and Construction

### 2.1 Sharpness at Order $n \le 3$ for Problem 5

**Theorem 1 (`gkk_order1_newton`, `gkk_order2_newton`, `gkk_order3_newton`).** *Every real GKK matrix of order $n \le 3$ satisfies all Newton inequalities.*

*Proof sketch.* For $n = 2$, weak sign-symmetry gives $a_{12} a_{21} \ge 0$, so $c_2 = a_{11} a_{22} - a_{12} a_{21} \le a_{11} a_{22} \le \left(\frac{a_{11} + a_{22}}{2}\right)^2 = c_1^2$. For $n = 3$, the three $2 \times 2$ Sylvester–Dodgson identities

$$A[\{i, j\}] A[\{i, k\}] - \det(A) A[\{i\}] = A[\{i, j\}, \{i, k\}] A[\{i, k\}, \{i, j\}] \ge 0$$

sum to $\det(A)(a_{11} + a_{22} + a_{33}) \le p_{12} p_{13} + p_{12} p_{23} + p_{13} p_{23} \le \frac{1}{3}(p_{12} + p_{13} + p_{23})^2$, dividing by $9$ to give $c_1 c_3 \le c_2^2$. Likewise $p_{ij} \le a_{ii} a_{jj}$ yields $c_0 c_2 \le c_1^2$. $\square$

### 2.2 The Unified Parameterized Family $\mathcal{F}_n(M, r, \delta_c, \rho)$

Consider first the unperturbed boundary matrix $A_n(M, r)$ ($M > 0$, $0 < r < 1$) with $c = 1 - r$ and $y = M(1 - r)$:

$$(A_n)_{ij} = \begin{cases} 1 & i = j < n, \\ c & j < i < n, \\ 0 & i < j < n, \\ 1 & i < n,\; j = n, \\ y & i = n,\; j < n, \\ M & i = j = n. \end{cases}$$

For every subset $\alpha \subseteq \{1, \dots, n\}$, its principal minor has the exact closed form $A_n[\alpha] = 1$ if $n \notin \alpha$ and $A_n[\alpha] = M r^{|\alpha| - 1}$ if $n \in \alpha$, giving characteristic polynomial $\det(\lambda I - A_n) = \lambda (\lambda - 1)^{n-1} - M (\lambda - r)^{n-1}$. Because the leading $(n-1) \times (n-1)$ block is lower triangular, $A_n$ lies on the boundary of GKK (non-strict).

To push $A_n$ into the **interior** of both strict GKK and strict $\tau$-matrices simultaneously, we apply a two-parameter perturbation:
1. Reduce the strictly lower-triangular entries slightly to $c = (1 - r) - \delta_c$ (with $0 < \delta_c \ll r^{n-1}$), making all Hadamard–Fischer inequalities involving index $n$ strictly positive.
2. Fill the strictly upper-triangular entries of the leading $(n-1) \times (n-1)$ block with $(A)_{ij} = c \cdot \rho^{j - i}$ ($i < j < n$, $0 < \rho \ll 1$). The resulting leading block is **diagonally similar to a real symmetric positive definite matrix** via $D = \operatorname{diag}(1, \rho^{1/2}, \rho, \dots, \rho^{(n-2)/2})$, ensuring that all leading principal submatrices have real positive eigenvalues satisfying strict Cauchy interlacing while making every dispersal-$1$ almost-principal minor product strictly positive.

Clearing denominators by a positive integer factor $D$ yields pure integer witnesses preserving all spectral, minor, stability, Varga, and Newton properties identically:

| Witness | Parameters $(n, M, r, \delta_c, \rho)$ | Scale $D$ | Certified Properties |
|:---|:---|---:|:---|
| $B_4$ | $(4, 25, 1/25, 1/50000, 1/100)$ | $5 \times 10^8$ | Strict GKK ($15$ PMs, $24$ APs $> 0$), strict $\tau$, positively stable, $c_2^2 < c_1 c_3$, and $3 e_1 e_3 > 2 e_2^2$ |
| $B_5$ | $(5, 100, 1/30, 1/2000000, 1/500)$ | $7.5 \times 10^{14}$ | Strict GKK ($31$ PMs, $80$ APs $> 0$), strict $\tau$, **unstable** ($\operatorname{Re}(\lambda) < 0$), violates Varga |
| $S_5$ | $(5, 25, 1/10, 1/50000, 1/200)$ | $4 \times 10^{11}$ | Strict GKK ($31$ PMs, $80$ APs $> 0$), strict $\tau$, **positively stable**, $|\arg(\lambda - l)| > \frac{\pi}{3} > \frac{3\pi}{10}$ |

### 2.3 Exact Algebraic Proof Techniques (Zero Floating-Point Approximation)

- **Strict GKK verification (`checkStrictGKK_sound`):** Verified directly from the definition of all $2^n - 1$ principal minors and all dispersal-$1$ almost-principal minor products $A[\alpha, \beta] A[\beta, \alpha] > 0$ using verified row-$0$ Laplace expansion in $\mathbb{Z}$.
- **Strict $\tau$-matrix certification (`checkTauCert_sound`):** For every nonempty principal submatrix $A(\alpha)$ of order $k \ge 2$ with characteristic polynomial $p_\alpha$, we exhibit an explicit integer interval $[a_\alpha, b_\alpha]$ ($a_\alpha \ge 0$) such that:
  1. Every coefficient of the shifted reversed polynomial $(-1)^k p_\alpha(a_\alpha - t)$ is strictly positive, proving $p_\alpha(x) \neq 0$ for all $x \le a_\alpha$ (so $l(A(\alpha)) > a_\alpha$).
  2. $p_\alpha(a_\alpha) \cdot p_\alpha(b_\alpha) < 0$, proving by the Intermediate Value Theorem that $p_\alpha$ has a real root in $(a_\alpha, b_\alpha)$ (so $l(A(\alpha)) < b_\alpha$).
  3. For every strict inclusion $\emptyset \neq \beta \subsetneq \alpha$, $b_\alpha \le a_\beta$, proving strict monotonicity $l(A(\alpha)) < l(A(\beta))$.
- **Stability, Instability, and Varga violation via Vieta + IVT (`degree4_poly_positive_stable`, `degree5_poly_unstable_of_three_roots`, `degree5_poly_stable_and_varga_violation`):**
  - For $B_4$: two IVT-certified positive real roots $r_1 < r_2$ with no real root $\le 0$ and $r_1 + r_2 < \operatorname{tr}(B_4)$ force all four eigenvalues into the open right half-plane.
  - For $B_5$: three IVT-certified positive real roots $r_1 < r_2 < r_3$ satisfy $r_1 + r_2 + r_3 > \operatorname{tr}(B_5)$, forcing the remaining conjugate pair to satisfy $\operatorname{Re}(\lambda_4) + \operatorname{Re}(\lambda_5) < 0$, hence $\operatorname{Re}(\lambda) < 0$.
  - For $S_5$: three IVT-certified positive real roots $r_1 < r_2 < r_3$ give tight Vieta bounds on the remaining pair $z_1 + z_2 = 2\alpha$ and $z_1 z_2 = N$ showing $0 < r_1 < \alpha$ and $N - \alpha^2 > 3(\alpha - r_1)^2$, which simultaneously proves $z_1, z_2$ are non-real conjugates with $\operatorname{Re}(z_i) = \alpha > 0$ (positive stability) and $\cos \arg(z - r_1) < \frac{1}{2} = \cos(\frac{\pi}{3})$, hence $|\arg(z - r_1)| > \frac{\pi}{3} > \frac{3\pi}{10} = \frac{\pi}{2} - \frac{\pi}{5}$.
- **Extension to all orders $n \ge 4$ and $n \ge 5$ (`padDiag_isGKK`, `padDiag_isTauMatrix`, `padDiag_isPositiveStable`):** Block-diagonal padding $A \oplus d I_m$ ($d > 0$) preserves GKK, $\tau$-matrix, and positive stability properties. Because $B_4$ satisfies $3 e_1(B_4) e_3(B_4) > 2 e_2(B_4)^2$, the limit $\lim_{d \to 0^+} (c_2(B_4 \oplus d I_{n-4})^2 - c_1(B_4 \oplus d I_{n-4}) c_3(B_4 \oplus d I_{n-4}))$ is strictly negative for every $n \ge 4$, so continuity at $d = 0$ yields a positively stable GKK $\tau$-matrix violating Newton's inequality in every dimension $n \ge 4$. Similarly $B_5 \oplus I_{n-5}$ yields an unstable GKK $\tau$-matrix in every dimension $n \ge 5$.

---

## 3. Scope and Limitations

- **Umbrella scope of `FORM-20124`:** Holtz & Schneider (2002) is a 5-problem compendium (`FORM-20124-B1`). This submission resolves **Problem 1a**, **Problem 3a(ii–iv)**, **Problem 3b(ii–iv)**, **Problem 3c(ii–iv) at $n = 5$**, and **Problem 5 & 5b** (for all orders $n \ge 1$, sharp at $n = 4$). It does **not** resolve:
  - **Problem 1 (full closure characterization):** Which boundary GKK matrices (in particular Holtz's Toeplitz–Hessenberg matrices $A_{n,k,t}$) lie in the closure of strict GKK $\tau$-matrices.
  - **Problem 2 (minimal dispersal $d$):** Our $5 \times 5$ counterexamples are strictly weakly sign-symmetric ($d = 1$), not sign-symmetric for dispersal $d \ge 2$; the minimal dispersal $d$ sufficient for stability remains open.
  - **Problem 3a–c for class (i):** The exact threshold inside Holtz's specific Toeplitz–Hessenberg family $A_{n,k,t}$ (class (i)) is not treated; our construction resolves the general classes (ii) GKK $\tau$, (iii) GKK, and (iv) $\tau$.
  - **Problem 3c for general $n > 5$:** While our $5 \times 5$ matrix $S_5$ refutes Problem 3c at $n = 5$ (and continuity of $A_5(M, 1/50) \oplus I_{n-5}$ near the stability crossing produces violations for arbitrary $n \ge 5$), only the explicit $n = 5$ strict GKK $\tau$-matrix $S_5$ is formalized in Lean 4 here.
  - **Problem 4 (principal minor assignment)** and **Problem 5a ($M$-matrices, already proved by Holtz 2005)** are outside the scope of this work.
- **Dependency on classical low-order theorems for Problem 3a/3b:** While our Lean formalization proves sharpness of Newton's inequalities at $n \le 3$ from scratch, the conclusion $\max n = 4$ for Problems 3a and 3b combines our formalized $n = 5$ counterexample $B_5$ with the classical theorems of Carlson (1974) and Mehrmann (1984) for $n \le 4$.

---

## 4. Verification and Reproduction

### Lean 4.36.0 Machine Verification

The formalization in `GKKTauCounterexamples.lean` compiles against Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

```bash
python3 tools/lean_check.py --require-compile solutions/FORM-20124/gkk-tau-counterexamples/GKKTauCounterexamples.lean
```

### Exact Rational Python Verification

The standalone standard-library script `check.py` independently verifies $B_4$, $B_5$, and $S_5$ using exact `fractions.Fraction` arithmetic (zero floating-point operations):

```bash
python3 solutions/FORM-20124/gkk-tau-counterexamples/check.py
```

---

## 5. References

1. O. Holtz and H. Schneider, *Open problems on GKK $\tau$-matrices*, Linear Algebra and its Applications 345(1–3), 263–267, 2002. [DOI:10.1016/S0024-3795(01)00492-X](https://doi.org/10.1016/s0024-3795(01)00492-x) | [arXiv:math/0109030](https://arxiv.org/abs/math/0109030)
2. O. Holtz, *Not all GKK $\tau$-matrices are stable*, Linear Algebra and its Applications 291, 235–244, 1999. [arXiv:math/0512586](https://arxiv.org/abs/math/0512586)
3. O. Holtz, *$M$-matrices satisfy Newton's inequalities*, Proceedings of the American Mathematical Society 133(3), 711–717, 2005. [DOI:10.1090/S0002-9939-04-07576-8](https://doi.org/10.1090/s0002-9939-04-07576-8) | [arXiv:math/0512610](https://arxiv.org/abs/math/0512610)
4. D. Carlson, *Weakly sign-symmetric matrices and some determinantal inequalities*, Colloquium Mathematicum 17, 123–129, 1967.
5. D. Carlson, *A class of positive stable matrices*, Journal of Research of the National Bureau of Standards Section B 78, 1–2, 1974.
6. G. M. Engel and H. Schneider, *The Hadamard–Fischer inequality for a class of matrices defined by eigenvalue monotonicity*, Linear and Multilinear Algebra 4, 155–176, 1976.
7. V. Mehrmann, *On some conjectures on the spectra of $\tau$-matrices*, Linear and Multilinear Algebra 16, 101–112, 1984.
8. R. S. Varga, *Recent results in linear algebra and its applications*, Proceedings of the Third Seminar of Numerical Applied Mathematics, Novosibirsk, 5–15, 1978.
