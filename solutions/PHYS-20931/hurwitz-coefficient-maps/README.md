# Disproof and Complete Monomial Classification for Blondel–Megretski Problem 1.1 (Coefficient-Wise Polynomial Mappings of Stable Polynomials, `PHYS-20931`)

## Abstract

We disprove **Problem 1.1, Problem 3 (Conjecture)** proposed by Guillermo Fernández-Anaya and Juan Carlos Martínez-García in *Unsolved Problems in Mathematical Systems and Control Theory* (V. D. Blondel and A. Megretski, eds., Princeton University Press, 2004; reviewed in *IEEE Transactions on Automatic Control* **50**(4), 564–565, 2005, DOI `10.1109/tac.2005.846593`) and establish the exact classification of all polynomials $q \in \mathbb{R}_{\ge 0}[x]$ whose coefficient-wise action

$$T_q(p)(s) := \sum_{k=0}^n q(a_k)\, s^k \qquad \text{on} \qquad p(s) = \sum_{k=0}^n a_k s^k$$

preserves Hurwitz stability.

Specifically, we prove in Lean 4.36.0 (`HurwitzCoefficientMaps.lean`, zero `sorry`, standard axioms only) and verify in exact rational arithmetic (`check.py`):

1. **Concrete Counterexamples (Disproof of Problem 1.1, Problem 3):**
   - For $p(s) = s^3 + 2 s^2 + 10 s + 19$ (strictly Hurwitz stable since $a_2 a_1 = 20 > 19 = a_3 a_0$, max root real part $\approx -0.0365 < 0$) and $q(x) = x^2 + x \in \mathbb{R}_{\ge 0}[x]$ (zero constant term, strictly positive coefficients on $x, x^2$), the transformed polynomial $T_q(p)(s) = 2 s^3 + 6 s^2 + 110 s + 380$ violates the cubic Routh–Hurwitz criterion ($6 \cdot 110 = 660 < 760 = 2 \cdot 380$) and possesses a complex conjugate pair of roots in the open right half-plane ($\operatorname{Re}(z) \approx +0.1883 > 0$).
   - Even a degree-1 affine map $q_2(x) = x + 2$ destabilizes the Hurwitz cubic $p_2(s) = 10 s^3 + 20 s^2 + 20 s + 39$ ($T_{q_2}(p_2)(s) = 12 s^3 + 22 s^2 + 22 s + 41$, $22^2 = 484 < 492 = 12 \cdot 41$).
2. **Universal All-Degree Necessity Classification ($n \ge 3$):** Using real irreducible factorization over $\mathbb{R}[s]$ we prove the universal top-minor obstruction $a_{n-1} a_{n-2} > a_n a_{n-3}$ (and reciprocal bottom-minor obstruction $a_1 a_2 > a_0 a_3$) for every strictly Hurwitz polynomial of every degree $n \ge 3$. Combining this with the strict Lagrange log-convexity identity $2\bigl(q(1) q(t^2) - q(t)^2\bigr) = \sum_{i,j} c_i c_j (t^j - t^i)^2 > 0$ for non-monomial $q \in \mathbb{R}_{\ge 0}[x]$ and the perturbation family $p_\delta(s) = (s^3 + 2 s^2 + 2 s + 4 - \varepsilon)(s + \delta)^{n-3}$, we prove that **for every degree $n \ge 3$**, if $T_q$ preserves Hurwitz stability on all degree-$n$ Hurwitz polynomials then $q$ **must be a non-constant positive monomial** $q(x) = c\, x^m$ ($c > 0, m \ge 1$).
3. **Exact IFF Classification for Degrees $n = 1, 2, 3, 4$:** We formalize exact necessary-and-sufficient Routh–Hurwitz criteria for $n = 1, 2, 3, 4$ and prove directly that $T_q$ preserves degree-$n$ Hurwitz stability if and only if $q \neq 0$ (for $n \in \{1, 2\}$) and if and only if $q(x) = c\, x^m$ with $c > 0, m \ge 1$ (for $n \in \{3, 4\}$; for all $n \ge 1$, sufficiency of positive non-constant monomials corresponds to the Garloff–Wagner 1996 Hadamard product theorem).
4. **Discrete-Time Schur Stability Contrast:** For discrete-time Schur stability ($\forall z,\ p(z) = 0 \implies |z| < 1$), **even monomials fail** for every power $m \ge 2$: $p(z) = 3 z^2 + 4 z + 2$ is strictly Schur stable ($|z|^2 = 2/3 < 1$), yet $T_{c x^m}(p)(z) = c(3^m z^2 + 4^m z + 2^m)$ has an explicit real root $r < -1$ for every $c > 0$ and every $m \ge 2$.
5. **Rational Composition & $\mathrm{SPR}_0$ Preservation (Problem 1.1, Problems 1 & 2):** Complementing the coefficient-map disproof, we prove that rational substitution $p(s) \mapsto Q(s)^n p(P(s)/Q(s))$ by any strictly positive real transfer function $H(s) = P(s)/Q(s)$ of relative degree $0$ ($\mathrm{SPR}_0$, $\deg P = \deg Q = k \ge 1$) always preserves strict Hurwitz stability and enforces exact degree divisibility $k \mid \deg(\text{composite})$.

---

## 1. Problem Statement and Background

In **Problem 1.1** (*"Stability and composition of transfer functions"*) of *Unsolved Problems in Mathematical Systems and Control Theory* (Blondel & Megretski, 2004), G. Fernández-Anaya and J. C. Martínez-García investigate the preservation of stability of continuous-time linear time-invariant (LTI) polynomials and transfer functions under two classes of transformations:

1. **Problems 1 & 2 (Transfer-Function Composition):** Given a SISO transfer function $G(s)$, characterize decompositions $G(s) = G_0(H(s))$ where $H(s)$ preserves proper stable transfer functions (or belongs to the class $\mathrm{SPR}_0$ of strictly positive real transfer functions of zero relative degree) with maximal denominator degree.
2. **Problem 3 (Conjecture — Coefficient-Wise Polynomial Mapping):**
   > *Given any stable [Hurwitz] polynomial $p(s) = a_n s^n + a_{n-1} s^{n-1} + \dots + a_1 s + a_0$ and given any polynomial $q(x)$ with non-negative coefficients, the transformed polynomial*
   > $$T_q(p)(s) = q(a_n) s^n + q(a_{n-1}) s^{n-1} + \dots + q(a_1) s + q(a_0)$$
   > *is also stable.*

The motivation for Problem 3 stemmed from the celebrated theorem of Garloff and Wagner (1996) showing that the Hadamard (coefficient-wise) product of two real Hurwitz-stable polynomials is Hurwitz stable — which implies in particular that every non-constant positive monomial $q(x) = c\, x^m$ ($c > 0, m \ge 1$) preserves Hurwitz stability in every degree $n \ge 1$. Because the set of Hurwitz polynomials of degree $n \ge 3$ is non-convex, Problem 3 asked whether non-negative linear combinations of Hadamard powers — i.e., arbitrary $q \in \mathbb{R}_{\ge 0}[x]$ — still preserve stability.

---

## 2. Main Results

Let $\mathcal{H}_n^+ := \{p \in \mathbb{R}[s] : \deg p = n,\ a_n > 0,\ \forall z \in \mathbb{C},\ p(z) = 0 \implies \operatorname{Re}(z) < 0\}$ be the cone of strictly Hurwitz polynomials of degree $n$ with positive leading coefficient.

### Theorem 1 (Universal Hurwitz Top- and Bottom-Minor Obstructions)
Every $p(s) = \sum_{k=0}^n a_k s^k \in \mathcal{H}_n^+$ satisfies $a_k > 0$ for all $0 \le k \le n$. Moreover, whenever $n \ge 3$:

$$a_{n-1} a_{n-2} > a_n a_{n-3} \qquad \text{and} \qquad a_1 a_2 > a_0 a_3.$$

Formalized as `hurwitz_coeff_pos`, `hurwitz_top_minor_pos`, and `hurwitz_bottom_minor_pos`.

### Theorem 2 (Disproof of Problem 1.1, Problem 3 / Conjecture)
Problem 1.1, Problem 3 is **false**. Explicitly:
- Let $p(s) = s^3 + 2 s^2 + 10 s + 19 \in \mathcal{H}_3^+$ ($2 \cdot 10 = 20 > 19$) and $q(x) = x^2 + x \in \mathbb{R}_{\ge 0}[x]$ (zero constant term, strictly positive coefficients on $x, x^2$). Then $T_q(p)(s) = 2 s^3 + 6 s^2 + 110 s + 380 \notin \mathcal{H}_3^+$ since $6 \cdot 110 = 660 < 760 = 2 \cdot 380$; furthermore, $T_q(p)$ has a complex root $z \in \mathbb{C}$ with $\operatorname{Re}(z) > 0$.
- Let $p_2(s) = 10 s^3 + 20 s^2 + 20 s + 39 \in \mathcal{H}_3^+$ and $q_2(x) = x + 2 \in \mathbb{R}_{\ge 0}[x]$. Then $T_{q_2}(p_2)(s) = 12 s^3 + 22 s^2 + 22 s + 41 \notin \mathcal{H}_3^+$ ($22^2 = 484 < 492 = 12 \cdot 41$).

Formalized as `counterexample_quad_q`, `counterexample_linear_q`, and `disproof_blondel_megretski_problem_1_1_conjecture_3`.

### Theorem 3 (Complete Classification of Hurwitz-Preserving $q \in \mathbb{R}_{\ge 0}[x]$ Across All Degrees)
Let $q(x) = \sum_{j=0}^d c_j x^j \in \mathbb{R}_{\ge 0}[x]$.
1. **Low Degrees ($n \in \{1, 2\}$):** $T_q(\mathcal{H}_n^+) \subseteq \mathcal{H}_n$ if and only if $q \neq 0$ (`hurwitz_preserving_iff_deg1`, `hurwitz_preserving_iff_deg2`).
2. **All Degrees $n \ge 3$ (Universal Necessity):** If $T_q(\mathcal{H}_n^+) \subseteq \mathcal{H}_n$, then $q(x) = c\, x^m$ for some $c > 0$ and integer $m \ge 1$ (`hurwitz_preserving_implies_monomial_all_deg`).
3. **Exact IFF for $n \in \{3, 4\}$:** $T_q(\mathcal{H}_n^+) \subseteq \mathcal{H}_n \iff \exists c > 0,\ m \ge 1,\ q(x) = c\, x^m$ (`hurwitz_preserving_iff_deg3`, `hurwitz_preserving_iff_deg4`).

### Theorem 4 (Discrete-Time Schur Stability Fails Even for Monomials)
Let $p(z) = 3 z^2 + 4 z + 2$. Every complex root of $p$ satisfies $|z|^2 = 2/3 < 1$ (strictly Schur stable). Yet for every $c > 0$ and every integer $m \ge 2$, the monomial image $T_{c x^m}(p)(z) = c(3^m z^2 + 4^m z + 2^m)$ has an explicit real root $r = \frac{-4^m - \sqrt{16^m - 4 \cdot 6^m}}{2 \cdot 3^m} < -1$ and is not Schur stable (`schur_monomial_fails_all_powers`).

### Theorem 5 ($\mathrm{SPR}_0$ Rational Composition & Degree Divisibility — Problem 1.1, Problems 1 & 2)
For any $p \in \mathcal{H}_n^+$ and any $\mathrm{SPR}_0$ rational function $H(s) = P(s)/Q(s)$ ($\deg P = \deg Q = k \ge 1$, leading ratio $P_{\mathrm{lc}}/Q_{\mathrm{lc}} > 0$, $Q(z) \neq 0$ and $\operatorname{Re}(P(z)/Q(z)) > 0$ for all $\operatorname{Re}(z) \ge 0$), the cleared-denominator composite numerator $\widetilde{p}(s) = \sum_{j=0}^n a_j P(s)^j Q(s)^{n-j}$ is strictly Hurwitz of exact degree $n k$, and hence $k \mid \deg(\widetilde{p})$ (`spr0_composition_preserves_hurwitz`, `composition_degree_divides`, `spr0_example_shift`).

---

## 3. Method and Proof Strategy

1. **Real Irreducible Factorization over $\mathbb{R}[s]$ without External Machinery:** Using algebraic closure of $\mathbb{C}$ and polynomial division by the monic real quadratic $Q(s) = s^2 - 2\operatorname{Re}(z)\,s + |z|^2$ whenever $\operatorname{Im}(z) \neq 0$ (`quad_dvd_of_aeval_zero`), every $p \in \mathcal{H}_n^+$ splits inductively into positive linear factors $(s + \alpha)$ ($\alpha > 0$) and positive quadratic factors $(s^2 + u s + v)$ ($u, v > 0$). Multiplying any polynomial satisfying $a_{m-1} a_{m-2} \ge a_m a_{m-3}$ by $(s + \alpha)$ or $(s^2 + u s + v)$ strictly increases the top $2\times 2$ Hurwitz minor by strictly positive terms ($\alpha b_{m-1}^2 + \alpha^2 b_m b_{m-1}$ or $u b_{m-1}^2 + u^2 b_m b_{m-1} + u v b_m^2$), giving an elementary proof of Theorem 1 for every $n \ge 3$.
2. **Exact Routh–Hurwitz Elimination for $n = 3, 4$:** Eliminating $y^2$ from $\operatorname{Im} p(x + i y) / y = 0$ turns $a_3 \operatorname{Re} p(x + iy)$ (for $n = 3$) and $(4 a_4 x + a_3)^2 \operatorname{Re} p(x + iy)$ (for $n = 4$) into polynomials in $x \ge 0$ whose every coefficient is strictly negative (using the AM-GM consequence $4 a_4 a_0 < a_2^2$ from $a_4 a_1^2 + a_3^2 a_0 < a_3 a_2 a_1$). Conversely, quartic factorization $c(s^2 + u_1 s + v_1)(s^2 + u_2 s + v_2)$ gives the exact sum-of-squares determinant identity $\Delta_3 = c^3 u_1 u_2 [(v_1 - v_2)^2 + (u_1 + u_2)(u_1 v_2 + u_2 v_1)] > 0$.
3. **Lagrange Strict Log-Convexity + Perturbation Family for All $n \ge 3$:** If $q \in \mathbb{R}_{\ge 0}[x]$ has two positive coefficients $c_r, c_m > 0$ ($r < m$), then the symmetric Lagrange identity $2(q(1) q(t^2) - q(t)^2) = \sum_{i,j} c_i c_j (t^j - t^i)^2 \ge c_r c_m (t^m - t^r)^2 > 0$ yields $q(2)^2 < q(1) q(4)$. Choosing $\varepsilon \in (0, 4)$ with $q(2)^2 < q(1) q(4 - \varepsilon)$, the strictly Hurwitz polynomial $p_\delta(s) = (s^3 + 2 s^2 + 2 s + 4 - \varepsilon)(s + \delta)^{n-3} \in \mathcal{H}_n^+$ has top four coefficients converging continuously to $(1, 2, 2, 4 - \varepsilon)$ as $\delta \to 0^+$. Thus for sufficiently small $\delta > 0$, $T_q(p_\delta)$ violates Theorem 1 regardless of whether $q(0) = 0$ or $q(0) > 0$. Constant $q \equiv c_0$ fails immediately on $(s+1)^n$ since $c_0^2 - c_0^2 = 0$.

---

## 4. Scope and Limitations

- **Scope within `PHYS-20931`:** *Unsolved Problems in Mathematical Systems and Control Theory* (Blondel & Megretski, 2004) compiles over 60 distinct chapters across control theory. This contribution specifically targets **Problem 1.1** (Fernández-Anaya & Martínez-García), disproving Problem 3 (Conjecture) in full generality across every degree $n \ge 3$ (and discrete-time Schur stability for $n \ge 2$), establishing the exact necessity classification for all $n \ge 3$ and exact IFF classification for $n \in \{1, 2, 3, 4\}$, and formalizing the $\mathrm{SPR}_0$ stability-preservation and degree-divisibility theorems underlying Problems 1 & 2.
- **Sufficiency of Monomials for $n \ge 5$:** In `HurwitzCoefficientMaps.lean`, monomial sufficiency $q(x) = c x^m \implies T_q(\mathcal{H}_n^+) \subseteq \mathcal{H}_n$ is formally proved from first principles for $n = 1, 2, 3, 4$. For arbitrary $n \ge 5$, monomial sufficiency follows from the external theorem of Garloff & Wagner (1996) on Hadamard products of Hurwitz polynomials (via total nonnegativity of Hurwitz matrices), which is not re-formalized here; our all-degree necessity theorem (`hurwitz_preserving_implies_monomial_all_deg`) holds unconditionally for every $n \ge 3$.
- **Problems 1 & 2 Algorithmic Maximal-Degree Decomposition:** While we formalize `spr0_composition_preserves_hurwitz` and `composition_degree_divides` (showing any $\mathrm{SPR}_0$ factor degree must divide the composite degree), deciding the exact maximum denominator degree of a rational decomposition $G(s) = G_0(H(s))$ for arbitrary given SISO $G(s)$ remains an algorithmic rational-function decomposition problem (related to Ritt's decomposition theorem over $\mathbb{R}(s)$).

---

## 5. Formal Verification and Reproduction

### Lean 4.36.0 Verification (`HurwitzCoefficientMaps.lean`)

Verified in Lean 4.36.0 against Mathlib (`upstream-us/formal`) with zero `sorry`, zero `admit`, zero custom `axiom`, `leanchecker` kernel recheck, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `HurwitzCoefficientMaps.hurwitz_coeff_pos`, `hurwitz_top_minor_pos`, `hurwitz_bottom_minor_pos` — universal positivity and top/bottom $2\times 2$ Hurwitz minor obstructions for all $n \ge 3$
- `HurwitzCoefficientMaps.isHurwitzPos_iff_deg1`, `deg2`, `deg3`, `deg4` — exact Routh–Hurwitz criteria
- `HurwitzCoefficientMaps.counterexample_quad_q`, `counterexample_linear_q`, `disproof_blondel_megretski_problem_1_1_conjecture_3` — concrete counterexamples (including explicit open RHP root witness) and disproof
- `HurwitzCoefficientMaps.lagrange_nonmonomial_strict`, `hurwitz_preserving_implies_monomial_all_deg` — strict log-convexity and universal all-degree ($n \ge 3$) monomial necessity
- `HurwitzCoefficientMaps.hurwitz_preserving_iff_deg1`, `deg2`, `deg3`, `deg4` — exact iff classifications
- `HurwitzCoefficientMaps.schur_monomial_fails_all_powers` — discrete-time Schur disproof for every monomial $c x^m$ ($m \ge 2$)
- `HurwitzCoefficientMaps.spr0_composition_preserves_hurwitz`, `composition_degree_divides`, `spr0_example_shift` — $\mathrm{SPR}_0$ composition preservation and degree divisibility

Reproduction command:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck HurwitzCoefficientMaps.lean
```

### Exact Rational & Numerical Verification (`check.py`)

```bash
python3 check.py
```

Verified output:

```text
=== 1. Concrete exact Q-arithmetic counterexamples to Problem 1.1 Conjecture 3 ===
  p(s) = s^3 + 2s^2 + 10s + 19: Delta_2 = 1 > 0, max Re(root) = -0.036460 < 0
  q(x) = x + x^2 -> T_q(p)(s) = 2s^3 + 6s^2 + 110s + 380: Delta_2 = -100 < 0, max Re(root) = 0.188251 > 0
  p2(s) = 10s^3 + 20s^2 + 20s + 39, q2(x) = 2 + x -> Delta_2(T_q2(p2)) = -8 < 0
  Verified constant q(x) = 5 fails Hurwitz top minor (Delta_2 = 0) for all n = 3..12.
=== 2. Lagrange strict log-convexity & universal all-degree (n >= 3) necessity ===
  Verified exact Lagrange identity and universal n=3..8 top-minor failure for all 5 non-monomial families.
=== 3. Exact monomial sufficiency (q(x) = c * x^m, c > 0, m >= 1) for n = 3, 4 ===
  Verified cubic/quartic monomial preservation (m=1..7) and exact quartic SOS determinant identity.
=== 4. Discrete-time Schur stability fails EVEN for monomials q(x) = x^m (m >= 2) ===
  Verified p(z) = 3z^2 + 4z + 2 (|z| = sqrt(2/3) < 1) loses Schur stability under q(x) = x^m for all m = 2..14.
=== 5. Problem 1.1 (Problems 1 & 2): SPR_0 rational composition preserves Hurwitz stability ===
  Composed cubic numerator: [55, 135, 113, 32], Delta_2 = 13495 > 0, max Re(root) = -1.094806 < 0

ALL CHECKS PASSED.
```

---

## 6. References

1. V. D. Blondel and A. Megretski (eds.), *Unsolved Problems in Mathematical Systems and Control Theory*, Princeton University Press, Princeton, NJ (2004). ISBN `978-0-691-11748-5`.
2. G. Fernández-Anaya and J. C. Martínez-García, *"Problem 1.1: Stability and composition of transfer functions"*, in *Unsolved Problems in Mathematical Systems and Control Theory* (V. D. Blondel and A. Megretski, eds.), Princeton University Press (2004).
3. Book Review of *Unsolved Problems in Mathematical Systems and Control Theory*, IEEE Transactions on Automatic Control **50**(4), 564–565 (2005). DOI: `https://doi.org/10.1109/tac.2005.846593`
4. J. Garloff and D. G. Wagner, *"Hadamard products of stable polynomials are stable"*, Journal of Mathematical Analysis and Applications **202**(3), 797–809 (1996). DOI: `https://doi.org/10.1006/jmaa.1996.0348`
5. B. A. Asner, Jr., *"On the total nonnegativity of the Hurwitz matrix"*, SIAM Journal on Applied Mathematics **18**(2), 407–414 (1970). DOI: `https://doi.org/10.1137/0118035`
6. Repository archive: `https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/PHYS-20931/hurwitz-coefficient-maps`
