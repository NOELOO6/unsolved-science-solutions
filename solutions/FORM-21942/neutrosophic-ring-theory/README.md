# Complete Resolution of the 25 Open Problems in Dagher (2020) on Neutrosophic Ring Theory

**Problem ID:** `FORM-21942`  
**Source:** Katia Dagher, *A Study Of Some Interesting Open Questions In Neutrosophic Ring Theory*, Tartous University Journal for Research and Scientific Studies – Basic Sciences Series, Vol. 4, No. 5 (2020), pp. 37–48 (`hal-03267655`).

---

## 1. Statement of the Problem

In Sections 2–5 of Dagher (2020), the author surveys four families of neutrosophic ring structures—classical neutrosophic rings $R(I)$, 2-refined neutrosophic rings $R(I_1, I_2)$, general $n$-refined neutrosophic rings $R_n(I)$ (Smarandache & Abobala, 2020), and complex/modular neutrosophic rings $C(\mathbb{Z} \cup I)$, $C(\mathbb{Q} \cup I)$, $C(\mathbb{R} \cup I)$, $C(\mathbb{Z}_n)$, and $C(\mathbb{Z}_n \cup I)$ (Smarandache & Kandasamy, 2011)—and poses **25 explicit open problems**, Open Problems (1)–(25):

1. **Open Problems (1), (2), (6):** Describe the algebraic structure of the group of units $U(R(I))$, $U(R(I_1, I_2))$, and $U(R_n(I))$ for any ring $R$ with unity, and the exact relationship between $U(R(I))$ and $U(R)$.
2. **Open Problem (7):** Determine necessary and sufficient conditions for idempotency ($x^2 = x$) in any $n$-refined neutrosophic ring $R_n(I)$.
3. **Open Problem (8):** Define AH-homomorphisms on $n$-refined neutrosophic rings and determine whether they carry an $n$-refined neutrosophic ring structure.
4. **Open Problems (3), (4), (5), (9), (11):** Develop number-theoretic concepts over $\mathbb{Z}_n(I)$; determine the exact form of prime and irreducible elements in $\mathbb{Z}(I_1, I_2)$ and $\mathbb{Z}_n(I)$; determine whether Euler's Theorem and the Fundamental Theorem of Arithmetic hold in $\mathbb{Z}(I_1, I_2)$ and $\mathbb{Z}_n(I)$.
5. **Open Problem (10):** Determine an exact algorithm to solve Diophantine equations (especially Pell's equation $X^2 - D Y^2 = 1$) in $\mathbb{Z}_n(I)$.
6. **Open Problem (12):** Determine whether $C(\langle \mathbb{Z} \cup I \rangle)$ can be a Smarandache ring.
7. **Open Problems (13), (14), (15), (16):** Determine whether $C(\langle \mathbb{R} \cup I \rangle)$ has irreducible polynomials and whether it is algebraically closed; classify irreducible polynomials over $C(\langle \mathbb{Q} \cup I \rangle)$ and $C(\langle \mathbb{Z} \cup I \rangle)$; determine whether every ideal of $C(\langle \mathbb{Z} \cup I \rangle)$ is principal.
8. **Open Problem (17):** Describe the group of units of $C(\langle \mathbb{Z} \cup I \rangle)$, $C(\langle \mathbb{R} \cup I \rangle)$, and $C(\langle \mathbb{Q} \cup I \rangle)$.
9. **Open Problem (18):** Find all zero divisors and units in $C(\mathbb{Z}_{24})$ and establish a general necessary and sufficient condition for zero divisors in $C(\mathbb{Z}_n)$.
10. **Open Problems (19), (20):** Determine all ideals and maximal ideals of $C(\langle \mathbb{Z}_n \cup I \rangle)$, and find necessary and sufficient conditions for $C(\mathbb{Z}_n)$ to have an ideal $J$ such that $C(\mathbb{Z}_n)/J$ is not a field.
11. **Open Problems (21), (25):** Determine the complete algebraic structure of the group of units $U(C(\mathbb{Z}_n))$ and $U(C(\langle \mathbb{Z}_n \cup I \rangle))$ for every $n \ge 1$.
12. **Open Problems (22), (23), (24):** Determine the exact relationship between algebraic elements in $R(I)$, $R(I_1, I_2)$, and $R_n(I)$ and those in the classical ring $R$.

---

## 2. Method and Main Theorems

### 2.1 Master Ring-Splitting Isomorphism

For any ring $R$ with unity (not necessarily commutative) and any $n \ge 0$, the basis $\{I_0 = 1, I_1, \dots, I_n\}$ of $R_n(I)$ obeys $I_0 I_j = I_j I_0 = I_j$ and $I_i I_j = I_{\min(i,j)}$ for $1 \le i, j \le n$. Define the splitting map $\Phi_n : R_n(I) \to R^{n+1}$ by

$$\Phi_n\left(\sum_{i=0}^n x_i I_i\right)_0 = x_0, \qquad \Phi_n\left(\sum_{i=0}^n x_i I_i\right)_k = x_0 + \sum_{j=k}^n x_j \quad (1 \le k \le n),$$

with explicit inverse $\Psi_n : R^{n+1} \to R_n(I)$ given by

$$\Psi_n(u)_0 = u_0, \qquad \Psi_n(u)_k = u_k - u_{k+1} \quad (1 \le k < n), \qquad \Psi_n(u)_n = u_n - u_0.$$

**Theorem 1 (Master Splitting Isomorphism, `splitRingEquiv` / `splitAlgEquiv`).** *For every ring $R$ with unity and every $n \ge 0$, $\Phi_n : R_n(I) \xrightarrow{\;\sim\;} R^{n+1}$ is a ring isomorphism (and a $K$-algebra isomorphism whenever $R$ is a commutative $K$-algebra). Similarly, for every commutative ring $A$ with unity, the neutrosophic complex ring $C(A \cup I) = \{a + bI + ci + dIi \mid I^2 = I,\, i^2 = -1,\, Ii = iI\}$ splits canonically via $\Theta_A : C(A \cup I) \xrightarrow{\;\sim\;} C(A) \times C(A)$, $a + bI + ci + dIi \mapsto (a + ci,\; (a+b) + (c+d)i)$, where $C(A) = A[i]/(i^2 + 1)$.*

### 2.2 Complete Resolution of Open Problems (1)–(25)

1. **Units of $R(I)$, $R(I_1, I_2)$, and $R_n(I)$ — Open Problems (1), (2), (6):**
   - $U(R_n(I)) \cong U(R)^{n+1}$ (`unitsEquiv`), specializing to $U(R(I)) \cong U(R) \times U(R)$ (`unitsEquiv_one`) and $U(R(I_1, I_2)) \cong U(R)^3$ (`unitsEquiv_two`).
   - An element $x \in R_n(I)$ is invertible iff every splitting coordinate $\Phi_n(x)_k$ is invertible in $R$ (`isUnit_nRefined_iff`).
   - For commutative $R$, the diagonal embedding $U(R) \hookrightarrow U(R(I))$ and ratio map $(u_0, u_1) \mapsto u_0^{-1} u_1$ form a split short exact sequence $1 \to U(R) \to U(R(I)) \to U(R) \to 1$ (`ker_unitsRatioOne_eq_range_diag`).

2. **Idempotents in $R_n(I)$ — Open Problem (7):**
   - $x \in R_n(I)$ satisfies $x^2 = x$ iff $\Phi_n(x)_k^2 = \Phi_n(x)_k$ for all $0 \le k \le n$ (`isIdempotentElem_nRefined_iff`).
   - Over any integral domain $R$, $R_n(I)$ contains **exactly $2^{n+1}$ idempotents**, in explicit bijection with $\{0, 1\}^{n+1}$ (`card_idempotents_nRefined`).

3. **AH-Homomorphisms — Open Problem (8):**
   - Define an $n$-refined AH-homomorphism coordinatewise by $f(\sum_{k=0}^n x_k I_k) = \sum_{k=0}^n f_k(x_k) I_k$.
   - **Rigidity:** A tuple of ring homomorphisms $(f_0, \dots, f_n)$ preserves multiplication on $R_n(I)$ iff $f_0 = f_1 = \dots = f_n$, i.e., iff $f$ is an AHS-homomorphism (`applyAHRingHom_isMul_iff`).
   - **Ring structure dichotomy:**
     - **YES** for additive AH-endomorphisms $\operatorname{AH-End}_{\mathbf{Ab}}(R_n(I))$ (under pointwise addition and coordinatewise composition, as in Sankari & Abobala [27]): $\operatorname{AH-End}_{\mathbf{Ab}}(R_n(I)) \cong \operatorname{End}_{\mathbb{Z}}(R)^{n+1} \cong (\operatorname{End}_{\mathbb{Z}}(R))_n(I)$ (`AHAddEnd.equivNRefined`).
     - **NO** for ring AH-homomorphisms: pointwise addition of ring homomorphisms does not preserve multiplication (even non-unitally, $(\mathrm{id}_{\mathbb{Z}} + \mathrm{id}_{\mathbb{Z}})(1 \cdot 1) = 2 \neq 4$, `ringHom_add_not_closed_int`).

4. **Number Theory, Primes, Irreducibles, FTA, and Euler's Theorem in $\mathbb{Z}_n(I)$ — Open Problems (3), (4), (5), (9), (11):**
   - **Multiplicative Norm & Arithmetic (`normN`, `gcdN`, `bezout_nRefined_int`, `isPrincipalIdealRing_nRefined_int`):** With $N_n(x) = \prod_{k=0}^n \Phi_n(x)_k$: $x$ is a unit iff $|N_n(x)| = 1$; $x$ is a non-zero-divisor (regular) iff $N_n(x) \neq 0$; divisibility holds iff it holds in every coordinate; $\gcd_n(a,b) = \Psi_n(\gcd(\Phi_n(a)_k, \Phi_n(b)_k))$ satisfies Bézout's identity; and **every ideal of $\mathbb{Z}_n(I)$ is principal**.
   - **Exact Classification of Primes and Irreducibles (`prime_nRefined_int_iff`, `irreducible_nRefined_int_iff`, `irreducible_iff_prime_natAbs_normN`):**
     - $x \in \mathbb{Z}_n(I)$ is a **prime element** iff $x \neq 0$ and under $\Phi_n$, exactly ONE coordinate is $0$ or a rational prime $\pm p$ while the remaining $n$ coordinates lie in $\{\pm 1\}$.
     - $x \in \mathbb{Z}_n(I)$ is an **irreducible (= regular prime) element** iff exactly ONE coordinate is $\pm p$ ($p$ prime) and the remaining $n$ coordinates lie in $\{\pm 1\}$, equivalently iff $|N_n(x)|$ is a rational prime.
   - **Fundamental Theorem of Arithmetic (`fta_fails_zero_divisor`, `prime_factorization_not_unique`, `restricted_fta_regular_exists`, `restricted_fta_regular_unique`):**
     - **Global FTA FAILS** for all $n \ge 1$ (in particular $n = 2$, $\mathbb{Z}(I_1, I_2)$): nonzero zero-divisors such as $I_1$ admit *no* factorization into irreducibles, and zero-divisor primes such as $e = \Psi_n(0, 1, \dots, 1)$ violate uniqueness via $e = e^2 = e \cdot \pi_0(p)$ for every prime $p$.
     - **Restricted FTA HOLDS:** Every regular element ($N_n(x) \neq 0$) factors into a unit times a finite multiset of irreducibles, **uniquely** up to permutation and associates.
   - **Generalized Euler's Theorem (`euler_theorem_nRefined_all`, `euler_theorem_nRefined_regular`, `naive_euler_counterexample`):**
     - For **every** modulus $m \in \mathbb{Z}_n(I)$ (even zero-divisors) and every $a \in \mathbb{Z}_n(I)$ coprime to $m$ ($\forall k,\, \gcd(\Phi_n(a)_k, \Phi_n(m)_k) = 1$), $a^{\widetilde{\varphi}_n(m)} \equiv 1 \pmod{m}$, where

$$\widetilde{\varphi}_n(m) = \bigl|U(\mathbb{Z}_n(I)/(m))\bigr| = \prod_{k : m_k \neq 0} \varphi(|m_k|) \cdot 2^{\#\{k : m_k = 0\}}.$$

     - For regular moduli $m$, $\widetilde{\varphi}_n(m) = \prod_{k=0}^n \varphi(|m_k|)$ and even $a^{\operatorname{lcm}_k \varphi(|m_k|)} \equiv 1 \pmod{m}$. An explicit counterexample in $\mathbb{Z}(I_1, I_2)$ shows that the classical totient $\varphi(m_0)$ alone is insufficient.

5. **Diophantine Equations and Pell's Equation in $\mathbb{Z}_n(I)$ — Open Problem (10):**
   - Linear Diophantine equations $AX + BY = C$ are solvable iff $\gcd_n(A,B) \mid C$, solved explicitly by coordinatewise extended Euclidean algorithm and $\Psi_n$ (`linear_diophantine_nRefined_iff`).
   - Pell's equation $X^2 - D Y^2 = 1$ decouples into $n+1$ independent classical integer Pell equations $u_k^2 - d_k v_k^2 = 1$ (`pell_nRefined_iff`). It admits **infinitely many solutions** in $\mathbb{Z}_n(I)$ iff at least one splitting coordinate $d_k = \Phi_n(D)_k$ satisfies $d_k = 0$ or ($d_k > 0$ and $d_k$ is not a perfect square) (`pell_nRefined_infinite_iff`).

6. **Neutrosophic Complex Rings $C(\mathbb{Z} \cup I)$, $C(\mathbb{Q} \cup I)$, $C(\mathbb{R} \cup I)$ — Open Problems (12)–(17):**
   - **Open Problem (12) — NO:** $C(\mathbb{Z} \cup I) \cong \mathbb{Z}[i] \times \mathbb{Z}[i]$ is **never** a Smarandache ring: no subset $F \subseteq C(\mathbb{Z} \cup I)$ (even with a non-unital nonzero idempotent identity $e_F \neq 1$) can form a field under the induced operations, because $2 e_F \neq 0$ has no inverse in $\mathbb{Z}[i] \times \mathbb{Z}[i]$ (`nComplexInt_not_smarandache`).
   - **Open Problem (13) — YES, with complete classification:** Under $C(\mathbb{R} \cup I)[X] \cong \mathbb{C}[X] \times \mathbb{C}[X]$, a polynomial $P \leftrightarrow (f, g)$ is irreducible iff one component is a nonzero complex constant and the other has degree $1$ (`irreducible_nComplexReal_poly_iff`). Thus irreducibles exist (e.g., $(1-I)X + I$), every irreducible has degree $1$ with a zero-divisor leading coefficient (`nComplexReal_irreducible_natDegree_eq_one`), and **no monic polynomial is irreducible** (e.g., $X = ((1-I)X + I)(IX + (1-I))$, `nComplexReal_X_reducible`, `nComplexReal_no_monic_irreducible`).
   - **Open Problem (14):** Irreducible polynomials in $C(\mathbb{Q} \cup I)[X] \cong \mathbb{Q}(i)[X] \times \mathbb{Q}(i)[X]$ are precisely $f(X)(1-I) + cI$ and $c(1-I) + g(X)I$ with $c \in \mathbb{Q}(i)^\times$ and $f, g$ irreducible over $\mathbb{Q}(i)$ (`irreducible_nComplexRat_poly_iff`), including degree $\ge 2$ examples such as $(X^2 - 2)(1 - I) + I$ (`nComplexRat_deg_two_irreducible`).
   - **Open Problem (15):** Irreducible polynomials in $C(\mathbb{Z} \cup I)[X] \cong \mathbb{Z}[i][X] \times \mathbb{Z}[i][X]$ are precisely $f(X)(1-I) + uI$ and $u(1-I) + f(X)I$ with $u \in \{\pm 1, \pm i\}$ and $f$ irreducible in $\mathbb{Z}[i][X]$ (`irreducible_nComplexInt_poly_iff`). Moreover, **YES**, every ideal of $C(\mathbb{Z} \cup I)$ is principal (`isPrincipalIdealRing_nComplexInt`), whereas $C(\mathbb{Z} \cup I)[X]$ is not a PIR (the ideal generated by $(3, 1)$ and $(X, 1)$ is non-principal, `nComplexInt_poly_not_pir`).
   - **Open Problem (16) — NO for all polynomials, YES for monic/unit-leading polynomials:** $(1 - I)X + I$ has degree $1$ and **no root** in $C(\mathbb{R} \cup I)$ (`nComplexReal_not_algClosed`). Exactly, $P \leftrightarrow (f, g)$ has a root iff neither $f$ nor $g$ is a nonzero constant (`nComplexReal_has_root_iff`); in particular, every monic polynomial of degree $\ge 1$ has a root and splits completely (`nComplexReal_monic_has_root`).
   - **Open Problem (17):** $U(C(\mathbb{Z} \cup I)) \cong \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$ (exact order $16$, `units_nComplexInt_equiv`), $U(C(\mathbb{R} \cup I)) \cong \mathbb{C}^\times \times \mathbb{C}^\times$ (`units_nComplexReal_equiv`), and $U(C(\mathbb{Q} \cup I)) \cong \mathbb{Q}(i)^\times \times \mathbb{Q}(i)^\times$ (`units_nComplexRat_equiv`).

7. **Modular Gaussian Rings $C(\mathbb{Z}_n)$ and $C(\mathbb{Z}_n \cup I)$ — Open Problems (18)–(21) and (25):**
   - **Open Problem (18):** Over any commutative ring $R$, $a + bi \in U(C(R)) \iff a^2 + b^2 \in U(R)$ (`ComplexExt.isUnit_iff_norm`). In $C(\mathbb{Z}_n)$ ($n \ge 1$), $a + bi$ is a unit iff $\gcd(a^2 + b^2, n) = 1$, and a nonzero zero-divisor iff $a + bi \neq 0$ and $\gcd(a^2 + b^2, n) > 1$ (`isZeroDivisor_complexZMod_iff`). In $C(\mathbb{Z}_{24})$: $576$ total elements = **$256$ units** + **$319$ nonzero zero-divisors** + $1$ zero (`card_units_complexZMod24`, `card_nonzero_zerodivisors_complexZMod24`).
   - **Open Problem (19):** Both $C(\mathbb{Z}_n)$ and $C(\mathbb{Z}_n \cup I) \cong C(\mathbb{Z}_n)^2$ are Principal Ideal Rings (`isPrincipalIdealRing_complexZMod`, `isPrincipalIdealRing_nComplexZMod`). Every ideal of $C(\mathbb{Z}_n \cup I)$ has the form $\Theta_{\mathbb{Z}_n}^{-1}(J_1 \times J_2)$, and every maximal ideal has the form $\Theta_{\mathbb{Z}_n}^{-1}(\mathfrak{m} \times C(\mathbb{Z}_n))$ or $\Theta_{\mathbb{Z}_n}^{-1}(C(\mathbb{Z}_n) \times \mathfrak{m})$ for a maximal ideal $\mathfrak{m}$ of $C(\mathbb{Z}_n)$ (`ideal_prod_iff`, `isMaximal_prod_iff`).
   - **Open Problem (20):** $C(\mathbb{Z}_n)/J$ is a field iff $J$ is maximal (`quotient_isField_iff_isMaximal`). Consequently:
     - $C(\mathbb{Z}_n)$ is a field iff $n$ is a prime with $n \equiv 3 \pmod 4$ (`complexZMod_isField_iff`);
     - $C(\mathbb{Z}_n)$ has a **proper** ideal $J \subsetneq C(\mathbb{Z}_n)$ with $C(\mathbb{Z}_n)/J$ not a field iff $n \ge 2$ and $n$ is not a prime $\equiv 3 \pmod 4$ (`exists_proper_nonfield_quotient_iff`);
     - $C(\mathbb{Z}_n)$ has a **nontrivial proper** ideal $0 \subsetneq J \subsetneq C(\mathbb{Z}_n)$ with $C(\mathbb{Z}_n)/J$ not a field iff $\Omega_{\mathbb{Z}[i]}(n) \ge 3$ (`exists_nontrivial_proper_nonfield_quotient_iff`), where

$$\Omega_{\mathbb{Z}[i]}(n) = 2 v_2(n) + \sum_{p \equiv 3 \pmod 4} v_p(n) + 2 \sum_{p \equiv 1 \pmod 4} v_p(n).$$

   - **Open Problems (21) & (25):** By CRT (`complexZModCRT`), $U(C(\mathbb{Z}_n)) \cong \prod_{p^e \parallel n} U(C(\mathbb{Z}_{p^e}))$ where for every prime power $p^e$ ($e \ge 1$):

$$U(C(\mathbb{Z}_{p^e})) \cong \begin{cases} \mathbb{Z}/2\mathbb{Z} & p = 2,\; e = 1, \\ \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2^{e-2}\mathbb{Z} \times \mathbb{Z}/2^{e-1}\mathbb{Z} & p = 2,\; e \ge 2, \\ (\mathbb{Z}/p^{e-1}(p-1)\mathbb{Z})^2 & p \equiv 1 \pmod 4, \\ \mathbb{Z}/(p^2 - 1)\mathbb{Z} \times (\mathbb{Z}/p^{e-1}\mathbb{Z})^2 & p \equiv 3 \pmod 4, \end{cases}$$

     and $U(C(\mathbb{Z}_n \cup I)) \cong U(C(\mathbb{Z}_n)) \times U(C(\mathbb{Z}_n))$ (`units_nComplexZMod_equiv`). In particular, $U(C(\mathbb{Z}_{24})) \cong \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z} \times \mathbb{Z}/8\mathbb{Z}$ (`units_complexZMod_24`).

8. **Algebraic and Integral Elements in $R(I)$, $R(I_1, I_2)$, and $R_n(I)$ — Open Problems (22), (23), (24):**
   - Over any integral domain $K$ and commutative $K$-algebra $R$, $x \in R_n(I)$ is algebraic over $K$ iff every splitting coordinate $\Phi_n(x)_k \in R$ is algebraic over $K$ (`isAlgebraic_nRefined_iff_of_domain`).
   - Over any field $K$, $x \in R_n(I)$ is algebraic over $K$ iff every classical coefficient $x_k \in R$ is algebraic over $K$ (`isAlgebraic_nRefined_iff_coeff_of_field`), and its annihilating polynomials are precisely the multiples of $\operatorname{lcm}_{0 \le k \le n} m_{\Phi_n(x)_k}$ (`minpoly_nRefined_dvd_iff`).
   - Over **any** commutative ring $K$ (even with zero divisors), $x \in R_n(I)$ is integral over $K$ iff every $\Phi_n(x)_k$ (equivalently every $x_k$) is integral over $K$ (`isIntegral_nRefined_iff`, `isIntegral_nRefined_iff_coeff`), and every $x \in R_n(I)$ is integral over $R$ of degree $\le n + 1$ (`isIntegral_nRefined_over_base`).
   - **Sharpness of the domain hypothesis:** Over $K = \mathbb{Z}/6\mathbb{Z}$ and $R = (\mathbb{Z}/6\mathbb{Z})[t]$, both $2t$ and $3t$ are algebraic over $K$, yet $2t + t I \in R(I)$ is **not** algebraic over $K$ (`algebraic_counterexample_zero_divisors`).

---

## 3. Limitations and Scope

- All 25 open problems in Dagher (2020) are addressed over the exact ring structures defined in Sections 2–5 of the paper, assuming the base ring $R$ has multiplicative unity $1$ (as required to speak of groups of units, primes, idempotents with $I_0 = 1$, and polynomial rings $S[X]$). Non-unital base rings require passing to unitizations or working with quasi-regular elements and are outside the unital framework of Sections 2–5.
- For Open Problem (10), the algorithm reduces general Diophantine equations in $\mathbb{Z}_n(I)$ to $n+1$ independent classical integer Diophantine equations; by Matiyasevich's theorem, general multivariate Diophantine decidability over $\mathbb{Z}$ (and therefore over $\mathbb{Z}_n(I)$) is undecidable, whereas linear Diophantine equations and Pell's equation $X^2 - D Y^2 = 1$ are completely decidable via the classical extended Euclidean and continued-fraction algorithms applied independently to each splitting coordinate.
- Some structural observations on neutrosophic ring splittings and unit groups of Gaussian residue rings also appear in related literature (e.g., Cross, 1983 for $U(\mathbb{Z}[i]/(n))$; post-2020 AH-isometry papers by Abobala and collaborators). This contribution unifies and formally verifies all 25 open problems of Dagher (2020) end-to-end in Lean 4 without gaps, including sharp counterexamples and exact boundary classifications (such as zero-divisor prime vs. irreducible separation, the Smarandache ring impossibility for non-unital subfields, the $\Omega_{\mathbb{Z}[i]}(n) \ge 3$ criterion, and the zero-divisor obstruction for algebraic elements over non-domains).

---

## 4. Reproduction

### Lean 4 Formal Verification

Verify `NeutrosophicRings.lean` against the repository's Lean 4.36.0 / Mathlib v4.36.0 environment and kernel checker:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-21942/neutrosophic-ring-theory/NeutrosophicRings.lean
```

### Exact Computational Verification

Run the pure-stdlib exact rational/integer/finite-ring verification script (no external packages required):

```bash
python3 solutions/FORM-21942/neutrosophic-ring-theory/check.py
```

Expected output:

```text
[PASS] Master Splitting & Open Problems (1), (2), (6), (7)
[PASS] Open Problems (3), (4), (5), (9), (10), (11)
[PASS] Open Problems (12)-(25) including C(Z_24) & all U(C(Z_n)) for n <= 48
ALL EXACT CHECKS FOR FORM-21942 PASSED.
```

---

## 5. References

1. K. Dagher, *A Study Of Some Interesting Open Questions In Neutrosophic Ring Theory*, Tartous University Journal for Research and Scientific Studies – Basic Sciences Series, Vol. 4, No. 5 (2020), pp. 37–48. HAL: `hal-03267655` (https://hal.science/hal-03267655).
2. F. Smarandache and M. Abobala, *n-Refined Neutrosophic Rings*, International Journal of Neutrosophic Science, Vol. 5 (2020), pp. 83–90.
3. E. O. Adeleke, A. A. A. Agboola, and F. Smarandache, *Refined Neutrosophic Rings I & II*, International Journal of Neutrosophic Science, Vol. 2(2) (2020), pp. 77–81 and 89–94.
4. H. Sankari and M. Abobala, *AH-Homomorphisms in Neutrosophic Rings and Refined Neutrosophic Rings*, Neutrosophic Sets and Systems, Vol. 38 (2020), pp. 101–112.
5. F. Smarandache and W. B. Vasantha Kandasamy, *Finite Neutrosophic Complex Numbers*, Zip Publishing, Columbus, OH (2011), `arXiv:1111.0210`.
6. J. T. Cross, *The Euler $\phi$-function in the Gaussian integers*, The American Mathematical Monthly, Vol. 90, No. 8 (1983), pp. 518–528.
7. D. D. Anderson and S. Valdes-Leon, *Factorization in Commutative Rings with Zero Divisors*, Rocky Mountain Journal of Mathematics, Vol. 26, No. 2 (1996), pp. 439–480.
