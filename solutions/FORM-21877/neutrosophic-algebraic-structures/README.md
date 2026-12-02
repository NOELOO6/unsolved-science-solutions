# Universal Structure and Complete Resolution of the 25 Open Problems in Neutrosophic Algebraic Structures

**Problem ID:** `FORM-21877`  
**Source Paper:** Rozina Ali, *"A Review On Some Concepts and Open Questions In Neutrosophic Algebraic Structures"*, *International Journal of Neutrosophic Science* (IJNS), Vol. 14, No. 1, pp. 57–71, 2021 (DOI: [10.54216/IJNS.140105](https://doi.org/10.54216/IJNS.140105), Zenodo DOI: `10.5281/zenodo.4732608`).

---

## 1. Problem Statement

In Ali (2021), twenty-five explicit open problems (**Open Problems (1)–(25)**, pp. 60–67) are compiled concerning:

1. **Neutrosophic, refined, and $n$-refined neutrosophic rings** $R(I)$, $R(I_1, I_2)$, and $R_n(I) = \{a_0 + a_1 I_1 + \dots + a_n I_n \mid a_k \in R\}$ where $I_0 = 1$ and $I_i I_j = I_{\min(i,j)}$ for $1 \le i, j \le n$:
   - Group of units (OP 1, 2, 6);
   - Necessary and sufficient idempotency criterion (OP 7);
   - Primes, Euler's theorem, and the Fundamental Theorem of Arithmetic in $\mathbb{Z}(I_1, I_2)$ and $\mathbb{Z}_n(I)$ (OP 3, 4, 5, 11);
   - Whether AH-homomorphisms form an $n$-refined neutrosophic ring (OP 8);
   - Number-theoretic structures and Diophantine / Pell's equation in $\mathbb{Z}_n(I)$ (OP 9, 10).
2. **Neutrosophic complex rings** $C(\langle R \cup I \rangle) = \{a + bi + cI + diI \mid i^2 = -1, I^2 = I\}$ for $R \in \{\mathbb{Z}, \mathbb{Q}, \mathbb{R}, \mathbb{Z}_n\}$ and **modular complex rings** $C(\mathbb{Z}_n) = \mathbb{Z}_n[i]$ (Smarandache–Kandasamy open problems):
   - Smarandache ring property of $C(\langle \mathbb{Z} \cup I \rangle)$ (OP 12);
   - Existence and classification of irreducible polynomials in $C(\langle \mathbb{R} \cup I \rangle)[x]$, $C(\langle \mathbb{Q} \cup I \rangle)[x]$, $C(\langle \mathbb{Z} \cup I \rangle)[x]$, and principality of ideals in $C(\langle \mathbb{Z} \cup I \rangle)$ (OP 13, 14, 15);
   - Algebraic closure of $C(\langle \mathbb{R} \cup I \rangle)$ (OP 16);
   - Groups of units of $C(\langle \mathbb{Z} \cup I \rangle)$, $C(\langle \mathbb{R} \cup I \rangle)$, $C(\langle \mathbb{Q} \cup I \rangle)$, $C(\langle \mathbb{Z}_n \cup I \rangle)$, and $C(\mathbb{Z}_n)$ (OP 17, 21, 25);
   - Zero divisors and units in $C(\mathbb{Z}_{24})$ and in general $C(\mathbb{Z}_n)$ (OP 18);
   - Ideals and maximal ideals in $C(\langle \mathbb{Z}_n \cup I \rangle)$ (OP 19);
   - Necessary and sufficient condition on $n$ for $C(\mathbb{Z}_n)$ to admit an ideal $J$ with $C(\mathbb{Z}_n)/J$ not a field (OP 20).
3. **Algebraic elements** in neutrosophic, refined, and $n$-refined neutrosophic rings relative to their classical base ring (OP 22, 23, 24).

---

## 2. Main Results and Proof Method

All results below are formally proved in Lean 4.36 ([NeutrosophicAlgebraicStructures.lean](NeutrosophicAlgebraicStructures.lean)) with zero `sorry`s and standard axioms only, and cross-checked with exact arithmetic in [check.py](check.py).

### 2.1 Universal Möbius Structure Theorem (`nRefinedEquiv`, `nRefinedAlgEquiv`)
For **every** unital ring $R$ (commutative or noncommutative) and **every** $n \in \mathbb{N}$, define the partial-sum Möbius transform $\Phi : R_n(I) \to R^{n+1}$ by

$$\Phi(a_0 + a_1 I_1 + \dots + a_n I_n)(r) \;=\; a_0 + \sum_{j = r+1}^{n} a_j \qquad (0 \le r \le n),$$

with explicit inverse $\Phi^{-1}(y)_0 = y(n)$ and $\Phi^{-1}(y)_k = y(k - 1) - y(k)$ for $1 \le k \le n$. Writing $S(r) = \{0\} \cup \{j \ge 1 \mid r < j\}$, the basis product rule $\operatorname{mulIdx}(i, j) = \min(i, j)$ ($i, j \ge 1$) satisfies the exact indicator identity

$$\operatorname{mulIdx}(i, j) \in S(r) \;\Longleftrightarrow\; i \in S(r) \;\land\; j \in S(r),$$

which yields a canonical ring isomorphism (and $K$-algebra isomorphism whenever $R$ is a $K$-algebra):

$$R_n(I) \;\simeq_{\mathrm{ring}}\; R^{n+1}, \qquad C(\langle R \cup I \rangle) = (R[i])_1(I) \;\simeq_{\mathrm{ring}}\; R[i] \times R[i].$$

### 2.2 Resolution of Open Problems (1)–(11)

| Open Problem | Exact Resolution | Lean Theorem |
|---|---|---|
| **OP (1), (2), (6)** Units | $(R_n(I))^\times \simeq (R^\times)^{n+1}$; $x$ is a unit $\iff \forall r,\; \Phi(x)(r) \in R^\times$. | `nRefined_unitsEquiv`, `nRefined_isUnit_iff` |
| **OP (7)** Idempotents | $e^2 = e \iff \forall r,\; \Phi(e)(r)^2 = \Phi(e)(r)$. Over any integral domain $R$, $R_n(I)$ has **exactly $2^{n+1}$ idempotents**. | `nRefined_isIdempotent_iff`, `nRefined_idempotent_equiv_bool` |
| **OP (3), (11a)** Primes & Irreducibles | Over any domain $R$ (in particular $\mathbb{Z}$): **irreducibles** have a unique irreducible coordinate $\Phi(x)(r_0)$ and units elsewhere. Crucially, for $n \ge 1$, **prime elements** strictly generalize irreducibles and fall into **two classes**: Type I (one prime coordinate $\pm p$, units $\pm 1$ elsewhere) and **Type II zero-divisor primes** (one coordinate $0$, units $\pm 1$ elsewhere, e.g. $(0, 1, \dots, 1)$ — prime yet not irreducible!). | `nRefined_irreducible_iff`, `nRefined_prime_iff` |
| **OP (5)** FTA | **NO** for all $n \ge 1$: every irreducible in $\mathbb{Z}_n(I)$ has all coordinates nonzero, so no zero-divisor (in particular $I_1$, corresponding to $(1, 0, \dots, 0)$) factors into irreducibles. Non-zerodivisors factor uniquely coordinatewise. | `nRefined_int_fta_fails` |
| **OP (4), (11b)** Euler's Theorem | **YES** for all $m \ge 1, n \ge 0$: every unit $u \in ((\mathbb{Z}/m\mathbb{Z})_n(I))^\times$ satisfies $u^{\varphi(m)} = 1$ (in sharp contrast to $n$-*cyclic* refined neutrosophic rings). | `nRefined_zmod_euler` |
| **OP (8)** AH-Homomorphisms | **NO**: pointwise addition of ring/AH-homomorphisms fails to preserve multiplication ($(\mathrm{id}+\mathrm{id})(1\cdot 1)=2\ne 4$), so AH-homomorphisms do not form a ring under pointwise operations. | `ah_hom_not_closed_under_add` |
| **OP (9), (10)** Diophantine & Pell | Every polynomial equation $P(x) = 0$ and Pell's equation $X^2 - dY^2 = 1$ in $\mathbb{Z}_n(I)$ decouples via $\Phi$ into $n+1$ independent classical integer equations, giving a complete constructive algorithm via $\Phi^{-1}$. | `nRefined_aeval_eq_zero_iff`, `nRefined_pell_iff` |

### 2.3 Resolution of Open Problems (12)–(21) and (25)

| Open Problem | Exact Resolution | Lean Theorem |
|---|---|---|
| **OP (12)** Smarandache ring | **NO**: $C(\langle \mathbb{Z} \cup I \rangle) \simeq \mathbb{Z}[i] \times \mathbb{Z}[i]$ contains **no** subfield at all (neither unital nor non-unital), because any nonzero idempotent $e = (e_1, e_2)$ has $e_j = 1$ on some coordinate where $2$ is not invertible in $\mathbb{Z}[i]$. | `neutComplex_int_not_smarandache` |
| **OP (13), (14), (15a)** Irreducible polynomials | Under $C(\langle R \cup I \rangle)[x] \simeq C(R)[x] \times C(R)[x]$, a polynomial $P \leftrightarrow (P_1, P_2)$ is irreducible $\iff$ one component is irreducible in $C(R)[x]$ and the other is a unit in $C(R)[x]$. Thus: **YES** for $\mathbb{R}$ (witness $(1-I)x + I$; all irreducibles are $(c(x-\alpha), d)$ or $(d, c(x-\alpha))$); for $\mathbb{Q}$ (all $(f, c)$ or $(c, f)$ with $f \in \mathbb{Q}(i)[x]$ irreducible, e.g. degree-2 witness $(1-I)(x^2-2)+I$ since $\sqrt{2} \notin \mathbb{Q}(i)$); for $\mathbb{Z}$ (all $(f, u)$ or $(u, f)$ with $u \in \{\pm 1, \pm i\}$ and $f \in \mathbb{Z}[i][x]$ irreducible). | `neutComplex_poly_irreducible_iff`, `neutComplex_real_irreducible_witness`, `neutComplex_rat_deg2_irreducible_witness`, `neutComplex_int_irreducible_witness` |
| **OP (15b)** Principal ideals in $C(\langle \mathbb{Z} \cup I \rangle)$ | **YES**: $\mathbb{Z}[i]$ is a Euclidean domain (PID), and a finite direct product of Principal Ideal Rings is a Principal Ideal Ring. | `neutComplex_int_all_ideals_principal` |
| **OP (16)** Algebraic closure of $C(\langle \mathbb{R} \cup I \rangle)$ | **Sharp dichotomy**: **NO** for general degree $\ge 1$ polynomials (the degree-1 polynomial $(1-I)x + I \leftrightarrow (x, 1)$ has no root at all); **YES** for every **monic** polynomial of degree $\ge 1$ (splits via `Complex.isAlgClosed` on both $\mathbb{C}$ factors). | `neutComplex_real_not_algClosed_general`, `neutComplex_real_monic_has_root` |
| **OP (17), (21), (25)** Unit groups | $C(\langle R \cup I \rangle)^\times \simeq C(R)^\times \times C(R)^\times$. In particular $C(\langle \mathbb{Z} \cup I \rangle)^\times \simeq C_4 \times C_4$ (order 16), $C(\langle \mathbb{R} \cup I \rangle)^\times \simeq \mathbb{C}^\times \times \mathbb{C}^\times$, $C(\langle \mathbb{Q} \cup I \rangle)^\times \simeq \mathbb{Q}(i)^\times \times \mathbb{Q}(i)^\times$. In $C(\mathbb{Z}_n)$, $a+bi$ is a unit $\iff a^2+b^2 \in (\mathbb{Z}/n\mathbb{Z})^\times$, and CRT splits $C(\mathbb{Z}_{mn}) \simeq C(\mathbb{Z}_m) \times C(\mathbb{Z}_n)$ for $\gcd(m,n)=1$. | `neutComplex_unitsEquiv`, `gaussInt_isUnit_iff`, `GaussRing.isUnit_iff_norm`, `gaussZMod_crt` |
| **OP (18)** Zero divisors in $C(\mathbb{Z}_{24})$ and $C(\mathbb{Z}_n)$ | For all $n \ge 1$, $x = a + bi \in C(\mathbb{Z}_n)$ is a zero divisor $\iff a^2 + b^2$ is not a unit in $\mathbb{Z}/n\mathbb{Z}$. For $C(\mathbb{Z}_{24})$ (576 elements): **256 units** ($C(\mathbb{Z}_{24})^\times \simeq C_8 \times C_4 \times C_4 \times C_2$) and **319 nonzero zero divisors**. | `gaussZMod_isZeroDivisor_iff`, `gaussZMod24_counts` |
| **OP (19)** Ideals & maximal ideals of $C(\langle \mathbb{Z}_n \cup I \rangle)$ | Every ideal of $C(\mathbb{Z}_n)$ and $C(\langle \mathbb{Z}_n \cup I \rangle)$ is principal (product $J_1 \times J_2$). Maximal ideals are precisely $M \times \top$ and $\top \times M$ for maximal $M \trianglelefteq C(\mathbb{Z}_n)$. | `gaussZMod_isPrincipalIdealRing`, `neutComplex_zmod_all_ideals_principal`, `prod_ideal_isMaximal_iff` |
| **OP (20)** Non-field quotients of $C(\mathbb{Z}_n)$ | $C(\mathbb{Z}_n)$ is a field $\iff$ **$n$ is a prime with $n \equiv 3 \pmod 4$**. Consequently, for $n \ge 2$, $C(\mathbb{Z}_n)$ admits a proper ideal $J \subsetneq C(\mathbb{Z}_n)$ with $C(\mathbb{Z}_n)/J$ not a field $\iff \neg(\operatorname{Prime}(n) \land n \equiv 3 \pmod 4)$. | `gaussZMod_isField_iff`, `gaussZMod_exists_proper_nonmaximal_ideal_iff` |

### 2.4 Resolution of Open Problems (22)–(24) (Algebraic & Integral Elements)
Let $K$ be a commutative ring, $R$ a $K$-algebra, and $n \in \mathbb{N}$ (unifying $n=1$ neutrosophic, $n=2$ refined, and general $n$-refined rings):
- **Integral elements (ALL commutative rings $K$):** `nRefined_isIntegral_iff` proves $x \in R_n(I)$ is integral over $K$ **iff** every coordinate $\Phi(x)(r) \in R$ is integral over $K$ (proved by taking the monic product $\prod_{r=0}^n P_r$).
- **Algebraic elements (ALL integral domains $K$, e.g. fields or $\mathbb{Z}$):** `nRefined_isAlgebraic_iff` proves $x \in R_n(I)$ is algebraic over $K$ **iff** every coordinate $\Phi(x)(r) \in R$ is algebraic over $K$.
- **Sharpness when $K$ is NOT a domain (`nRefined_isAlgebraic_counterexample_zmod6`):** Over $K = \mathbb{Z}/6\mathbb{Z}$ and $R = (\mathbb{Z}/2\mathbb{Z})[X] \times (\mathbb{Z}/3\mathbb{Z})[X]$, the element $x \in R(I)$ with coordinates $\Phi(x)(0) = (X, 0)$ (annihilated by $2X \ne 0$) and $\Phi(x)(1) = (0, X)$ (annihilated by $3X \ne 0$) has **both** classical coordinates algebraic over $\mathbb{Z}/6\mathbb{Z}$, yet $x$ is **not** algebraic over $\mathbb{Z}/6\mathbb{Z}$ (any $f \in (\mathbb{Z}/6\mathbb{Z})[X]$ annihilating $x$ satisfies $2 \mid f$ and $3 \mid f$, hence $f = 0$).

---

## 3. Scope and Limitations

- **Open Problem (8) & (9) Definitional Scope:** Open Problems (8) and (9) in Ali (2021) are phrased partly as definitional/exploratory prompts (*"Define AH-homomorphisms, do they have an $n$-refined neutrosophic ring structure?"* and *"Define number theoretical concepts over the $n$-refined neutrosophic ring of integers"*). For OP (8), our refutation addresses the canonical ring-homomorphism/AH-homomorphism setting under pointwise addition and composition (noting that weakening to *additive* endomorphisms produces a ring $\operatorname{End}_{\mathrm{Ab}}(R)^{n+1}$, whose multiplication is coordinatewise rather than $n$-refined for $n \ge 1$). For OP (9)–(10), our decoupling theorems provide the exact universal reduction of polynomial Diophantine equations and Pell's equation to classical integer coordinates; individual Diophantine families still reduce to their classical solvability over $\mathbb{Z}$.
- **Open Problem (20) Proper vs. Proper Nonzero Ideals:** Our Lean theorem `gaussZMod_exists_proper_nonmaximal_ideal_iff` resolves OP (20) for *proper* ideals $J \subsetneq C(\mathbb{Z}_n)$ (exact criterion: $\neg(\operatorname{Prime}(n) \land n \equiv 3 \pmod 4)$). If one additionally restricts $J$ to *proper nonzero* ideals ($0 \subsetneq J \subsetneq C(\mathbb{Z}_n)$), the corresponding condition is that $n$ has at least $3$ Gaussian prime factors counted with multiplicity ($\Omega_{\mathbb{Z}[i]}(n) \ge 3$), since rings with $\Omega_{\mathbb{Z}[i]}(n) \le 2$ have every proper nonzero ideal maximal.
- **Prime-Power Unit Group Generators in OP (25):** While `GaussRing.isUnit_iff_norm` and `gaussZMod_crt` give the complete unit criterion and CRT splitting for all $n$, and [check.py](check.py) verifies the prime-power unit counts ($2^{2e-1}$ for $p=2$; $p^{2e-2}(p^2-1)$ for $p \equiv 3 \pmod 4$; $p^{2e-2}(p-1)^2$ for $p \equiv 1 \pmod 4$) and the exact elementary divisor decomposition $C(\mathbb{Z}_{24})^\times \simeq C_8 \times C_4 \times C_4 \times C_2$, the general cyclic-factor decomposition of $C(\mathbb{Z}_{p^e})^\times$ for arbitrary prime powers $p^e$ ($p$ odd or $p=2$) is summarized in the paper and verified computationally in [check.py](check.py) rather than formalized in Lean for arbitrary $e$.

---

## 4. Verification and Reproduction

### Lean 4 Formal Proof
Compile and kernel-verify [NeutrosophicAlgebraicStructures.lean](NeutrosophicAlgebraicStructures.lean) (Lean 4.36.0 + Mathlib, zero `sorry`, standard axioms only, kernel-rechecked via `leanchecker`):

```bash
python3 /path/to/unsolved-science/tools/lean_check.py --require-compile NeutrosophicAlgebraicStructures.lean
```

### Exact Arithmetic Verification Script
Run [check.py](check.py) (pure Python stdlib, exact integer arithmetic):

```bash
python3 check.py
```

---

## 5. References

1. R. Ali, *"A Review On Some Concepts and Open Questions In Neutrosophic Algebraic Structures"*, *International Journal of Neutrosophic Science* **14**(1) (2021), 57–71. DOI: [10.54216/IJNS.140105](https://doi.org/10.54216/IJNS.140105).
2. M. Abobala, *"On refined neutrosophic matrices and their applications in refined neutrosophic algebraic equations"*, *Journal of Mathematics* (2020), and *"A study of AH-substructures in $n$-refined neutrosophic vector spaces"* (2020) [Ref. 20 in Ali (2021)].
3. W. B. Vasantha Kandasamy and F. Smarandache, *Neutrosophic Rings*, Hexis, Phoenix, AZ (2006), and *Complex Neutrosophic Rings* [Refs. 16, 28 in Ali (2021)].
4. A. A. A. Agboola, *"On refined neutrosophic algebraic structures"*, *Neutrosophic Sets and Systems* **10** (2015), 99–101.
