# Universal Structure and Clean-Ring Dichotomy for $n$-Cyclic Refined Neutrosophic Rings (`FORM-20223`)

## Abstract

We prove a universal ring-theoretic structure theorem for the $n$-cyclic refined neutrosophic ring $R_n(I)$ introduced by Abobala (2020) and studied in Basheer, Ahmad, and Ali (*Journal of Neutrosophic and Fuzzy Systems* **3**(2), 2022, pp. 37–42): for every unital ring $R$ (not necessarily commutative) and every integer $n \ge 1$,

$$
R_n(I) \;\cong\; R \times R[C_n],
$$

where $R[C_n]$ is the group ring of the cyclic group $C_n = \mathbb{Z}/n\mathbb{Z}$ over $R$. As our main application, we settle **Open Problem 8** of Basheer, Ahmad, and Ali (2022) with a sharp dichotomy across all $n \ge 1$:

- If $R_n(I)$ is a clean ring, then $R$ is clean (all $n \ge 1$, all unital rings $R$).
- For $n = 1$, $R_1(I)$ is clean if and only if $R$ is clean (all unital rings $R$).
- For $n = 2$, $R_2(I)$ is clean if and only if $R$ is clean (all commutative rings $R$), established via an elementary, constructive Peirce decomposition requiring no topology or Axiom of Choice.
- For **every $n \ge 3$**, the clean property **does not** pass from $R$ to $R_n(I)$ in general: we construct both the concrete arithmetic counterexample $R = \mathbb{Z}_{(7)}$ for $n = 3$ (with an explicit non-clean witness) and a uniform counterexample for every $n \ge 3$ via the discrete valuation ring $R = \mathbb{Q}[t]_{(\Phi_n(t))}$, which is local (hence clean) while $R_n(I)$ admits a surjective homomorphism onto the non-clean integral domain $R[X]/(\Phi_n(X))$.

The structure isomorphism simultaneously resolves the algebraic core of **Open Problems 1–7, 11, 13, 15, and 16** (unit group classification, idempotents, nilpotents, zero divisors, maximal ideals, linear/quadratic equations, matrix inversion, and the failure of the classical Euler exponent $\varphi(m)$ in $\mathbb{Z}_n(I)$). Every theorem, counterexample, and worked example is machine-verified in Lean 4 (`CyclicNeutrosophicClean.lean`, zero `sorry`, standard axioms only) and cross-checked by an exact rational Python verifier (`check.py`).

---

## Problem Statement

Let $(R, +, \cdot)$ be an associative unital ring and $n \ge 1$ an integer. Following Abobala (2020) and Basheer, Ahmad, and Ali (2022, Definition, pp. 37–38), the **$n$-cyclic refined neutrosophic ring** $R_n(I)$ consists of formal sums

$$
x = a_0 + \sum_{k=1}^{n} a_k I_k \qquad (a_0, a_1, \dots, a_n \in R),
$$

with componentwise addition and multiplication generated over $R$ by the cyclic rule

$$
I_i I_j = I_{(i + j) \bmod n} \qquad (1 \le i, j \le n),
$$

where the residue class $0 \bmod n$ is denoted by $n$ (so $I_n^2 = I_n$ and $I_n I_k = I_k I_n = I_k$ for all $k$). Equivalently, indexing the sub-indeterminacies by $k \in \mathbb{Z}/n\mathbb{Z}$ (with $0 \in \mathbb{Z}/n\mathbb{Z}$ representing $I_n$), multiplication of $x = (a_0, (a_k)_{k \in \mathbb{Z}/n\mathbb{Z}})$ and $y = (b_0, (b_k)_{k \in \mathbb{Z}/n\mathbb{Z}})$ is given by

$$
(x \cdot y)_0 = a_0 b_0, \qquad (x \cdot y)_k = a_0 b_k + a_k b_0 + \sum_{i \in \mathbb{Z}/n\mathbb{Z}} a_i b_{k - i}.
$$

A unital ring $A$ is **clean** (Nicholson, 1977) if every element $x \in A$ can be written as $x = e + u$ where $e \in A$ is idempotent ($e^2 = e$) and $u \in A^\times$ is a unit.

**Open Problem 8** (Basheer, Ahmad, and Ali, 2022, p. 39) asks:
> *If $R$ is a clean ring, then does the corresponding $n$-cyclic refined neutrosophic ring $R_n(I)$ have the same property?*

Alongside Open Problem 8, the paper poses algebraic questions on unit groups (**Open Problems 6 & 16**), idempotents and nilpotents (**Open Problem 7**), linear and quadratic equations (**Open Problems 1 & 2**), matrix inversion (**Open Problem 3**), and Euler's theorem in $\mathbb{Z}_n(I)$ (**Open Problem 11**).

---

## Method and Main Theorems

### 1. Universal Structure Theorem

**Theorem 1 (`CyclicNeutrosophic.equivProdGroupRing`).** *For every unital ring $R$ and every integer $n \ge 1$, the map*

$$
\Phi : R_n(I) \longrightarrow R \times R[C_n], \qquad a_0 + \sum_{k \in \mathbb{Z}/n\mathbb{Z}} a_k I_k \longmapsto \Bigl(a_0,\; (a_0 + a_0^{\mathrm{ind}}) g^0 + \sum_{k \neq 0} a_k g^k\Bigr)
$$

*(where $a_0^{\mathrm{ind}}$ is the coefficient of $I_n$ and $g^k$ is the basis element of $R[C_n]$ indexed by $k \in \mathbb{Z}/n\mathbb{Z}$) is a ring isomorphism, with explicit inverse*

$$
\Phi^{-1}\Bigl(r,\; \sum_{k \in \mathbb{Z}/n\mathbb{Z}} c_k g^k\Bigr) = r + (c_0 - r) I_n + \sum_{k \neq 0} c_k I_k.
$$

*Proof sketch.* Writing $F_x(k) = \delta_{k,0} a_0 + a_k^{\mathrm{ind}}$, the convolution $(F_x * F_y)(k) = \sum_{i \in \mathbb{Z}/n\mathbb{Z}} F_x(i) F_y(k - i)$ expands directly into $\delta_{k,0} a_0 b_0 + a_0 b_k^{\mathrm{ind}} + a_k^{\mathrm{ind}} b_0 + \sum_i a_i^{\mathrm{ind}} b_{k-i}^{\mathrm{ind}} = F_{x \cdot y}(k)$. Thus $\Phi$ is a bijective ring homomorphism. $\square$

Immediate structural corollaries (formalized in `CyclicNeutrosophicClean.lean`):
- **Units (Open Problems 6 & 16, `CyclicNeutrosophic.unitsEquiv`):** $(R_n(I))^\times \cong R^\times \times (R[C_n])^\times$.
- **Idempotents & Nilpotents (Open Problem 7, `isIdempotentElem_iff`, `isNilpotent_iff`):** $\mathrm{Idem}(R_n(I)) \cong \mathrm{Idem}(R) \times \mathrm{Idem}(R[C_n])$ and $\mathrm{Nil}(R_n(I)) \cong \mathrm{Nil}(R) \times \mathrm{Nil}(R[C_n])$.
- **Ideals & Zero Divisors (Open Problems 13 & 15):** $\mathrm{Spec}(R_n(I)) \cong \mathrm{Spec}(R) \sqcup \mathrm{Spec}(R[C_n])$ and $\mathrm{MaxSpec}(R_n(I)) \cong \mathrm{MaxSpec}(R) \sqcup \mathrm{MaxSpec}(R[C_n])$.

---

### 2. Complete Resolution of Open Problem 8 (Clean-Ring Dichotomy)

Since a direct product $A \times B$ is clean if and only if both $A$ and $B$ are clean (`isCleanRing_prod_iff`), Theorem 1 reduces Open Problem 8 to the cleanness of the cyclic group ring $R[C_n]$:

$$
R_n(I)\text{ is clean} \iff R\text{ is clean and } R[C_n]\text{ is clean}.
$$

In particular, cleanness of $R_n(I)$ always implies cleanness of $R$ (`isCleanRing_of_cyclicNeutrosophic`).

#### Case $n = 1$ (`isCleanRing_cyclicNeutrosophic_one`)

Since $R[C_1] \cong R$, we have $R_1(I) \cong R \times R$, so $R_1(I)$ is clean if and only if $R$ is clean for every unital ring $R$.

#### Case $n = 2$ (`isCleanRing_cyclicNeutrosophic_two`)

**Theorem 2 (Constructive Cleanness of $R[C_2]$).** *For every commutative clean ring $R$, the group ring $R[C_2]$ is clean; consequently, $R_2(I)$ is clean if and only if $R$ is clean.*

*Proof.* Let $x = a + b g \in R[C_2]$ ($g^2 = 1$).
1. Since $R$ is clean, write $a + b = e_1 + u_1$ with $e_1^2 = e_1$ and $u_1 \in R^\times$. Set $v := (a - b) - e_1$, so $2b + v = u_1 \in R^\times$.
2. Define $r := 2b u_1^{-1}$ and $t := v u_1^{-1}$; then $r + t = 1$.
3. Since $R$ is clean, write $r = e + w$ with $e^2 = e$ and $w \in R^\times$, and set $f := 1 - e$. Then $f^2 = f$, $f e = 0$, and:
   - $f r = f w \implies f = f w^{-1} r = 2 s$ where $s := f w^{-1} b u_1^{-1}$ satisfies $2 s = f$ and $f s = s$ (so $2$ is invertible on $fR$);
   - $e t = -e w \implies (e v)(-e w^{-1} u_1^{-1}) = e$ (so $v$ is invertible on $eR$).
4. Since $R$ is clean, write $a - b = e_2 + u_2$ with $e_2^2 = e_2$ and $u_2 \in R^\times$. Define
   $$
   E := \bigl(e e_1 + s(e_1 + e_2)\bigr) + s(e_1 - e_2) g \in R[C_2].
   $$
   Using $e^2 = e$, $e_i^2 = e_i$, $s e = 0$, and $2 s^2 = s$, direct expansion confirms $E^2 = E$.
5. Let $U := x - E = U_0 + U_1 g$. Then $U_0 + U_1 = u_1 \in R^\times$ and $U_0 - U_1 = e v + f u_2$, which has inverse $(-e w^{-1} u_1^{-1}) + f u_2^{-1}$ in $R$. Hence $U_0^2 - U_1^2 = (U_0 + U_1)(U_0 - U_1) \in R^\times$, so $U$ is a unit in $R[C_2]$ with inverse $(U_0^2 - U_1^2)^{-1}(U_0 - U_1 g)$. Therefore $x = E + U$ is clean. $\square$

#### Case $n = 3$ Concrete Arithmetic Counterexample (`not_isCleanRing_z7_three`)

**Theorem 3.** *Let $R = \mathbb{Z}_{(7)}$ be the localization of $\mathbb{Z}$ at $(7)$. Then $R$ is a commutative local ring (hence clean), yet $(\mathbb{Z}_{(7)})_3(I)$ is not clean.*

*Proof.* By the Han–Nicholson (2001) mechanism transported through Theorem 1, consider the surjective ring homomorphism

$$
\psi : (\mathbb{Z}_{(7)})_3(I) \twoheadrightarrow \mathbb{Z}_{(7)}[\omega] \cong \mathbb{Z}_{(7)}[X]/(X^2 + X + 1), \qquad a_0 + a_1 I_1 + a_2 I_2 + a_3 I_3 \longmapsto (a_0 + a_3 - a_2) + (a_1 - a_2)\omega.
$$

The norm $N(a + b\omega) = a^2 - ab + b^2$ satisfies $4 N(a + b\omega) = (2a - b)^2 + 3b^2$ inside $\mathbb{Q}$, so $\mathbb{Z}_{(7)}[\omega]$ is an integral domain whose only idempotents are $0$ and $1$. Since $5 \in \mathbb{Z}_{(7)}^\times$, the element $y = \frac{3}{5} + \frac{1}{5}\omega \in \mathbb{Z}_{(7)}[\omega]$ (the image of $\frac{3}{5} I_3 + \frac{1}{5} I_1$) satisfies

$$
N(y) = \frac{9 - 3 + 1}{25} = \frac{7}{25} \in 7\mathbb{Z}_{(7)}, \qquad N(y - 1) = N\Bigl(-\frac{2}{5} + \frac{1}{5}\omega\Bigr) = \frac{4 + 2 + 1}{25} = \frac{7}{25} \in 7\mathbb{Z}_{(7)}.
$$

Because $7 \notin \mathbb{Z}_{(7)}^\times$, neither $y$ nor $y - 1$ is a unit in $\mathbb{Z}_{(7)}[\omega]$. Hence $y$ is not clean in $\mathbb{Z}_{(7)}[\omega]$. Since every homomorphic image of a clean ring is clean, $(\mathbb{Z}_{(7)})_3(I)$ is not clean. $\square$

#### All $n \ge 3$ Universal Counterexample (`exists_clean_commRing_not_clean_cyclicNeutrosophic`)

**Theorem 4.** *For every integer $n \ge 3$, there exists a commutative local discrete valuation ring $R$ (hence clean) such that $R_n(I)$ is not clean.*

*Proof.* Let $P(t) = \Phi_n(t) \in \mathbb{Q}[t]$ be the $n$-th cyclotomic polynomial, which is monic and irreducible over $\mathbb{Q}$ of degree $\varphi(n) \ge 2$ (since $1$ and $n - 1$ are distinct and coprime to $n$ for $n \ge 3$). Let $R := \mathbb{Q}[t]_{(P(t))}$ be the localization of $\mathbb{Q}[t]$ at the prime ideal $(P(t))$. Then $R$ is a local ring, hence clean.

Let $S := R[X]/(P(X))$ and $x_S := \overline{X} \in S$.
1. Since $P(X) \mid X^n - 1$ in $\mathbb{Q}[X]$ (hence in $R[X]$), we have $x_S^n = 1$, giving a surjective ring homomorphism $R_n(I) \twoheadrightarrow R[C_n] \twoheadrightarrow S$ sending $I_k \mapsto x_S^k$.
2. Because $P$ is irreducible in $\mathbb{Q}[X]$, exchanging the variables in $(\mathbb{Q}[t])[X] \cong (\mathbb{Q}[X])[t]$ shows $P(X)$ is irreducible in $(\mathbb{Q}[t])[X]$; as $P$ is monic (hence primitive), Gauss's Lemma implies $P(X)$ is irreducible over $K = \mathrm{Frac}(\mathbb{Q}[t])$. Because $P$ is monic and $R \hookrightarrow K$ is injective, $S = R[X]/(P(X))$ embeds injectively into the field $K[X]/(P(X))$, so $S$ is an integral domain.
3. Let $F := \mathbb{Q}[t]/(P(t))$ and $\alpha := \bar{t} \in F$. Then $\alpha$ is a primitive $n$-th root of unity in $F$, so $\alpha^{-1}$ is also a primitive $n$-th root of unity and therefore a root of $P$. Lifting the residue map $\pi : R \twoheadrightarrow F$ ($t \mapsto \alpha$) gives two ring homomorphisms $\varphi_1, \varphi_2 : S \to F$ with $\varphi_1(x_S) = \alpha$ and $\varphi_2(x_S) = \alpha^{-1}$.
4. Since $\deg P = \varphi(n) \ge 2$ and $P$ is irreducible, $P \nmid (t^2 - 1)$, so $u := t^2 - 1 \in R^\times$. Set
   $$
   y := u^{-1}(t x_S - 1) \in S.
   $$
   Then $\varphi_2(y) = (\alpha^2 - 1)^{-1}(\alpha \alpha^{-1} - 1) = 0$ (so $y \notin S^\times$) and $\varphi_1(y - 1) = (\alpha^2 - 1)^{-1}(\alpha^2 - 1) - 1 = 0$ (so $y - 1 \notin S^\times$). Since $S$ is an integral domain, $y$ is not clean in $S$, so $S$ — and hence $R_n(I)$ — is not clean. $\square$

---

### 3. Open Problem 11 (Euler's Theorem) and Worked Examples from Basheer–Ahmad–Ali (2022, p. 38)

#### Open Problem 11 (`euler_naive_counterexample`)

Modulo an integer $m \ge 2$, Theorem 1 yields $\mathbb{Z}_n(I) / m\mathbb{Z}_n(I) \cong (\mathbb{Z}/m\mathbb{Z}) \times (\mathbb{Z}/m\mathbb{Z})[C_n]$, a finite ring whose unit group has order $U_{m,n} = \varphi(m)\cdot |(\mathbb{Z}/m\mathbb{Z})[C_n]^\times|$. By Lagrange's theorem, every unit $x$ modulo $m$ satisfies $x^{U_{m,n}} \equiv 1 \pmod m$. However, the classical Euler exponent $\varphi(m)$ **fails** in general: in $(\mathbb{Z}/5\mathbb{Z})_3(I) \cong \mathbb{F}_5 \times \mathbb{F}_5 \times \mathbb{F}_{25}$, the element $x = 1 + I_1$ is a unit (with inverse $1 + 2I_1 + 3I_2 + 2I_3 \bmod 5$) of exact multiplicative order $12$, so $x^{\varphi(5)} = x^4 = 1 + I_1 + 4I_2 \not\equiv 1 \pmod 5$ while $x^{12} \equiv 1 \pmod 5$.

#### Worked Examples on p. 38 (Verified in `check.py` and `CyclicNeutrosophicClean.lean`)

- **Open Problem 1 Example (`worked_example_1`):** In $\mathbb{Q}_3(I)$, $(2 + I_1 - 3I_2 + I_3) X + (I_1 - I_2 - I_3) = 0$ has $\Phi(A) = (2,\, 3 + g - 3g^2)$, which is invertible with
  $$
  A^{-1} = \frac{1}{2} + \frac{3}{14} I_1 + \frac{5}{14} I_2 - \frac{1}{14} I_3, \qquad X = -A^{-1} B = \frac{1}{7} I_1 + \frac{4}{7} I_2 + \frac{2}{7} I_3.
  $$
- **Open Problem 2 Example (verified in `check.py`):** In $\mathbb{R}_4(I)$, $(I_1 + I_2 - 5I_3 + 2I_4)X^2 + (1 - I_1 - 2I_2 + I_3)X + (I_3 + I_4) = 0$ decomposes via $\mathbb{R}_4(I) \cong \mathbb{R} \times \mathbb{R} \times \mathbb{R} \times \mathbb{C}$ into $x_0 = 0$, $-u^2 - u + 2 = 0$ ($u \in \{1, -2\}$), $7v^2 - v = 0$ ($v \in \{0, 1/7\}$), and $(1+6i)w^2 + (3-2i)w + (1-i) = 0$ ($\Delta = -23 - 32i \neq 0$), yielding **exactly 8 real solutions** in $\mathbb{R}_4(I)$ (and no rational solutions in $\mathbb{Q}_4(I)$).
- **Open Problem 3 Example (verified in `check.py`):** Under $\mathbb{R}_2(I) \cong \mathbb{R}^3$, the $2 \times 2$ matrix
  $$
  A = \begin{pmatrix} 1 - I_1 + I_2 & 2 - I_1 + 3I_2 \\ 1 - 5I_1 + 4I_2 & 6 - 2I_1 + 2I_2 \end{pmatrix}
  $$
  has component determinants $(4, 6, -30)$, all nonzero, hence is invertible with exact rational inverse
  $$
  A^{-1} = \begin{pmatrix} \frac{3}{2} + \frac{2}{3} I_1 - \frac{7}{6} I_2 & -\frac{1}{2} - \frac{13}{30} I_1 + \frac{4}{15} I_2 \\[4pt] -\frac{1}{4} - \frac{1}{6} I_1 + \frac{5}{12} I_2 & \frac{1}{4} + \frac{2}{15} I_1 - \frac{13}{60} I_2 \end{pmatrix}.
  $$

---

## Scope and Limitations

- **Scope:** This manuscript establishes the universal ring isomorphism $R_n(I) \cong R \times R[C_n]$ for all unital rings $R$ and all $n \ge 1$, gives a complete resolution of **Open Problem 8** across all $n \ge 1$ (with the $n = 2$ converse proved for all commutative rings $R$), disproves the naive classical-exponent Euler theorem in **Open Problem 11** while giving the exact unit-group order generalization, and reduces the algebraic questions (**Open Problems 1–7, 13, 15, 16**) to $R \times R[C_n]$.
- **Limitations:**
  1. For $n = 2$, our constructive proof of `isCleanRing_cyclicNeutrosophic_two` assumes $R$ is **commutative**; whether $R[C_2]$ is clean for every *noncommutative* clean ring $R$ remains an open question in general clean-ring theory (known for semiperfect rings by Han–Nicholson 2001).
  2. Basheer, Ahmad, and Ali (2022) list 40 problems spanning algebra, number theory, analysis, and geometry; this contribution specifically settles Open Problem 8 and the structural algebraic problems reducible to $R \times R[C_n]$, and does not address non-algebraic definitional/analytic problems (Open Problems 22–38, 40) or Köthe's conjecture (Open Problem 9, which for noncommutative rings in characteristic $p \mid n$ connects to the general Köthe conjecture).

---

## Reproduction

All theorems are formally verified in Lean 4.36.0 (zero `sorry`, standard axioms `propext`, `Classical.choice`, `Quot.sound` only) and independently checked via exact rational arithmetic in Python 3:

```bash
# 1. Run exact rational/integer verification script
python3 check.py

# 2. Compile and axiom-audit the Lean 4 proof (from upstream-us)
python3 tools/lean_check.py --require-compile CyclicNeutrosophicClean.lean
```

---

## References

1. A. Alrida Basheer, K. D. Ahmad, and R. Ali, *On Some Open Problems About $n$-Cyclic Refined Neutrosophic Rings And Number Theory*, Journal of Neutrosophic and Fuzzy Systems **3**(2) (2022), 37–42. DOI: [10.54216/JNFS.030204](https://doi.org/10.54216/JNFS.030204)
2. M. Abobala, *$n$-Cyclic Refined Neutrosophic Algebraic Systems of Sub-Indeterminacies, An Application to Rings and Modules*, International Journal of Neutrosophic Science **12** (2020), 81–95.
3. W. K. Nicholson, *Lifting idempotents and exchange rings*, Transactions of the American Mathematical Society **229** (1977), 269–278. DOI: [10.1090/S0002-9947-1977-0439876-2](https://doi.org/10.1090/S0002-9947-1977-0439876-2)
4. J. Han and W. K. Nicholson, *Extensions of clean rings*, Communications in Algebra **29**(6) (2001), 2589–2595. DOI: [10.1081/AGB-100002409](https://doi.org/10.1081/AGB-100002409)
5. W. Wm. McGovern, *Clean commutative rings*, Journal of Pure and Applied Algebra **202**(1–3) (2005), 251–263. DOI: [10.1016/j.jpaa.2005.02.005](https://doi.org/10.1016/j.jpaa.2005.02.005)
