# Refutation of Srinivasan's $3^n$ PTF Sparsity Conjecture and Servedio's Multiplicativity Conjecture (`FORM-20164`)

## Abstract

We resolve in the negative both open questions in the entry *"PTF Sparsity for Inner Product Mod 2"* from the Simons Institute compendium *Real Analysis in Computer Science: A collection of Open Problems* (Filmus, Hatami, Heilman, Mossel, O'Donnell, Sachdeva, Wan, and Wimmer, 2014, Section 3, p. 14; cataloged as `FORM-20164`).

1. **Refutation of Srikanth Srinivasan's $3^n$ conjecture for all $n \ge 3$.** In the standard $\{-1, 1\}$ Walsh–Fourier monomial basis, the inner product modulo $2$ function $\mathrm{IP}_{2n} : \mathbb{F}_2^{2n} \to \{-1, 1\}$ admits an explicit $26$-monomial integer-weighted polynomial threshold function (PTF) at $n = 3$ ($\mathrm{IP}_6$), strictly below $3^3 = 27$. By tensor-product composition with the optimal $3$-monomial PTF for $\mathrm{IP}_2$, every integer $n \ge 3$ satisfies

$$\operatorname{mon}_{\pm}(\mathrm{IP}_{2n}) \le 26^{\lfloor n/3 \rfloor} \cdot 3^{n \bmod 3} < 3^n,$$

strictly lowering the asymptotic exponential upper bound from $3^n$ to $O(26^{n/3}) \approx O(2.9625^n)$. We also verify that $\operatorname{mon}_{\pm}(\mathrm{IP}_2) = 3$ over all real polynomials, and that in the alternative $\{0, 1\}$ monomial basis $\mathrm{IP}_{2n}$ is identically represented by $2^n < 3^n$ monomials for every $n \ge 1$.

2. **Refutation of Rocco Servedio's PTF sparsity multiplicativity conjecture.** We first prove analytically over all real polynomials that $\operatorname{mon}_{\pm}(\mathrm{AND}_k) = k + 1$ for every $k \ge 2$ (via an $\mathbb{F}_2$-orthogonality argument). Taking $f = g = \mathrm{AND}_3 : \{-1, 1\}^3 \to \{-1, 1\}$ gives two identical functions each requiring exact PTF sparsity $s = t = 4$ ($st = 16$), yet their direct product $f \oplus g : (x, y) \mapsto f(x)g(y)$ admits an explicit $15$-monomial integer PTF ($15 < 16$). Iterating this construction yields an exponential-factor separation $15^r < 16^r = 4^{2r}$ for all $r \ge 1$. A second counterexample on $\{-1, 1\}^3$, using $f = \mathrm{AND}_3$ ($s = 4$) and padded $g = \mathrm{AND}_2$ ($t = 3$, $st = 12$), achieves PTF sparsity $11 < 12$.

All lower bounds (over arbitrary real weights $\mathbb{R}$), explicit integer PTF certificates, tensor composition theorems, and basis checks are completely machine-verified in Lean 4.36.0 (`PTFSparsity.lean`, zero `sorry`, zero `axiom`, standard axioms only) and cross-checked with exact integer arithmetic in `check.py`.

---

## 1. Problem Statement

In Section 3 (*Boolean functions*, p. 14) of *Real Analysis in Computer Science: A collection of Open Problems* (Filmus et al., 2014; originally Problem 23 in O'Donnell, 2012), the open problem **"PTF Sparsity for Inner Product Mod 2"** asks:

> **Statement (Srikanth Srinivasan, 2010).** Is it true that any PTF representation of the inner product mod 2 function on $2n$ bits, $\mathrm{IP}_{2n} : \mathbb{F}_2^{2n} \to \{-1, 1\}$, requires at least $3^n$ monomials?
>
> **Remark (Rocco Servedio).** Rocco Servedio independently asked if the following much stronger statement is true: Suppose $f, g : \{-1, 1\}^n \to \{-1, 1\}$ require PTFs of sparsity at least $s, t$, respectively; then $f \oplus g : \{-1, 1\}^{2n} \to \{-1, 1\}$ (the function $(x, y) \mapsto f(x)g(y)$) requires PTFs of sparsity at least $st$.

### Formal Definitions

Identify $x \in \mathbb{F}_2^m$ with $z \in \{-1, 1\}^m$ via $z_i = (-1)^{x_i}$ (so $x_i = 0 \leftrightarrow z_i = +1$ and $x_i = 1 \leftrightarrow z_i = -1$). For each subset $S \subseteq \{0, \dots, m - 1\}$, the Walsh–Fourier monomial (character) is

$$\chi_S(x) = \prod_{i \in S} (-1)^{x_i} = (-1)^{\langle S, x \rangle} \in \{-1, 1\}.$$

A real multilinear polynomial $P(x) = \sum_{S} c_S \chi_S(x)$ **sign-represents** (is a PTF for) a Boolean function $f : \mathbb{F}_2^m \to \{-1, 1\}$ if

$$f(x) \cdot P(x) > 0 \qquad \text{for all } x \in \mathbb{F}_2^m.$$

The **sparsity** of $P$ is $\operatorname{supp}(P) = |\{S : c_S \neq 0\}|$, and the **PTF sparsity** (sign-monomial complexity) of $f$ is

$$\operatorname{mon}_{\pm}(f) = \min \{ \operatorname{supp}(P) : P \text{ sign-represents } f \text{ over } \mathbb{R} \}.$$

The inner product modulo $2$ function on $2n$ bits is

$$\mathrm{IP}_{2n}(x_0, x_1, \dots, x_{2n-1}) = (-1)^{\sum_{i=0}^{n-1} x_{2i} x_{2i+1}} = \prod_{i=0}^{n-1} (-1)^{x_{2i} x_{2i+1}}.$$

For $n = 1$, $\mathrm{IP}_2(x_0, x_1) = \operatorname{sgn}(1 + (-1)^{x_0} + (-1)^{x_1})$ has $3$ monomials in the $\{-1, 1\}$ basis, so taking the product $\prod_{i=0}^{n-1} (1 + (-1)^{x_{2i}} + (-1)^{x_{2i+1}})$ yields the baseline $3^n$-monomial PTF for $\mathrm{IP}_{2n}$.

For $k \ge 1$, define $\mathrm{AND}_k : \mathbb{F}_2^k \to \{-1, 1\}$ by $\mathrm{AND}_k(x) = +1$ if $x = 0^k$ (equivalently $z = (+1, \dots, +1)$) and $\mathrm{AND}_k(x) = -1$ otherwise. For $f : \mathbb{F}_2^{m_1} \to \{-1, 1\}$ and $g : \mathbb{F}_2^{m_2} \to \{-1, 1\}$, their direct product is $(f \oplus g)(x, y) = f(x) g(y)$.

---

## 2. Method and Proofs

### 2.1 Exact PTF Sparsity Lower Bound for $\mathrm{AND}_k$ and $\mathrm{IP}_2$

**Theorem 1 (`andBool_ptf_lower_bound`, `ip2_exact_ptf_sparsity`, `and3_exact_ptf_sparsity`, `and2Pad3_exact_ptf_sparsity`).** *For every integer $k \ge 2$, every real PTF sign-representing $\mathrm{AND}_k$ has sparsity at least $k + 1$, and this bound is exact:*

$$\operatorname{mon}_{\pm}(\mathrm{AND}_k) = k + 1.$$

*In particular, $\operatorname{mon}_{\pm}(\mathrm{IP}_2) = 3$, $\operatorname{mon}_{\pm}(\mathrm{AND}_3) = 4$, and the $3$-bit padded function $\mathrm{AND}_2^{\mathrm{pad}}(x_0, x_1, x_2) = \mathrm{AND}_2(x_0, x_1)$ satisfies $\operatorname{mon}_{\pm}(\mathrm{AND}_2^{\mathrm{pad}}) = 3$.*

**Proof.** For the upper bound, $P(x) = -(k - 1) + \sum_{i=0}^{k-1} (-1)^{x_i}$ uses $k + 1$ monomials and takes value $+1$ at $x = 0^k$ and at most $-1$ elsewhere.

For the lower bound over arbitrary real coefficients $c_S \in \mathbb{R}$, suppose for contradiction that $P(x) = \sum_{S \in \mathcal{S}} c_S \chi_S(x)$ sign-represents $\mathrm{AND}_k$ with $|\mathcal{S}| \le k$. Since $P \not\equiv 0$, pick $S_0 \in \mathcal{S}$ and set $\mathcal{R} = \mathcal{S} \setminus \{S_0\}$, so $|\mathcal{R}| \le k - 1 < k$. Consider the $\mathbb{F}_2$-linear map

$$\varphi : \mathbb{F}_2^k \to \mathbb{F}_2^{\mathcal{R}}, \qquad \varphi(v)_S = \langle S \oplus S_0, v \rangle \bmod 2.$$

Because $|\mathbb{F}_2^{\mathcal{R}}| = 2^{|\mathcal{R}|} < 2^k = |\mathbb{F}_2^k|$, the pigeonhole principle yields distinct $u \neq w \in \mathbb{F}_2^k$ with $\varphi(u) = \varphi(w)$. Setting $v = u \oplus w \neq 0^k$, linearity gives $\langle S \oplus S_0, v \rangle \equiv 0 \pmod 2$ for every $S \in \mathcal{S}$, hence $\chi_S(v) = \chi_{S_0}(v)$ for every $S \in \mathcal{S}$. Using $\chi_S(x \oplus v) = \chi_S(v) \chi_S(x)$, we obtain

$$P(x \oplus v) = \chi_{S_0}(v) \cdot P(x) \qquad \text{for all } x \in \mathbb{F}_2^k.$$

- If $\chi_{S_0}(v) = +1$, then $P(v) = P(0^k) > 0$, contradicting $\mathrm{AND}_k(v) = -1$ (since $v \neq 0^k$).
- If $\chi_{S_0}(v) = -1$, then because $k \ge 2$ implies $|\mathbb{F}_2^k| = 2^k \ge 4 > 2$, there exists $x \in \mathbb{F}_2^k \setminus \{0^k, v\}$. Then $x \neq 0^k$ and $x \oplus v \neq 0^k$, so $P(x) < 0$ and $P(x \oplus v) < 0$, contradicting $P(x \oplus v) = -P(x) > 0$.

For $\mathrm{IP}_2$, complementing both coordinates and negating the output converts $\mathrm{IP}_2$ into $\mathrm{AND}_2$ while preserving PTF sparsity identically, giving $\operatorname{mon}_{\pm}(\mathrm{IP}_2) = 3$. For $\mathrm{AND}_2^{\mathrm{pad}}$ on $\mathbb{F}_2^3$, restricting any $3$-bit PTF to $x_2 = 0$ collapses pairs $(S, S \cup \{2\})$ by summing their coefficients, yielding a $2$-bit PTF for $\mathrm{AND}_2$ of no greater sparsity, hence $\operatorname{mon}_{\pm}(\mathrm{AND}_2^{\mathrm{pad}}) = 3$. $\square$

---

### 2.2 Refutation of Srinivasan's $3^n$ Conjecture for $\mathrm{IP}_6$ and Every $n \ge 3$

**Theorem 2 (`ip6_has_ptf_26`, `srinivasan_refuted_all_n`).** *$\mathrm{IP}_6$ admits an explicit $26$-monomial integer PTF in the $\{-1, 1\}$ Walsh–Fourier basis with minimum margin $1$ across all $64$ inputs:*

$$\operatorname{mon}_{\pm}(\mathrm{IP}_6) \le 26 < 27 = 3^3.$$

*Consequently, for every integer $n \ge 3$,*

$$\operatorname{mon}_{\pm}(\mathrm{IP}_{2n}) \le 26^{\lfloor n/3 \rfloor} \cdot 3^{n \bmod 3} < 3^n.$$

**Construction.** Encode each subset $S \subseteq \{0, \dots, 5\}$ by the integer bitmask $M(S) = \sum_{i \in S} 2^i \in \{0, \dots, 63\}$, where bits $(0, 1)$, $(2, 3)$, and $(4, 5)$ are the three inner-product coordinate pairs. Define

$$P_{\mathrm{IP}_6}(x) = \sum_{(m, w) \in \mathcal{L}_{\mathrm{IP}_6}} w \cdot \chi_m(x)$$

using the $26$ pairs $(m, w)$ below:

| Mask $m$ | Binary | Weight $w$ | Mask $m$ | Binary | Weight $w$ |
|---:|:---|---:|---:|:---|---:|
| 0 | `000000` | $+5$ | 42 | `101010` | $+4$ |
| 4 | `000100` | $+8$ | 43 | `101011` | $-12$ |
| 5 | `000101` | $+8$ | 44 | `101100` | $-11$ |
| 6 | `000110` | $+10$ | 45 | `101101` | $-13$ |
| 9 | `001001` | $+6$ | 46 | `101110` | $-17$ |
| 12 | `001100` | $-7$ | 48 | `110000` | $-14$ |
| 13 | `001101` | $-11$ | 50 | `110010` | $-12$ |
| 14 | `001110` | $-11$ | 53 | `110101` | $-13$ |
| 26 | `011010` | $+7$ | 54 | `110110` | $-11$ |
| 32 | `100000` | $+13$ | 59 | `111011` | $+11$ |
| 34 | `100010` | $+7$ | 60 | `111100` | $+10$ |
| 37 | `100101` | $+16$ | 61 | `111101` | $+8$ |
| 38 | `100110` | $+10$ | 62 | `111110` | $+16$ |

Across all $64$ inputs $x \in \mathbb{F}_2^6$, exact integer evaluation verifies $\mathrm{IP}_6(x) \cdot P_{\mathrm{IP}_6}(x) \ge 1$.

For arbitrary $n \ge 3$, write $n = 3q + r$ with $q = \lfloor n/3 \rfloor \ge 1$ and $r = n \bmod 3 \in \{0, 1, 2\}$. Because $\mathrm{IP}_{2(a+b)} = \mathrm{IP}_{2a} \oplus \mathrm{IP}_{2b}$ and multiplying PTFs on disjoint variables multiplies their support sizes (`xorProd_has_ptf`), taking $q$ disjoint copies of $P_{\mathrm{IP}_6}$ and $r$ copies of $P_{\mathrm{IP}_2}(x_0, x_1) = 1 + (-1)^{x_0} + (-1)^{x_1}$ produces a PTF for $\mathrm{IP}_{2n}$ of sparsity at most

$$26^q \cdot 3^r < 27^q \cdot 3^r = 3^{3q + r} = 3^n.$$

**Anti-loophole check for the $\{0, 1\}$ basis (`ip_zero_one_exact_2_pow_n`).** If instead monomials are taken in the $\{0, 1\}$ variables $a_i, b_i \in \{0, 1\}$, then $\mathrm{IP}_{2n}(a, b) = \prod_{i=0}^{n-1}(1 - 2 a_i b_i) = \sum_{A \subseteq [n]} (-2)^{|A|} \prod_{i \in A} a_i b_i$ is an exact $2^n$-monomial representation, which is strictly below $3^n$ for all $n \ge 1$. Thus Srinivasan's $3^n$ lower bound fails under **both** polynomial bases.

---

### 2.3 Refutation of Rocco Servedio's Multiplicativity Conjecture

**Theorem 3 (`servedio_refuted_symmetric`, `servedio_refuted_minimal`, `servedio_exponential_separation`).** *Rocco Servedio's PTF sparsity multiplicativity conjecture is false on $\{-1, 1\}^3$:*

1. **Symmetric identical-function counterexample ($15 < 16$).** Take $f = g = \mathrm{AND}_3 : \{-1, 1\}^3 \to \{-1, 1\}$. Both depend on all $3$ variables and require exact PTF sparsity $s = t = 4$ (Theorem 1), so $st = 16$. Yet $f \oplus g : \{-1, 1\}^6 \to \{-1, 1\}$ is strictly sign-represented (min margin $1$ over all $64$ inputs) by the $15$-monomial integer polynomial (with bits $0,1,2$ for $x$ and bits $3,4,5$ for $y$):

| Mask $m$ | Weight $w$ | Mask $m$ | Weight $w$ | Mask $m$ | Weight $w$ |
|---:|---:|---:|---:|---:|---:|
| 0 | $+39$ | 29 | $+11$ | 52 | $+11$ |
| 4 | $-17$ | 39 | $+9$ | 53 | $+9$ |
| 5 | $-19$ | 46 | $+9$ | 56 | $-15$ |
| 6 | $-17$ | 48 | $-13$ | 60 | $+9$ |
| 7 | $-7$ | 24 | $-15$ | 62 | $+9$ |

   Taking $r$-fold tensor powers of this $15$-term PTF yields an explicit PTF for the $2r$-fold product of $\mathrm{AND}_3$ of sparsity at most $15^r < 16^r = 4^{2r}$, establishing an exponential-factor violation $(15/16)^r \to 0$.

2. **Minimal-sparsity counterexample on $\{-1, 1\}^3$ ($11 < 12$).** Take $f = \mathrm{AND}_3$ ($s = 4$) and $g = \mathrm{AND}_2^{\mathrm{pad}}$ ($t = 3$, $st = 12$). Their product $f \oplus g$ is strictly sign-represented (min margin $1$ over all $64$ inputs) by the $11$-monomial integer polynomial (bits $0,1,2$ for $x$; bits $3,4$ for $y$; bit $5$ unused):

$$\mathcal{L}_{3,2} = \{(0, 7), (3, -7), (5, -3), (8, -7), (12, 9), (16, -7), (18, 5), (23, 3), (24, -9), (25, 5), (31, 5)\}.$$

---

## 3. Scope and Limitations

- **Compendium scope:** `FORM-20164` catalogs the Simons Institute compendium *Real Analysis in Computer Science: A collection of Open Problems* (Filmus et al., 2014). This submission resolves both questions in the self-contained entry **"PTF Sparsity for Inner Product Mod 2"** (Section 3, p. 14: Srikanth Srinivasan's $3^n$ conjecture and Rocco Servedio's multiplicativity conjecture); it does not address other entries in the compendium.
- **Exact asymptotic exponent:** Our work strictly refutes the $3^n$ lower bound for every $n \ge 3$ and establishes the improved exponential upper bound $\operatorname{mon}_{\pm}(\mathrm{IP}_{2n}) \le 26^{\lfloor n/3 \rfloor} \cdot 3^{n \bmod 3}$ (base $26^{1/3} \approx 2.9625 < 3$). Combined with Bruck's spectral lower bound $\Omega(2^n)$, the exact limiting base $c = \lim_{n \to \infty} \operatorname{mon}_{\pm}(\mathrm{IP}_{2n})^{1/n} \in [2, 26^{1/3}]$ remains open, as does determining the exact minimum sparsity of $\mathrm{IP}_6$ (which is at most $26$).
- **Status of $n = 2$ ($\mathrm{IP}_4$):** Heuristic/perceptron screening over all $\binom{16}{8} = 12{,}870$ eight-monomial supports found no $8$-term PTF for $\mathrm{IP}_4$, suggesting $\operatorname{mon}_{\pm}(\mathrm{IP}_4) = 9$ and that $n = 3$ ($\mathrm{IP}_6$) is the minimal dimension at which Srinivasan's $3^n$ bound fails; a formal LP-duality proof of $\operatorname{mon}_{\pm}(\mathrm{IP}_4) \ge 9$ is not needed for our refutations and is left as an auxiliary remark.

---

## 4. Verification and Reproduction

### Lean 4.36.0 Machine Verification

The formalization in `PTFSparsity.lean` compiles against Lean 4.36.0 + Mathlib v4.36.0 with zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, and uses only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`):

```bash
python3 tools/lean_check.py --require-compile solutions/FORM-20164/inner-product-ptf-sparsity/PTFSparsity.lean
```

### Exact Integer Python Verification

The standalone standard-library script `check.py` independently verifies all three explicit integer PTF certificates (for $\mathrm{IP}_6$, $\mathrm{AND}_3 \oplus \mathrm{AND}_3$, and $\mathrm{AND}_3 \oplus \mathrm{AND}_2$) over all truth-table inputs with exact integer arithmetic, along with exhaustive $\mathbb{F}_2$-orthogonality witnesses for $\operatorname{mon}_{\pm}(\mathrm{AND}_2) = 3$ and $\operatorname{mon}_{\pm}(\mathrm{AND}_3) = 4$:

```bash
python3 solutions/FORM-20164/inner-product-ptf-sparsity/check.py
```

---

## 5. References

1. Y. Filmus, H. Hatami, S. Heilman, E. Mossel, R. O'Donnell, S. Sachdeva, A. Wan, and K. Wimmer, *Real Analysis in Computer Science: A collection of Open Problems*, Simons Institute for the Theory of Computing, December 8, 2014, Section 3, p. 14 ("PTF Sparsity for Inner Product Mod 2", citing Srikanth Srinivasan, 2010, and Rocco Servedio). [PDF](https://simons.berkeley.edu/sites/default/files/openprobsmerged.pdf)
2. R. O'Donnell, *Open Problems in Analysis of Boolean Functions*, Simons Symposium, 2012 (Problem 23). [arXiv:1204.6447](https://arxiv.org/abs/1204.6447)
3. R. O'Donnell, *Analysis of Boolean Functions*, Cambridge University Press, 2014.
4. J. Bruck, *Harmonic analysis of polynomial threshold functions*, SIAM Journal on Discrete Mathematics 3(2), 168–177, 1990.
5. J. Bruck and R. Smolensky, *Polynomial threshold functions, $\mathrm{AC}^0$ functions, and spectral norms*, SIAM Journal on Computing 21(1), 33–42, 1992.
6. M. Krause and P. Pudlák, *On the computational power of depth-2 circuits with threshold and modulo gates*, Theoretical Computer Science 174(1–2), 137–156, 1997.
