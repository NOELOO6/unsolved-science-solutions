# Disproof of De Koninck and Kátai's Conjecture on $q$-Normal Numbers and Additive Functions

**Problem ID:** `FORM-21707`  
**Target Paper:** Jean-Marie De Koninck and Imre Kátai, *"About an unsolved problem involving normal numbers"*, *Annales Univ. Sci. Budapest., Sect. Comp.* **44** (2015), 227–232, DOI [`10.71352/ac.44.227`](https://doi.org/10.71352/ac.44.227).  
**Resolution Type:** Complete **negative resolution (disproof)** of the Conjecture on p. 229 for **every** integer base $q \ge 2$, formalized with complete kernel-checked proofs in Lean 4.36.0 (`NormalNumberAdditiveDiscrepancy.lean`, standard axioms only).

---

## 1. Problem Statement

Let $\mathcal{A}$ denote the set of all real-valued additive arithmetic functions $h : \mathbb{N}_+ \to \mathbb{R}$ (satisfying $h(mn) = h(m) + h(n)$ whenever $\gcd(m, n) = 1$). Fix an integer base $q \ge 2$. A real number $\alpha \in \mathbb{R}$ is called **$q$-normal** if the sequence $(\{q^n \alpha\})_{n \ge 1}$ is uniformly distributed modulo $1$, where $\{x\} = x - \lfloor x \rfloor$ denotes the fractional part. Given real numbers $y_1, \dots, y_N$, their discrepancy is
$$
D(y_1, \dots, y_N) := \sup_{0 \le a \le b \le 1} \left| \frac{1}{N} \#\{1 \le n \le N : \{y_n\} \in [a, b)\} - (b - a) \right|.
$$
Setting $z_n(h, \alpha) := h(n) + q^n \alpha$, De Koninck and Kátai (2015, Theorem 1, p. 229) proved that for Lebesgue-almost every $\alpha \in \mathbb{R} \setminus \mathbb{Q}$,
$$
\lim_{N \to \infty} \sup_{h \in \mathcal{A}} D\bigl(z_1(h, \alpha), \dots, z_N(h, \alpha)\bigr) = 0, \tag{2.1}
$$
and noted in Remark 1 (by setting $h \equiv 0$) that $(2.1)$ implies $\alpha$ is $q$-normal. Immediately thereafter (p. 229), they posed the converse:

> **Conjecture (De Koninck & Kátai, 2015, p. 229).** *If $\alpha$ is a $q$-normal number, then $(2.1)$ holds.*

---

## 2. Main Result

We **disprove** De Koninck and Kátai's Conjecture for **every** integer base $q \ge 2$ in a strong quantitative form:

> **Theorem (`de_koninck_katai_conjecture_disproved`).** For every integer $q \ge 2$, there exist an irrational $q$-normal real number $\alpha \in (0, 1)$ and a **single fixed** real-valued additive function $h \in \mathcal{A}$ (taking values in $\frac{1}{q}\mathbb{Z}_{\ge 0}$, with $h(1) = 0$ and $h(mn) = h(m) + h(n)$ for all coprime $m, n \ge 1$) such that:
> 1. **($q$-normality and irrationality)** $\alpha \in \mathbb{R} \setminus \mathbb{Q}$ is $q$-normal: for all $0 \le a \le b \le 1$,
>    $$\lim_{N \to \infty} \frac{1}{N} \#\{1 \le n \le N : \{q^n \alpha\} \in [a, b)\} = b - a,$$
>    and $\lim_{N \to \infty} D(q^1 \alpha, \dots, q^N \alpha) = 0$.
> 2. **(Exact fractional-part collapse)** For every integer $n \ge 1$, $\{h(n) + q^n \alpha\} \in [0, 1/q)$.
> 3. **(Persistent uniform discrepancy lower bound)** For every integer $N \ge 1$,
>    $$\sup_{h' \in \mathcal{A}} D\bigl(z_1(h', \alpha), \dots, z_N(h', \alpha)\bigr) \ge D\bigl(z_1(h, \alpha), \dots, z_N(h, \alpha)\bigr) \ge 1 - \frac{1}{q} \ge \frac{1}{2}.$$
>    In particular, $(2.1)$ fails for $\alpha$: $\lim_{N \to \infty} \sup_{h' \in \mathcal{A}} D(z_1(h', \alpha), \dots, z_N(h', \alpha)) \ne 0$.

---

## 3. Method of Proof

The proof is completely elementary and avoids measure theory, infinite product measures, Borel–Cantelli, and prime-number asymptotics, combining four self-contained ingredients:

1. **Prime-power coupling of an additive function and a base-$q$ expansion.**
   To any assignment $c : \mathbb{N} \to \{0, \dots, q - 1\}$ on exact prime powers, associate:
   - the additive function $h_c(n) := \frac{1}{q} \sum_{p^e \parallel n} c(p^e)$ (with $h_c(1) = 0$), which satisfies $h_c(mn) = h_c(m) + h_c(n)$ whenever $\gcd(m, n) = 1$ because the prime-power factorizations of coprime integers are disjoint;
   - the base-$q$ digit sequence $d_0 := 0$ and $d_n := (- \sum_{p^e \parallel n} c(p^e)) \bmod q \in \{0, \dots, q - 1\}$ for $n \ge 1$;
   - the real number $\alpha_c := \sum_{k=0}^\infty d_k q^{-(k+1)} \in [0, 1]$.

   For every $n \ge 1$, shifting $\alpha_c$ by $q^n$ yields $q^n \alpha_c \equiv d_n / q + \sum_{j=1}^\infty d_{n+j} q^{-(j+1)} \pmod 1$. Since $h_c(n) + d_n / q \in \mathbb{Z}$ identically, the leading base-$q$ digit cancels completely:
   $$h_c(n) + q^n \alpha_c \equiv \sum_{j=1}^\infty \frac{d_{n+j}}{q^{j+1}} \in \left[0, \frac{1}{q}\right) \pmod 1$$
   whenever $(d_k)$ is not eventually constant $q - 1$ (which holds automatically once $\alpha_c$ is $q$-normal). Testing the discrepancy against $[0, 1/q)$ immediately yields $D(z_1(h_c, \alpha_c), \dots, z_N(h_c, \alpha_c)) \ge 1 - 1/q$ for every $N \ge 1$.

2. **Exact finite second-moment bound via character orthogonality and Rankin's smooth-number trick.**
   Fix any block length $L \ge 1$, any nonzero character vector $t = (t_0, \dots, t_{L-1}) \in (\mathbb{Z}/q\mathbb{Z})^L \setminus \{0\}$ (with some $t_s \ne 0$), and $N \ge 1$. Let $\zeta = e^{2\pi i / q}$, $M = N + L + 1$, and
   $$S_t(N, c) := \sum_{n=1}^N \prod_{j=0}^{L-1} \zeta^{t_j d_{n+j}} = \sum_{n=1}^N \prod_{j=0}^{L-1} \prod_{p^e \parallel (n+j)} \zeta^{-t_j c(p^e)}.$$
   Averaging $|S_t(N, c)|^2$ uniformly over the finite product $f \in (\operatorname{Fin} q)^M$ and expanding by finite Fubini (`Fintype.prod_sum`) plus root-of-unity orthogonality shows that a pair $(m, n) \in \{1, \dots, N\}^2$ contributes $1$ iff for every prime power $p^e < M$ the net exponent of $c(p^e)$ is divisible by $q$, and $0$ otherwise.
   - If $m + s$ has a prime factor $p > K \ge L$, then $p$ cannot divide $m + j$ for any $j \ne s$ (since $|j - s| < L < p$). Because $t_s \not\equiv 0 \pmod q$, cancellation forces $p \mid (n + j)$ for some $j \in \{0, \dots, L - 1\}$, restricting $n$ to at most $L(\lfloor (N + L)/K \rfloor + 1)$ values.
   - If $m + s$ is $K$-smooth (all prime factors $\le K$), Rankin's bound at exponent $1/2$ together with $(1 - p^{-1/2})^{-1} \le 1 + 4 p^{-1/2} \le e^{4/\sqrt{p}}$ and $\sum_{k=1}^K k^{-1/2} \le 2\sqrt{K}$ bounds the number of $K$-smooth integers in $[1, N + L]$ by $\sqrt{N + L}\, e^{8\sqrt{K}}$.
   Choosing $K = \lfloor (\log N)^2 / 1024 \rfloor$ gives the uniform finite second-moment bound
   $$\frac{1}{q^M} \sum_{f : \operatorname{Fin} M \to \operatorname{Fin} q} \left|\frac{S_t(N, f)}{N}\right|^2 \le \frac{4096 L}{(\log N)^2}$$
   for all sufficiently large $N$.

3. **Tychonoff compactness without measure theory.**
   Along the geometric grids $N_{m, j} := \lceil (1 + 1/m)^j \rceil$ ($m, L \ge 1$, $j \ge J_0(q, m, L)$), $\log N_{m, j} \ge j / (2m)$. Finite Markov's inequality plus a telescoping sum $\sum_{j=J_0}^R j^{-2} \le 2/J_0$ shows that for every finite cutoff $R$, the intersection $G_R \subseteq (\mathbb{N} \to \operatorname{Fin} q)$ of all constraints $|S_t(N_{m, j}, c)/N_{m, j}| \le 1/m$ ($1 \le m, L \le R$, $t \ne 0$, $J_0 \le j \le R$) has complement fraction $< 1/16$ on finitely many coordinates, hence is **nonempty** and **closed** in the compact Tychonoff product space $\mathbb{N} \to \operatorname{Fin} q$ (`Pi.compactSpace`). By the finite intersection property (`IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed`), there exists $c^* : \mathbb{N} \to \operatorname{Fin} q$ satisfying every constraint simultaneously.

4. **From character sums to $q$-normality and irrationality.**
   Geometric-grid interpolation gives $S_t(N, c^*)/N \to 0$ for every $L \ge 1$ and $t \ne 0$. Finite Fourier inversion on $(\mathbb{Z}/q\mathbb{Z})^L$ implies that every length-$L$ base-$q$ block $w \in \{0, \dots, q-1\}^L$ occurs in $(d_n)$ with exact asymptotic density $q^{-L}$. In particular, digit $0$ occurs infinitely often, so $(d_k)$ is never eventually $q - 1$, giving exact bijective correspondence between $q$-adic intervals $[m/q^L, (m+1)/q^L)$ and length-$L$ prefixes. Approximating arbitrary $[a, b) \subseteq [0, 1]$ by $q$-adic unions proves uniform distribution of $(\{q^n \alpha_{c^*}\})$ (i.e. $q$-normality), $D(q^1\alpha_{c^*}, \dots, q^N\alpha_{c^*}) \to 0$, and irrationality of $\alpha_{c^*}$.

---

## 4. Scope and Limitations

- **Scope of resolution:** This work **completely disproves** the explicit Conjecture on p. 229 of De Koninck and Kátai (2015) for every integer base $q \ge 2$ (using the exact definitions of additive function, $q$-normality, and discrepancy from pp. 227–229).
- **Open problem on p. 229 (separate question):** De Koninck and Kátai also pose an *Open problem* on p. 229 asking to *construct* an explicit real number $\alpha$ for which $(2.1)$ *holds* (their Theorem 1 gives almost-all existence). Our disproof explains why $q$-normality alone cannot certify $(2.1)$—a constructive witness for $(2.1)$ must exclude $q$-normal numbers whose base-$q$ digits correlate with an additive function—and leaves the separate constructive open problem untouched.
- **Existence via compactness:** The counterexample assignment $c^* : \mathbb{N} \to \operatorname{Fin} q$ is obtained non-constructively via Tychonoff compactness (standard `Classical.choice` axiom in Lean 4), which suffices to refute the universal quantification *"for every $q$-normal $\alpha$, $(2.1)$ holds"*.

---

## 5. Reproduction

### Exact Python Verification

```bash
python3 check.py
```

`check.py` (Python 3 standard library only) verifies exact additivity on coprime pairs, exact rational fractional-part collapse $\{h_c(n) + q^n \alpha_c\} \in [0, 1/q)$ for $q \in \{2, 3, 5, 10\}$, exact finite second-moment equality over all $q^M$ assignments, Rankin's smooth-number upper bound, and empirical $q$-normality up to $N = 20000$.

### Machine-Checked Lean 4 Proof

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck NormalNumberAdditiveDiscrepancy.lean
```

Verifies `NormalNumberAdditiveDiscrepancy.lean` in Lean 4.36.0 + Mathlib with kernel recheck (`leanchecker`), confirming complete kernel-checked proofs with zero custom axioms and standard axioms `[propext, Classical.choice, Quot.sound]` only.

---

## 6. References

1. J.-M. De Koninck and I. Kátai, *About an unsolved problem involving normal numbers*, Annales Univ. Sci. Budapest., Sect. Comp. **44** (2015), 227–232. DOI: `10.71352/ac.44.227`.
2. H. Daboussi and H. Delange, *On multiplicative arithmetical functions whose modulus does not exceed one*, J. London Math. Soc. (2) **26** (1982), no. 2, 245–264.
3. I. Kátai, *A remark on a theorem of H. Daboussi*, Acta Math. Hungar. **47** (1986), no. 1–2, 223–225.
4. P. Erdős and P. Turán, *On a problem in the theory of uniform distribution I–II*, Nederl. Akad. Wetensch. **51** (1948), 1146–1154, 1262–1269.
5. R. A. Rankin, *The difference between consecutive prime numbers*, J. London Math. Soc. **13** (1938), 242–247.
