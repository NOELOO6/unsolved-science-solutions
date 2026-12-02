# Simultaneous Resolution of Problem 5 (Conjecture 2) and Problem 6 of Skaskiv (2018) on Entire Functions of Bounded $L$-Index

## 1. Problem Statement and Background

In his 2018 survey *"Progress in the open problems in theory of functions of bounded index"* (*Matematychni Studii* **49**(1), 2018, pp. 109–112, `doi:10.15330/ms.49.1.109-112`), O. B. Skaskiv reviewed the open problems from Bandura–Skaskiv (2015, 2017) on entire functions of bounded $L$-index in a direction $b \in \mathbb{C}^n \setminus \{0\}$. For $n = 1$ and direction $b = 1$, let $L : \mathbb{C} \to (0, \infty)$ be a positive continuous function. Recall the standard definitions from Skaskiv (2018, pp. 109–111):

- **Bounded $L$-index:** An entire function $F : \mathbb{C} \to \mathbb{C}$ is of *bounded $L$-index* if there exists $m_0 \in \mathbb{Z}_+$ such that for every $m \in \mathbb{Z}_+$ and every $z \in \mathbb{C}$,
  $$\frac{|F^{(m)}(z)|}{m! \, L(z)^m} \le \max_{0 \le k \le m_0} \frac{|F^{(k)}(z)|}{k! \, L(z)^k}.$$
- **Class $Q = Q_1^1$:** For each $\eta > 0$, define
  $$\lambda(\eta) := \sup_{z \in \mathbb{C}} \sup\left\{ \frac{L(z + t_1)}{L(z + t_2)} : t_1, t_2 \in \mathbb{C},\; |t_1 - t_2| \le \frac{\eta}{\min\{L(z + t_1), L(z + t_2)\}} \right\}.$$
  One writes $L \in Q$ if $\lambda(\eta) < +\infty$ for every $\eta > 0$.
- **Exceptional set $G_r(F)$:** For $r > 0$,
  $$G_r(F) := \bigcup_{a \in \mathbb{C} : F(a) = 0} \left\{ w \in \mathbb{C} : |w - a| < \frac{r}{L(a)} \right\}.$$
- **Zero-counting function:** For $z \in \mathbb{C}$ and $r > 0$, let $n_z(r, F)$ denote the number of zeros of $F$ in the closed disc $\{a \in \mathbb{C} : |a - z| \le r\}$ counted with multiplicity, and set
  $$n(r) := \sup_{z \in \mathbb{C}} n_z\!\left(\frac{r}{L(z)}, F\right), \qquad r_0 := \sup_{r > 0} \frac{r}{2\, n(r)\, \lambda(r)}.$$

Bandura and Skaskiv (2017) proved that if $L \in Q$, $F$ is entire, $|F'(z)| \le P\, |F(z)|\, L(z)$ on $\mathbb{C} \setminus G_{r_1}(F)$ for some $r_1 > 0, P > 0$, and there exists $r_2 > 0$ with $n(r_2) < \infty$ satisfying the strict threshold inequality $2 r_1 n(r_2) < r_2 / \lambda(r_2)$ (i.e., $r_1 < r_0$), then $F$ has bounded $L$-index. Skaskiv (2018, p. 111) explicitly noted that it was unknown whether this threshold restriction is essential and posed the following two open questions:

> **Problem 5 (Bandura–Skaskiv 2015, Problem 7 / Conjecture 2):** Let $F$ be entire in $\mathbb{C}^n$, $L \in Q_b^n$, and $\mathbb{C}^n \setminus G_r^b(F) \ne \emptyset$. Is $F$ of bounded $L$-index in direction $b$ if and only if:
> 1. there exist $r > 0$ and $P = P(r) > 0$ such that $|\partial_b F(z)| / (|F(z)|\, L(z)) \le P$ for all $z \in \mathbb{C}^n \setminus G_r^b(F)$; and
> 2. there exist $r > 0$ and $\tilde{n}(r) \in \mathbb{Z}_+$ such that $n_b(r / L(z^0), z^0, 1/F) \le \tilde{n}(r)$ for all $z^0 \in \mathbb{C}^n$ (with $F(z^0 + t b) \not\equiv 0$)?

> **Problem 6 (Bandura–Skaskiv 2017, Problem 3):** With $r_0 = \sup_{r > 0} \frac{r}{2 n(r) \lambda(r)}$, do there exist an entire function $F$ in $\mathbb{C}^n$ and a continuous positive function $L : \mathbb{C}^n \to \mathbb{R}_+$ such that:
> 1. there exist $r_1 > r_0$ and $P > 0$ with $|\partial_b F(z)| / (|F(z)|\, L(z)) \le P$ for all $z \in \mathbb{C}^n \setminus G_{r_1}^b(F)$; and
> 2. for every $0 < r_2 < r_0$, $\sup_{z \in \mathbb{C}^n \setminus G_{r_2}^b(F)} |\partial_b F(z)| / (|F(z)|\, L(z)) = +\infty$ and $n(r_2) \in (0, +\infty)$?

### Main Result

We construct a single explicit pair $(F, L)$ in dimension $n = 1$ ($b = 1$) that **simultaneously refutes Problem 5 (Conjecture 2)** and **answers Problem 6 in the affirmative**, proving that the Bandura–Skaskiv threshold condition $r_1 < r_0$ is genuinely essential. Every step of the proof is machine-checked in Lean 4 (`BoundedLIndexCounterexample.lean`, theorems `problem5_conjecture2_disproved`, `problem6_affirmative`, and `skaskiv_2018_problems_5_and_6`).

---

## 2. Method and Construction

The core mechanism exploits the interaction between a **doubly quasi-periodic entire function** (whose logarithmic derivative grows linearly in $\operatorname{Im} z$ away from its lattice zeros) and a **two-level horizontal-strip weight $L \in Q$** that is small ($L = 1$) at large $|\operatorname{Im} z|$ and large ($L = 10$) near the real axis. At radius $r_1 = 4/5 > 1/\sqrt{2}$, the unit-scale excluded discs around lattice points with $|\operatorname{Im} a| \ge 2$ merge to cover the entire outer half-planes $\{|\operatorname{Im} z| \ge 3/2\}$, trapping the complement $\mathbb{C} \setminus G_{4/5}(F)$ inside a bounded horizontal strip where $1$-periodicity forces $|F' / (F L)|$ to be uniformly bounded. Yet inside $\{|\operatorname{Im} z| \le 3/2\}$, $L = 10$ shrinks the excluded discs to radius $2/25$, leaving the entire horizontal line $\mathbb{R} + \frac{i}{2}$ outside $G_{4/5}(F)$ (non-vacuous complement). Meanwhile, at any radius $0 < r_2 < r_0 \le 1/4$, the excluded discs have radius $< 1/4 < 1/\sqrt{2}$, leaving the vertical ray $z_m = \frac{1}{2} + (m + \frac{1}{2})i$ outside $G_{r_2}(F)$ where $|F'(z_m) / (F(z_m) L(z_m))| = (2m + 1)\pi \to +\infty$ and the normalized Taylor coefficients violate bounded $L$-index for every candidate index $m_0$.

### 2.1. The Entire Function $F(z)$

Define the Jacobi theta infinite product
$$F(z) := \sin(\pi z) \cdot \prod_{m=1}^{\infty} \bigl(1 - e^{-2\pi m + 2\pi i z}\bigr)\bigl(1 - e^{-2\pi m - 2\pi i z}\bigr) = \sin(\pi z)\, q(z)\, q(-z),$$
where $q(z) := \prod_{m=0}^{\infty} (1 - q_m(z))$ and $q_m(z) := \exp(-2\pi(m+1) + 2\pi i z)$.

1. **Holomorphy and nonvanishing tails:** Since $|q_m(z)| = e^{-2\pi \operatorname{Im} z} (e^{-2\pi})^{m+1}$ with $e^{-2\pi} < 1/2$, the series $\sum_{m=0}^{\infty} |q_m(z)|$ converges everywhere, so $q(z)$ is unconditionally multipliable on $\mathbb{C}$. On every open half-plane $U_M := \{z \in \mathbb{C} : \operatorname{Im} z > -M\}$ ($M \in \mathbb{N}$), the shifted terms satisfy $|q_{m+M}(z)| \le (e^{-2\pi})^{m+1} < 1/2$, whence $1 - q_{m+M}(z)$ lies in the principal slit plane and
   $$\prod_{m=0}^{\infty} \bigl(1 - q_{m+M}(z)\bigr) = \exp\!\left(\sum_{m=0}^{\infty} \log\bigl(1 - q_{m+M}(z)\bigr)\right) \ne 0.$$
   On $U_M$, the termwise derivative satisfies
   $$\left|\frac{d}{dz}\log\bigl(1 - q_{m+M}(z)\bigr)\right| = \frac{2\pi |q_{m+M}(z)|}{|1 - q_{m+M}(z)|} \le 4\pi (e^{-2\pi})^{m+1},$$
   which is uniformly summable. By termwise differentiation on the convex open half-plane $U_M$ (`hasDerivAt_tsum_of_isPreconnected`), $q$ is holomorphic on $U_M$ for every $M$, hence entire on $\mathbb{C}$. Consequently, $F$ is entire (`Differentiable ℂ F` and `ContDiff ℂ ⊤ F`).

2. **Exact zero set:** For any $z \in \mathbb{C}$, choosing $M = \lceil |\operatorname{Im} z| \rceil + 1$ renders the tail of $q(z)$ nonzero, so $q(z) = 0 \iff \exists m \in \mathbb{N},\; q_m(z) = 1 \iff \exists p \in \mathbb{Z}, m \in \mathbb{N},\; z = p - (m+1)i$. Combining $\sin(\pi z) = 0$ ($z \in \mathbb{Z}$), $q(z) = 0$ ($\operatorname{Im} z \in \mathbb{Z}_{\le -1}$), and $q(-z) = 0$ ($\operatorname{Im} z \in \mathbb{Z}_{\ge 1}$) yields
   $$F(z) = 0 \iff z \in \mathbb{Z} + i\mathbb{Z}.$$

3. **Exact quasi-periodicity:** Since $q_m(z + 1) = q_m(z)$ and $\sin(\pi(z+1)) = -\sin(\pi z)$, we have $F(z + 1) = -F(z)$. For vertical shifts by $i$, the product telescopes via $q_m(z + i) = q_{m+1}(z)$ and $q_{m+1}(-(z+i)) = q_m(-z)$, giving $(1 - q_0(z)) q(z + i) = q(z)$ and $q(-(z+i)) = (1 - e^{-2\pi i z}) q(-z)$. Using the exact trigonometric identity
   $$\sin(\pi(z + i))(1 - e^{-2\pi i z}) = -e^{\pi - 2\pi i z}\sin(\pi z)(1 - e^{-2\pi + 2\pi i z})$$
   and handling $1 - q_0(z) = 0$ directly (where both $F(z)$ and $F(z+i)$ vanish) yields for all $z \in \mathbb{C}$ and all $m \in \mathbb{N}$:
   $$F(z + i) = -e^{\pi - 2\pi i z} F(z), \qquad F(z + m i) = (-1)^m e^{\pi m^2 - 2\pi i m z} F(z).$$
   Differentiating gives:
   - $F'(z + 1) = -F'(z)$, so $\frac{F'(z + p)}{F(z + p)} = \frac{F'(z)}{F(z)}$ for every $p \in \mathbb{Z}$.
   - $F'(z + i) = -e^{\pi - 2\pi i z}\bigl(F'(z) - 2\pi i F(z)\bigr)$, so for every $z$ with $F(z) \ne 0$ and every $m \in \mathbb{N}$,
     $$\frac{F'(z + m i)}{F(z + m i)} = \frac{F'(z)}{F(z)} - 2\pi i m.$$

4. **Simplicity of every zero:** At $z = 0$, $q(0) \ne 0$ and $F'(0) = \pi q(0)^2 \ne 0$. At any zero $a \in \mathbb{Z} + i\mathbb{Z}$, the shift relations give $F'(a + 1) = -F'(a)$ and $F'(a + i) = -e^{\pi - 2\pi i a} F'(a)$. By induction on $\mathbb{Z} \times \mathbb{Z}$, $F'(a) \ne 0$ for every zero $a$ of $F$. Thus every zero of $F$ has multiplicity $1$, and $n_z(r, F) = \#\{a \in \mathbb{Z} + i\mathbb{Z} : |a - z| \le r\}$.

### 2.2. The Continuous Strip Weight $L \in Q$

Define
$$L(z) := 1 + 9 \min\!\bigl(1, \max(0, 4 - 2|\operatorname{Im} z|)\bigr).$$
Then $L$ is continuous on $\mathbb{C}$, invariant under real integer translations ($L(z + p) = L(z)$ for $p \in \mathbb{Z}$), and satisfies:
- $1 \le L(z) \le 10$ for all $z \in \mathbb{C}$, whence $1 \le \lambda(\eta) \le 10 < \infty$ for all $\eta > 0$, so $L \in Q$.
- $L(z) = 10$ whenever $|\operatorname{Im} z| \le 3/2$ (in particular at all lattice zeros $p + q i$ with $|q| \le 1$).
- $L(z) = 1$ whenever $|\operatorname{Im} z| \ge 2$ (in particular at all lattice zeros $p + q i$ with $|q| \ge 2$).

### 2.3. Sharp Bounds on $n(r)$ and $r_0$

Because $L(z) \ge 1$ everywhere, every disc $\{a : |a - z| \le r / L(z)\}$ has radius $\le r$ and fits inside the integer box centered at $(\lfloor \operatorname{Re} z \rfloor, \lfloor \operatorname{Im} z \rfloor)$ of half-width $\lceil \max(r, 0) \rceil + 2$. Hence
$$n(r) \le \bigl(2(\lceil r \rceil + 2) + 1\bigr)^2 < +\infty \qquad (\forall r > 0).$$
For $0 < r < 1/2$, any disc of radius $r / L(z) < 1/2$ contains at most one Gaussian integer (distinct Gaussian integers are separated by distance $\ge 1$), while at $z = 10i$ ($L(10i) = 1$) it contains $10i$; thus $n(r) = 1$ for all $0 < r < 1/2$. In particular, Condition (2) of Conjecture 2 holds with $r = 1/4$ and $\tilde{n} = 1$, and at $r = 1/4$:
$$r_0 \ge \frac{1/4}{2\, n(1/4)\, \lambda(1/4)} \ge \frac{1/4}{2 \cdot 1 \cdot 10} = \frac{1}{80} > 0.$$

To prove the upper bound $r_0 \le 1/4$, we verify $2 r \le n(r)$ for every $r > 0$ using centers with $L(z) = 1$:
- $0 < r < 1/2$: $n(r) \ge 1 > 2r$ (center $10i$, $\{10i\}$).
- $1/2 \le r < 1$: $n(r) \ge 2 > 2r$ (center $\frac{1}{2} + 10i$, $\{10i, 1 + 10i\}$ at distance $1/2$).
- $1 \le r < 5/2$: $n(r) \ge 5 > 2r$ (center $10i$, 5-point cross at distance $\le 1$).
- $5/2 \le r < 9/2$: $n(r) \ge 9 > 2r$ (center $10i$, $3 \times 3$ lattice grid at distance $\le \sqrt{2} < 5/2$).
- $r \ge 9/2$: with $M := \lfloor r / 2 \rfloor$, the $(2M+1) \times (2M+1)$ lattice square centered at $10i$ has squared distance $\le 2 M^2 \le r^2 / 2 < r^2$ from $10i$, while $2M + 1 > r - 1$ implies $(2M+1)^2 > (r - 1)^2 = 2r + r(r - 4) + 1 > 2r$.

Since $\lambda(r) \ge 1$ for every $r > 0$, it follows that $\frac{r}{2 n(r) \lambda(r)} \le \frac{r}{4r} = \frac{1}{4}$ for all $r > 0$, so
$$\frac{1}{80} \le r_0 \le \frac{1}{4} < \frac{4}{5} =: r_1.$$

### 2.4. Uniform Logarithmic-Derivative Bound Outside $G_{4/5}(F)$

At $r_1 = 4/5$:
1. **Nonempty unbounded complement:** Along the horizontal line $z = x + \frac{i}{2}$ ($x \in \mathbb{R}$), for every lattice zero $a = p + q i$: if $|q| \le 1$, then $L(a) = 10$ so $r_1 / L(a) = 2/25 < 1/2 \le |1/2 - q| \le |z - a|$; if $|q| \ge 2$, then $L(a) = 1$ so $r_1 / L(a) = 4/5 < 3/2 \le |1/2 - q| \le |z - a|$. Thus $\mathbb{R} + \frac{i}{2} \subseteq \mathbb{C} \setminus G_{4/5}(F)$.
2. **Strip confinement and lattice separation:** If $|\operatorname{Im} z| \ge 3/2$, choose $p = \operatorname{round}(\operatorname{Re} z)$ and $q \in \mathbb{Z}$ with $|q| \ge 2$ and $|\operatorname{Im} z - q| \le 1/2$ (rounding $\operatorname{Im} z$ when $|\operatorname{Im} z| \ge 2$, and setting $q = \pm 2$ when $3/2 \le |\operatorname{Im} z| < 2$). Then $L(p + q i) = 1$ and $|z - (p + qi)|^2 \le \frac{1}{4} + \frac{1}{4} = \frac{1}{2} < \frac{16}{25} = (r_1 / L(p+qi))^2$, so $z \in G_{4/5}(F)$. Therefore every $z \notin G_{4/5}(F)$ satisfies $|\operatorname{Im} z| < 3/2$ and $|z - (p + qi)| \ge r_1 / 10 = 2/25$ for all $p, q \in \mathbb{Z}$.
3. **Uniform bound by compactness:** Every $z \notin G_{4/5}(F)$ translates by $w = z - \lfloor \operatorname{Re} z \rfloor$ into the compact fundamental tile
   $$K := \left\{ w \in \mathbb{C} : 0 \le \operatorname{Re} w \le 1,\; |\operatorname{Im} w| \le \frac{3}{2},\; \forall p \in \{-1,0,1,2\},\; q \in \{-2,-1,0,1,2\},\; |w - (p + qi)| \ge \frac{2}{25} \right\}.$$
   Because $F$ has no zeros on $K$ and $w \mapsto |F'(w)| / (|F(w)| L(w))$ is continuous on $K$ and $1$-periodic in $\operatorname{Re} w$, it attains a finite bound $P > 0$ on $K$ (numerically $\approx 1.9033$), and hence $|F'(z)| / (|F(z)| L(z)) \le P$ for all $z \in \mathbb{C} \setminus G_{4/5}(F)$.

### 2.5. Blowup for Every $0 < r_2 < r_0$ and Failure of Bounded $L$-Index

Consider the vertical sequence $z_m := z_0 + m i$ ($m \in \mathbb{N}$), where $z_0 := \frac{1}{2} + \frac{i}{2}$. Every $z_m$ satisfies $|z_m - (p + qi)|^2 \ge \frac{1}{4} + \frac{1}{4} = \frac{1}{2}$ for all $p, q \in \mathbb{Z}$, so $F(z_m) \ne 0$, and for every $0 < r_2 < r_0 \le 1/4$ we have $r_2 / L(p+qi) \le r_2 < 1/4 < 1/\sqrt{2} \le |z_m - (p+qi)|$, whence $z_m \notin G_{r_2}(F)$. Moreover, for $m \ge 2$, $\operatorname{Im} z_m = m + \frac{1}{2} \ge \frac{5}{2} > 2$, so $L(z_m) = 1$.

1. **Unboundedness of $|F'/(F L)|$ outside $G_{r_2}(F)$ (Problem 6):** From the quasi-periodicity formula,
   $$\frac{|F'(z_m)|}{|F(z_m)|\, L(z_m)} = \left|\frac{F'(z_0)}{F(z_0)} - 2\pi i m\right| \ge 2\pi m - \left|\frac{F'(z_0)}{F(z_0)}\right| \xrightarrow[m \to \infty]{} +\infty.$$
   Combined with $n(r_2) = 1 \in (0, +\infty)$ for $0 < r_2 < r_0 \le 1/4$, this witnesses Problem 6 affirmatively.

2. **Failure of bounded $L$-index (Refutation of Problem 5 / Conjecture 2):** Differentiating $F(z + m i) = (-1)^m e^{\pi m^2} \bigl(e^{-2\pi i m z} F(z)\bigr)$ $k$ times at $z_0$ by the Leibniz rule (`iteratedDeriv_mul`) and dividing by $k!\, F(z_m)$ cancels all exponential prefactors identically:
   $$\frac{F^{(k)}(z_m)}{k!\, F(z_m)} = \sum_{j=0}^{k} \frac{(-2\pi i m)^j}{j!} \cdot \frac{F^{(k-j)}(z_0)}{(k-j)!\, F(z_0)}.$$
   This is a polynomial in $m$ of exact degree $k$ with nonzero leading coefficient $(-2\pi i)^k / k!$. For any candidate bounded-index integer $m_0 \in \mathbb{N}$:
   - for all $0 \le r \le m_0$ and $m \ge 1$, $|F^{(r)}(z_m)| / (r!\, |F(z_m)|) \le C_{\mathrm{top}}\, m^{m_0}$;
   - for $k = m_0 + 1$ and $m \ge 1$, $|F^{(m_0+1)}(z_m)| / ((m_0+1)!\, |F(z_m)|) \ge \bigl(A_{\mathrm{lead}}\, m - D_{\mathrm{err}}\bigr) m^{m_0}$ with $A_{\mathrm{lead}} = (2\pi)^{m_0+1}/(m_0+1)! > 0$.
   Choosing $m := \max\bigl(2, \lceil (C_{\mathrm{top}} + D_{\mathrm{err}}) / A_{\mathrm{lead}} \rceil + 1\bigr)$ gives $L(z_m) = 1$ and strictly violates the bounded $L$-index inequality at $(m_0 + 1, z_m)$. Hence $F$ is of unbounded $L$-index, disproving Conjecture 2.

---

## 3. Limitations and Scope

- **Problems addressed vs. remaining survey problems:** Skaskiv (2018) surveys eight numbered problems and three conjectures. The present work resolves **Problem 5 (Conjecture 2)** and **Problem 6 ([11, Problem 3])**. Problems 1, 2, 3, 4, 7, 8 and Conjecture 3 of Skaskiv (2018) are distinct PDE, composition, and differential-operator questions outside the scope of this work (Problems 3, 4, and 7 were already reported as solved or partially addressed in Skaskiv 2018).
- **Dimension:** Our Lean 4 formalization directly proves the 1-dimensional formulations `Conjecture2_1D` and `Problem6_1D` ($n = 1$, $b = 1$). Because Conjecture 2 is universally quantified over all $n \ge 1$ and $b \in \mathbb{C}^n \setminus \{0\}$, the 1-dimensional counterexample refutes Conjecture 2 directly (and extends trivially to every $n \ge 1$ via cylindrical extension $F_n(z_1, \dots, z_n) = F(z_1)$, $L_n(z_1, \dots, z_n) = L(z_1)$, $b = e_1$, which also provides witnesses to Problem 6 in every dimension $n \ge 1$).
- **Regularity of $L$ and exact value of $r_0$:** The weight $L$ is continuous and piecewise-linear (meeting the continuity hypothesis $L \in Q$ of Skaskiv 2018 verbatim, though not $C^\infty$; smoothing the transition region $3/2 < |\operatorname{Im} z| < 2$ preserves all properties). Our proof establishes the sharp-enough interval $1/80 \le r_0 \le 1/4 < 4/5 = r_1$ rather than computing the exact numerical value of $r_0$.

---

## 4. Verification and Reproduction

All results are formally verified in Lean 4 (with Mathlib, complete kernel-checked proofs using standard axioms only, kernel-rechecked via `leanchecker`) and independently cross-checked by a pure standard-library Python script (`check.py`).

### Lean 4 Formal Verification

From the repository root, run:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/FORM-20446/bounded-l-index-logarithmic-derivative-counterexample/BoundedLIndexCounterexample.lean
```

Key exported theorems in `SkaskivBoundedLIndex`:
- `problem5_conjecture2_disproved : ¬ Conjecture2_1D`
- `problem6_affirmative : Problem6_1D`
- `skaskiv_2018_problems_5_and_6 : ¬ Conjecture2_1D ∧ Problem6_1D`

Only the three standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

### Python Verification Script

```bash
python3 submissions/solutions/FORM-20446/bounded-l-index-logarithmic-derivative-counterexample/check.py
```

The script verifies exact rational geometric bounds (`1/80 <= r_0 <= 1/4 < r_1 = 4/5`, strip covering, avoidance of $\mathbb{R} + i/2$), numerical quasi-periodicity of $F$ and $F'/F$ to $< 10^{-12}$, sampling of the fundamental tile ($\max_K |F'/(F L)| \approx 1.9033 < 20$), and explicit violation of the bounded $L$-index inequality for $m_0 = 0, \dots, 6$.

---

## 5. References

1. O. B. Skaskiv, *Progress in the open problems in theory of functions of bounded index*, Matematychni Studii **49**(1) (2018), 109–112. `doi:10.15330/ms.49.1.109-112`
2. A. I. Bandura and O. B. Skaskiv, *Open problems for entire functions of bounded index in direction*, Matematychni Studii **43**(1) (2015), 103–109.
3. A. I. Bandura and O. B. Skaskiv, *Directional logarithmic derivative and the distribution of zeros of an entire function of bounded $L$-index along the direction*, Ukrainian Mathematical Journal **69**(3) (2017), 500–508.
4. A. I. Bandura, *Some improvements of criteria of $L$-index boundedness in direction*, Matematychni Studii **47**(1) (2017), 27–32.
5. A. I. Bandura and O. B. Skaskiv, *Entire Functions of Several Variables of Bounded Index*, Lviv: Publisher I. E. Chyzhykov, 2016, 128 pp.
