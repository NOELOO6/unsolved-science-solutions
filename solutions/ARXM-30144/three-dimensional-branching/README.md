# Unbounded Gilbert–Steiner Branching Degree in Three Dimensions

## Abstract

We prove that for every integer $N \ge 2$ and every concavity exponent $p \in \left[1 - \frac{1}{10(N-1)^2},\, 1\right)$, there exists an optimal Euclidean single-source Gilbert–Steiner tree in $\mathbb{R}^3$ containing a nonterminal junction vertex of degree $N + 2$. In contrast to the earlier four-dimensional construction ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952)), which balanced two heavy sinks against a symmetric light polygon in an orthogonal two-plane of $\mathbb{R}^4$, the three-dimensional construction uses **one** heavy sink of mass $1$ and $N$ light sinks of equal mass $t > 0$ placed on a narrow symmetric circular arc of half-angle $\alpha = \arcsin(2/5)$ in the transverse plane of $\mathbb{S}^2 \subset \mathbb{R}^3$. Because the light arc is one-sided, balancing the transverse flux tilts the heavy sink strictly opposite to the light arc; this tilt generates a strictly positive $O(t^{2p})$ quadratic form $Q(L)$ on every proper mixed subset that dominates the $O(t^2)$ convexity deficit of $(1 + kt)^{2p}$ uniformly over all $h \in [0, 1]$ whenever $t^{2(1-p)} \le \frac{1}{500(N-1)^2}$.

This resolves the remaining open three-dimensional case ($d = 3$) of Cherkashin's dimension-only branching-degree question immediately following Question 1.2 of the Sofia collection (`arXiv:2611.03403`): no upper bound on the nonterminal branching degree of optimal single-source Gilbert–Steiner trees can depend solely on the ambient dimension $d$ for any $d \ge 3$. Together with the classical bounded-degree regime in $\mathbb{R}^2$, this establishes the sharp dimensional threshold at $d = 3$. Moreover, for every $p \in [9/10, 1)$, the maximum achievable branching degree in $\mathbb{R}^3$ grows at least as $\left\lfloor (10(1 - p))^{-1/2} \right\rfloor + 3 = \Omega\!\left((1 - p)^{-1/2}\right)$ as $p \to 1^-$. All core algebraic, geometric, convexity, and quadratic-root inequalities of the general proof are machine-checked in Lean 4 / Mathlib (`Star3D.lean`, 16 theorems, zero `sorry`), and an explicit degree-$12$ optimal star in $\mathbb{R}^3$ ($1$ heavy + $10$ light sinks, $p = 255/256$, $t = 2^{-1024}$) is independently certified across all $2^{11} = 2{,}048$ sink subsets with zero floating-point arithmetic (`check.py`).

---

## 1. Problem Statement and Dimensional Dichotomy

In the Euclidean single-source **Gilbert–Steiner** (branched optimal transport) problem with concavity exponent $p \in (0, 1)$, a single source of mass $M = \sum_{i=1}^m m_i$ supplies $m$ sinks of positive masses $m_1, \dots, m_m > 0$ via a geometric network $T \subset \mathbb{R}^d$, where each directed edge $e$ of length $\ell(e)$ carrying flow $f_e > 0$ incurs cost $f_e^p \ell(e)$.

Immediately following Question 1.2 of the Sofia open-problem collection [1], Cherkashin asked whether there exists a finite upper bound $C_d$ on the degree of nonterminal (Steiner) branching vertices in optimal single-source Gilbert–Steiner trees in $\mathbb{R}^d$, depending **only on the ambient dimension $d$** (uniformly over $p \in (0, 1)$ and over all positive sink masses). Prior to this work, the $d = 2$ case was classically known to be bounded [1, 2], `albertojrigail` ([PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382)) proved a lower bound growing with $d$ and fixed-$p$ upper bounds, and NOELOO6 ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952)) proved unbounded branching degree for $d \ge 4$ alongside a matching bounded mass-ratio upper bound in every dimension $d$. The critical dimension $d = 3$ remained open.

| Regime | Status | Result & attribution |
| --- | --- | --- |
| $d = 2$ | Bounded degree | Classical planar single-source branching bounds (see [1, 2]). |
| $d = 3$, unrestricted masses | **Unbounded degree** | **This work**: explicit non-asymptotic optimal star of degree $N + 2$ in $\mathbb{R}^3$ for every $N \ge 2$ and $p \in \left[1 - \frac{1}{10(N-1)^2},\, 1\right)$, yielding $\Omega\!\left((1 - p)^{-1/2}\right)$ as $p \to 1^-$. |
| $d \ge 4$, unrestricted masses | Unbounded degree | Companion `NOELOO6` construction ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952)): degree $N + 3$ in $\mathbb{R}^4$ for $p \in [1 - 2/N^2, 1)$; also implied by isometric embedding from $d = 3$. |
| Fixed $p \in (0, 1)$, varying $d$ | Growing lower & fixed-$p$ upper bounds | Earlier catalog contribution by `albertojrigail` ([PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382)). |
| Fixed $d$ and bounded mass ratio $\rho$ | Dimension-only upper bound | Companion `NOELOO6` Theorem 2 ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952)): $n/2 \le (1 + 2\sqrt{2\rho \ln n})^d$, uniformly in $p \in (0, 1)$. |

**Theorem 1 (Unbounded Branching Degree in $\mathbb{R}^3$).** *Fix an integer $N \ge 2$, set $\alpha := \arcsin(2/5)$, and let $p \in \left[1 - \frac{1}{10(N-1)^2},\, 1\right)$. Let $t > 0$ be any positive real number satisfying*

$$t^{2(1 - p)} \le \frac{1}{500(N - 1)^2}.$$

*Define the $N$ symmetric angles $\phi_j := -\alpha + \frac{2\alpha(j - 1)}{N - 1}$ ($j = 1, \dots, N$) and their mean cosine $\bar{c} := \frac{1}{N}\sum_{j=1}^N \cos\phi_j$. Then there exists a unique $h \in [0, 1]$ solving*

$$\big((1 + Nt)^p - N t^p h\big)^2 + N^2 t^{2p} \bar{c}^2 (1 - h^2) = 1,$$

*and it satisfies $0 < h < 2p t^{1-p}$. With $s := \sqrt{1 - h^2}$, $x_0 := (1 + Nt)^p - N t^p h$, and $y_0 := N t^p s \bar{c}$, the unit vectors*

$$e_0 := (x_0,\, y_0,\, 0) \in \mathbb{S}^2, \qquad e_j := (h,\, -s\cos\phi_j,\, s\sin\phi_j) \in \mathbb{S}^2 \quad (j = 1, \dots, N)$$

*define a globally optimal single-source Gilbert–Steiner star in $\mathbb{R}^3$ with source at $(-1, 0, 0)$, nonterminal junction at $(0, 0, 0)$ of degree $N + 2$, one heavy sink of mass $1$ at $e_0$, and $N$ light sinks of mass $t$ at $e_1, \dots, e_N$. By isometric embedding, the same holds in every $\mathbb{R}^d$ with $d \ge 3$.*

**Corollary 1 (Asymptotic Degree Growth in $\mathbb{R}^3$).** *For every $p \in [9/10,\, 1)$, there exists an optimal single-source Gilbert–Steiner tree in $\mathbb{R}^3$ with a nonterminal junction vertex of degree at least*

$$\left\lfloor \frac{1}{\sqrt{10(1 - p)}} \right\rfloor + 3 = \Omega\!\left((1 - p)^{-1/2}\right).$$

---

## 2. Calibration Criterion and Proof Strategy (Method)

Fix $p \in (0, 1)$, sink masses $m_0, m_1, \dots, m_N > 0$ with total mass $M = \sum_{j=0}^N m_j$, and unit vectors $z, e_0, e_1, \dots, e_N \in \mathbb{S}^2$. Place the single source at $-z$, the candidate Steiner junction at $0$, and sink $j$ at $e_j$. The candidate star $S$ has incoming edge $(-z, 0)$ carrying flow $M$ and $N + 1$ outgoing edges $(0, e_j)$ carrying flows $m_j$, with total cost

$$C(S) = M^p + \sum_{j=0}^N m_j^p.$$

### Lemma 1 (Sufficient Calibration Conditions — Volz–Brazil–Ras–Swanepoel–Thomas)

*Suppose the directions and masses satisfy the vector balance identity and all subset splitting inequalities:*

$$\sum_{j=0}^N m_j^p e_j = M^p z,$$

$$\left\|\sum_{j \in I} m_j^p e_j\right\| \le \left(\sum_{j \in I} m_j\right)^p \qquad \text{for every } I \subseteq \{0, 1, \dots, N\}.$$

*Then the star $S$ is globally optimal among all single-source Gilbert–Steiner networks connecting $-z$ to $\{e_0, \dots, e_N\}$.*

**Proof.** This is the sufficiency direction of Theorem 1.3 in [1]. Because $x \mapsto x^p$ is strictly concave, an optimal single-source network is a directed arborescence $T$ rooted at $-z$. For each directed edge $e = (u_e, v_e) \in E(T)$ oriented away from $-z$, let $I(e) \subseteq \{0, \dots, N\}$ denote the set of sinks downstream of $e$, so $f_e = \sum_{j \in I(e)} m_j$, and let $w_e := \sum_{j \in I(e)} m_j^p e_j$. By Cauchy–Schwarz and the subset inequality for $I(e)$,

$$w_e \cdot (v_e - u_e) \le \|w_e\|\,\|v_e - u_e\| \le f_e^p \|v_e - u_e\|.$$

Summing over $e \in E(T)$ and exchanging the order of summation, the edges with $j \in I(e)$ form the unique directed path $P_j$ from $-z$ to $e_j$, telescoping to $\sum_{e \in P_j}(v_e - u_e) = e_j + z$. Hence

$$C(T) = \sum_{e \in E(T)} f_e^p \|v_e - u_e\| \ge \sum_{j=0}^N m_j^p e_j \cdot (e_j + z) = \sum_{j=0}^N m_j^p + M^p = C(S). \quad \square$$

### Why a One-Sided Arc Succeeds in $\mathbb{R}^3$

In $\mathbb{R}^4$, two heavy sinks span a two-plane $\mathrm{span}\{z, v\}$ leaving an orthogonal two-plane $P \cong \mathbb{R}^2$ for a balanced regular $N$-gon ($\sum u_j = 0$). In $\mathbb{R}^3$, the orthogonal complement of $z$ is only two-dimensional, so both a symmetric heavy pair plus a light circle and a single centered heavy sink plus a balanced light circle fail:

- With a single centered heavy sink ($e_0 = z$) and a balanced light circle ($\sum u_j = 0$), every mixed subset $I = \{0\} \cup L$ has squared norm $(1 + k t^p h)^2 + t^{2p}(1 - h^2)\|U\|^2$, whose $O(t^{2p})$ term $+t^{2p}\|U\|^2$ has the **wrong sign** relative to $(1 + kt)^{2p}$, causing the subset inequality to fail.
- Placing the $N$ light directions on a **one-sided narrow arc** $u_j = (-\cos\phi_j, \sin\phi_j)$ in the transverse plane shifts their mean to $(-\bar{c}, 0)$ with $\bar{c} > 0$. Exact transverse balance forces the single heavy sink to tilt to $e_0 = (x_0, +y_0, 0)$ with $y_0 = N t^p s \bar{c} > 0$ — strictly opposite to the light arc. In any mixed subset $I = \{0\} \cup L$, the cross-term $-2 k t^p s \bar{c}_L y_0 = -2 k N t^{2p} s^2 \bar{c}\bar{c}_L$ flips the sign of the $O(t^{2p})$ contribution from destructive to strictly stabilizing, yielding the exact positive-definite quadratic margin $k N t^{2p} s^2 Q(L) + k(N-k) t^{2p} h^2$.

---

## 3. Two Geometric Lemmas on a Narrow Circular Arc

Fix $N \ge 2$ and $\alpha := \arcsin(2/5) \in (0, \pi/2)$, so that

$$\sin\alpha = \frac{2}{5}, \qquad \cos^2\alpha = \frac{21}{25}, \qquad \gamma := \cos^2\alpha - 4\sin^2\alpha = \frac{21}{25} - \frac{16}{25} = \frac{1}{5}.$$

Define $u_j := (-c_j, \sigma_j) = (-\cos\phi_j, \sin\phi_j) \in \mathbb{S}^1$ for $\phi_j := -\alpha + \frac{2\alpha(j - 1)}{N - 1}$ ($j = 1, \dots, N$). Since $\phi_{N+1-j} = -\phi_j$, we have $\sum_{j=1}^N \sigma_j = 0$ and $\bar{c} := \frac{1}{N}\sum_{j=1}^N c_j \in [\cos\alpha, 1)$ (strictly less than $1$ since $N \ge 2$ and $c_1 = \cos\alpha < 1$).

### Lemma 2 (Quantitative Arc Subset Norm Gap)

*For every exponent $p \in \left[1 - \frac{1}{10(N-1)^2},\, 1\right)$ and every subset $L \subseteq \{1, \dots, N\}$ of cardinality $k = |L| \ge 2$, letting $U := \sum_{j \in L} u_j$, we have*

$$k^{2p} - \|U\|^2 > \frac{4 k^2}{500(N - 1)^2}.$$

**Proof.** Enumerate $L$ in increasing order $1 \le i_1 < i_2 < \dots < i_k \le N$. For every $1 \le a < b \le k$, we have $i_b - i_a \ge b - a$, so the half-angle separation satisfies

$$0 < \frac{(b - a)\alpha}{N - 1} \le \frac{\phi_{i_b} - \phi_{i_a}}{2} = (i_b - i_a)\frac{\alpha}{N - 1} \le \alpha < \frac{\pi}{2}.$$

Because $\sin$ is strictly increasing and concave on $[0, \pi/2]$ with $\sin 0 = 0$, every $\theta \in [0, \alpha]$ satisfies $\sin\theta \ge \frac{\sin\alpha}{\alpha}\theta$. Hence

$$\|u_{i_a} - u_{i_b}\| = 2\sin\!\left(\frac{\phi_{i_b} - \phi_{i_a}}{2}\right) \ge 2\sin\!\left(\frac{(b - a)\alpha}{N - 1}\right) \ge \frac{2\sin\alpha}{N - 1}(b - a) = \frac{4(b - a)}{5(N - 1)}.$$

Using the identity $k^2 - \|U\|^2 = \sum_{1 \le a < b \le k} \|u_{i_a} - u_{i_b}\|^2$ together with the weight-sum identity $\sum_{j=1}^{k-1}(k - j)j^2 = \frac{k^2(k^2 - 1)}{12}$ (formalized in `Star3D.lean` as `chord_weight_sum`),

$$k^2 - \|U\|^2 \ge \frac{16}{25(N - 1)^2} \sum_{j=1}^{k-1}(k - j)j^2 = \frac{4 k^2(k^2 - 1)}{75(N - 1)^2},$$

so

$$\frac{\|U\|^2}{k^2} \le 1 - \frac{4(k^2 - 1)}{75(N - 1)^2}.$$

Next, consider $g(x) := x^2 - 1 - 4\ln x$ on $[2, \infty)$. Since $g(2) = 3 - 4\ln 2 > 0$ and $g'(x) = 2x - 4/x = (2x^2 - 4)/x > 0$ for all $x \ge 2$, we have $k^2 - 1 > 4\ln k$ for every integer $k \ge 2$ (`four_log_lt_sq_sub_one`). Meanwhile, $e^{-y} \ge 1 - y$ and $1 - p \le \frac{1}{10(N-1)^2}$ yield

$$k^{-2(1 - p)} = e^{-2(1 - p)\ln k} \ge 1 - 2(1 - p)\ln k \ge 1 - \frac{\ln k}{5(N - 1)^2} = 1 - \frac{15\ln k}{75(N - 1)^2}.$$

Subtracting the two bounds and using $\ln k \ge \ln 2 > 3/5$ gives (`arc_subset_quantitative_gap`)

$$k^{-2(1 - p)} - \frac{\|U\|^2}{k^2} > \frac{16\ln k - 15\ln k}{75(N - 1)^2} = \frac{\ln k}{75(N - 1)^2} > \frac{3}{375(N - 1)^2} = \frac{4}{500(N - 1)^2}.$$

Multiplying both sides by $k^2$ establishes the claimed gap. $\square$

### Lemma 3 (Uniform Positivity of the Mixed-Subset Quadratic Form $Q(L)$)

*For any nonempty proper subset $L \subsetneq \{1, \dots, N\}$ of cardinality $k \in \{1, \dots, N - 1\}$, write $\bar{u}_L = (-\bar{c}_L, \bar{\sigma}_L) := \frac{1}{k}\sum_{j \in L} u_j$, and define*

$$Q(L) := 2\bar{c}\bar{c}_L - \bar{c}^2 - \frac{k}{N}\big(\bar{c}_L^2 + \bar{\sigma}_L^2\big).$$

*Then*

$$Q(L) \ge \frac{N - k}{N}\big(\cos^2\alpha - 4\sin^2\alpha\big) = \frac{N - k}{5N} > 0.$$

**Proof.** Let $L^c := \{1, \dots, N\} \setminus L$ have cardinality $r := N - k \in \{1, \dots, N - 1\}$ and barycenter $\bar{u}_{L^c} = (-\bar{c}_{L^c}, \bar{\sigma}_{L^c})$. Since $\bar{u} := \frac{1}{N}\sum_{j=1}^N u_j = (-\bar{c}, 0)$ satisfies $N\bar{u} = k\bar{u}_L + r\bar{u}_{L^c}$, we have $\bar{u}_L - \bar{u} = \frac{r}{N}(\bar{u}_L - \bar{u}_{L^c})$. Completing the square gives the exact identity (`arc_quadratic_decomp`)

$$Q(L) = 2\bar{u}\cdot\bar{u}_L - \|\bar{u}\|^2 - \frac{k}{N}\|\bar{u}_L\|^2 = \left(1 - \frac{k}{N}\right)\|\bar{u}_L\|^2 - \|\bar{u}_L - \bar{u}\|^2 = \frac{r}{N}\left(\|\bar{u}_L\|^2 - \frac{r}{N}\|\bar{u}_L - \bar{u}_{L^c}\|^2\right).$$

Every vector $u_j$ in the arc $[-\alpha, \alpha]$ has first coordinate $-\cos\phi_j \le -\cos\alpha$, so their average $\bar{u}_L$ satisfies $\|\bar{u}_L\|^2 \ge \bar{c}_L^2 \ge \cos^2\alpha$. Likewise, any two points $u_i, u_j$ in the arc satisfy $\|u_i - u_j\| = 2\sin(|\phi_i - \phi_j|/2) \le 2\sin\alpha$, so by the triangle inequality

$$\|\bar{u}_L - \bar{u}_{L^c}\| = \left\|\frac{1}{kr}\sum_{i \in L}\sum_{j \in L^c}(u_i - u_j)\right\| \le 2\sin\alpha \implies \|\bar{u}_L - \bar{u}_{L^c}\|^2 \le 4\sin^2\alpha.$$

Since $0 < r/N < 1$, substituting these bounds yields (`arc_quadratic_lower_bound`, `gamma_two_fifths`)

$$Q(L) \ge \frac{r}{N}\big(\cos^2\alpha - 4\sin^2\alpha\big) = \frac{N - k}{5N} > 0. \quad \square$$

---

## 4. Proof of Theorem 1 and Corollary 1

Fix $N \ge 2$, $\alpha = \arcsin(2/5)$, $p \in \left[1 - \frac{1}{10(N-1)^2},\, 1\right)$, and $t > 0$ satisfying $t^{2(1-p)} \le \frac{1}{500(N-1)^2}$. Set $M := 1 + Nt$. Note immediately that $1 - p \le \frac{1}{10(N-1)^2} \le \frac{1}{10}$, hence $p \in [9/10, 1)$ and $2p - 1 \ge \frac{4}{5} \ge 8(1 - p)$. Since $t \in (0, 1)$ and $N \le 2(N - 1)$,

$$t < t^{2p - 1} \le \big(t^{2(1 - p)}\big)^4 \le \frac{1}{500^4 (N - 1)^8},$$

so

$$N t < N t^{2p - 1} \le \frac{2}{500^4 (N - 1)^7} \le \frac{2}{500^4} < 10^{-10}, \qquad N t^p = N t^{2p-1} t^{1-p} < 10^{-10}.$$

Also define $h_1 := 2p t^{1-p}$. Then $h_1 < 2 t^{1-p} \le \frac{2}{\sqrt{500}(N - 1)} < \frac{1}{10}$.

### Step 1: Existence and Uniqueness of the Balanced Configuration on $\mathbb{S}^2$

Consider the quadratic polynomial

$$F(h) := \big(M^p - N t^p h\big)^2 + N^2 t^{2p}\bar{c}^2(1 - h^2) - 1 = A h^2 + B h + C,$$

where $A := N^2 t^{2p}(1 - \bar{c}^2) > 0$ (as $\bar{c} < 1$), $B := -2 N t^p M^p$, and $C := M^{2p} - 1 + N^2 t^{2p}\bar{c}^2$.

1. **At $h = 0$:** $F(0) = C = M^{2p} - 1 + N^2 t^{2p}\bar{c}^2 > 0$ because $M = 1 + Nt > 1$.
2. **At $h = h_1 = 2p t^{1-p}$:** By concavity of $x \mapsto (1 + x)^p$, we have $1 < M^p < 1 + pNt$. Since $N t^p h_1 = 2pNt < 2 \cdot 10^{-10} < 1$, it follows that $0 < M^p - N t^p h_1 < 1 - pNt$. Squaring and using $N^2 t^{2p}\bar{c}^2(1 - h_1^2) < N^2 t^{2p}$,
   $$F(h_1) < (1 - pNt)^2 + N^2 t^{2p} - 1 = Nt\big(-2p + p^2 N t + N t^{2p - 1}\big) < Nt\!\left(-\frac{9}{5} + 2 \cdot 10^{-10}\right) < 0.$$
3. **At $h = 1$:** Because $p t^{1-p} = h_1/2 < 1/20 < 1$, we have $pNt < N t^p$, hence $M^p - N t^p < 1 + pNt - N t^p < 1$. Meanwhile $M^p - N t^p > 1 - 10^{-10} > 0$, so $F(1) = (M^p - N t^p)^2 - 1 < 0$.

By `balance_quad_unique_root` in `Star3D.lean`, $F$ possesses a **unique** root $h \in [0, 1]$, and it satisfies $0 < h < h_1 = 2p t^{1-p} < 1/10$. Setting $s := \sqrt{1 - h^2} \in (0, 1)$, $x_0 := M^p - N t^p h$, and $y_0 := N t^p s \bar{c}$, we have $x_0 > 1 - 2pNt > 0$, $y_0 > 0$, and $x_0^2 + y_0^2 = F(h) + 1 = 1$ (`heavy_unit_from_quad`). Thus $e_0 = (x_0, y_0, 0)$ and $e_j = (h, -s c_j, s\sigma_j)$ ($j = 1, \dots, N$) all lie on $\mathbb{S}^2$ (`light_unit`).

They are pairwise distinct and distinct from $-z = (-1, 0, 0)$: $x_0 > 0$ and $h > 0$ exclude $-z$; $y_0 > 0 > -s c_j$ separates $e_0$ from every $e_j$; and $s > 0$ with distinct $u_1, \dots, u_N$ separates $e_1, \dots, e_N$. Finally, exact balance holds identically in all three coordinates (`balance_3d`):

$$e_0 + \sum_{j=1}^N t^p e_j = \left(x_0 + N t^p h,\; y_0 - t^p s \sum_{j=1}^N c_j,\; t^p s \sum_{j=1}^N \sigma_j\right) = (M^p,\, 0,\, 0) = M^p z.$$

### Step 2: Verification of All $2^{N+1}$ Subset Splitting Inequalities

Let $I \subseteq \{0, 1, \dots, N\}$ consist of $r \in \{0, 1\}$ heavy sink and a subset $L \subseteq \{1, \dots, N\}$ of $k := |L| \in \{0, \dots, N\}$ light sinks, with vector flux $w_I := \sum_{j \in I} m_j^p e_j$.

#### Case 1: No heavy sink ($r = 0$)

For $k \in \{0, 1\}$, $\|w_I\|^2 = k^2 t^{2p} = (kt)^{2p}$ identically. For $2 \le k \le N$, write $U := \sum_{j \in L} u_j$. Then

$$\frac{\|w_I\|^2}{t^{2p}} = k^2 h^2 + (1 - h^2)\|U\|^2.$$

Because $h < 2p t^{1-p} < 2 t^{1-p}$, we have $h^2 < 4 t^{2(1-p)} \le \frac{4}{500(N-1)^2}$. By Lemma 2,

$$k^2 h^2 < \frac{4 k^2}{500(N - 1)^2} < k^{2p} - \|U\|^2.$$

Applying `light_subset_margin_pos` (since $\|U\|^2 \ge 0$ and $h^2 \ge 0$) gives $k^2 h^2 + (1 - h^2)\|U\|^2 < k^{2p}$, hence $\|w_I\| < (kt)^p$.

#### Case 2: With the heavy sink ($r = 1$)

For $k = 0$, $\|e_0\|^2 = 1 = 1^{2p}$ identically. For $k = N$, $I = \{0, \dots, N\}$ is the full star and $\|w_I\|^2 = M^{2p}$ identically by balance. Now assume $1 \le k \le N - 1$, and write $\bar{u}_L = (-\bar{c}_L, \bar{\sigma}_L) = \frac{1}{k}\sum_{j \in L} u_j$.

From $x_0^2 + y_0^2 = 1$, $y_0 = N t^p s \bar{c}$, and $(x_0 + N t^p h)^2 = M^{2p}$, the cross-term satisfies

$$2 N t^p h x_0 = (M^{2p} - 1) + N^2 t^{2p} s^2 \bar{c}^2 - N^2 t^{2p} h^2.$$

Substituting this and $y_0 = N t^p s \bar{c}$ into $\|w_I\|^2 = (x_0 + k t^p h)^2 + (y_0 - k t^p s \bar{c}_L)^2 + (k t^p s \bar{\sigma}_L)^2$ yields the exact identity (`heavy_subset_norm_sq`)

$$\|w_I\|^2 = 1 + \frac{k}{N}(M^{2p} - 1) - k N t^{2p} s^2 Q(L) - k(N - k) t^{2p} h^2.$$

To bound the difference $(1 + kt)^{2p} - 1 - \frac{k}{N}(M^{2p} - 1)$, consider $g(x) := (1 + x)^{2p}$ on $[0, Nt]$. Since $p \in (1/2, 1)$, we have $g''(x) = 2p(2p - 1)(1 + x)^{2p - 2} \le 2p(2p - 1)$ for all $x \ge 0$, so $x \mapsto p(2p - 1)x^2 - (1 + x)^{2p}$ is convex on $[0, \infty)$ (`convex_aux_rpow`). Evaluating its convexity inequality at $\theta = k/N$ between $0$ and $b = Nt$ yields (`rpow_secant_deficit`)

$$(1 + kt)^{2p} - 1 - \frac{k}{N}\big((1 + Nt)^{2p} - 1\big) \ge -p(2p - 1) k(N - k) t^2.$$

Combining this bound with Lemma 3 ($Q(L) \ge \frac{N - k}{N}\gamma$, $\gamma = 1/5$) and $s^2 + h^2 = 1$,

$$(1 + kt)^{2p} - \|w_I\|^2 \ge k(N - k) t^{2p}\Big(s^2 \gamma + h^2 - p(2p - 1) t^{2(1 - p)}\Big).$$

Since $\gamma = 1/5 \le 1$, we have $s^2 \gamma + h^2 = \gamma + (1 - \gamma)h^2 \ge \gamma = \frac{1}{5}$ for every $h \in [0, 1]$. Meanwhile $p(2p - 1) < 1$ and $t^{2(1-p)} \le \frac{1}{500(N-1)^2} \le \frac{1}{500} < \frac{1}{5}$. Therefore (`heavy_subset_margin_pos`)

$$(1 + kt)^{2p} - \|w_I\|^2 > \frac{99}{500}\, k(N - k) t^{2p} > 0,$$

proving $\|w_I\| < (1 + kt)^p$ strictly for every $1 \le k \le N - 1$.

By Lemma 1, the star is globally optimal in $\mathbb{R}^3$. Its central nonterminal vertex $0$ has $1$ incoming edge and $N + 1$ outgoing edges, hence degree $N + 2$. This proves Theorem 1.

**Proof of Corollary 1.** For any $p \in [9/10, 1)$, set $N := \left\lfloor \frac{1}{\sqrt{10(1 - p)}} \right\rfloor + 1$. Since $10(1 - p) \le 1$, we have $N \ge 2$ and $N - 1 \le (10(1 - p))^{-1/2}$, so $1 - p \le \frac{1}{10(N-1)^2}$ and Theorem 1 applies directly to produce an optimal single-source star in $\mathbb{R}^3$ of degree $N + 2 = \left\lfloor \frac{1}{\sqrt{10(1 - p)}} \right\rfloor + 3$. $\square$

---

## 5. Verification, Scope, Limitations, and Reproduction

### Honest Scope and Limitations

| Component | Artifact | Verified Scope |
| --- | --- | --- |
| Explicit degree-$12$ optimal star in $\mathbb{R}^3$ | [check.py](check.py) | Standalone Python 3 standard-library certificate (`fractions.Fraction` + `math.isqrt`, zero floating point) for $N = 10$ rational unit arc vectors ($\tan(\phi_j/2) = \frac{2j - 9}{18}$), $p = 255/256$, $t = 2^{-1024}$. Certifies every $(1 + kt)^{255/256}$ and $k^{255/256}$ via direct integer 256th-power comparison (`root**256 <= scaled < (root+1)**256`), encloses the exact root $h$ via certified monotonicity and sign change, and checks literal 3D coordinate norms across all $2^{11} = 2{,}048$ sink subsets. |
| Core algebraic, geometric, convexity, and analytic theorems | [Star3D.lean](Star3D.lean) | Lean 4 v4.36.0 / Mathlib formalization of 16 theorems (`balance_3d`, `heavy_unit_from_quad`, `light_unit`, `heavy_subset_norm_sq`, `arc_quadratic_decomp`, `arc_quadratic_lower_bound`, `gamma_two_fifths`, `heavy_subset_margin_pos`, `light_subset_margin_pos`, `secant_deficit_from_convex`, `convex_aux_rpow`, `rpow_secant_deficit`, `chord_weight_sum`, `four_log_lt_sq_sub_one`, `balance_quad_unique_root`, `arc_subset_quantitative_gap`). Compiles with zero warnings, zero `sorry`, and standard axioms `[propext, Classical.choice, Quot.sound]` only. |
| Full general Theorem 1 & Corollary 1 for all $N \ge 2$ | This paper (Sections 2–4) | Complete self-contained analytic proof. The bridge from the formalized lemmas in `Star3D.lean` to the abstract arborescence calibration theorem (Lemma 1) and trigonometric chord concavity ($\sin\theta \ge \frac{\sin\alpha}{\alpha}\theta$) is proved analytically in Sections 2–4 and is not separately formalized as a graph-theoretic theorem in `Star3D.lean`. |

**Limitations and Remaining Open Questions:**

- This construction proves that the branching degree in $\mathbb{R}^3$ grows at least as $\Omega((1 - p)^{-1/2})$ as $p \to 1^-$ using widely separated mass scales ($t \ll 1$). Whether the optimal exponent of $(1 - p)^{-1}$ in $\mathbb{R}^3$ (or $\mathbb{R}^d$ for $d \ge 3$) is strictly larger than $1/2$ remains open.
- As shown by Theorem 2 of the companion $\mathbb{R}^4$ paper [3], unbounded mass ratios are structurally necessary: for bounded mass ratio $\rho = \max_i m_i / \min_i m_i$, the branching degree remains bounded solely in terms of $d$ and $\rho$.
- The two-dimensional problem ($d = 2$) does not admit a one-sided transverse circular arc (the orthogonal complement of $z$ in $\mathbb{R}^2$ is one-dimensional), consistent with the classical bounded-degree regime in the plane [1, 2].

### Reproduction Steps

**1. Exact zero-float Python certificate (`check.py`):**

```sh
python3 -I check.py
```

Verified output (completes in ~2.5 seconds using Python 3 standard library only):

```text
Degree 12 in R^3: verified all 2048 subsets (1 heavy + 10 light sinks, p = 255/256, t = 2^-1024, min Q(L) > 1/16) with exact 256th-root and square-root intervals.
```

**2. Lean 4 / Mathlib verification (`Star3D.lean`):**

From a Lean 4 v4.36.0 / Mathlib project (such as `upstream-us/formal`):

```sh
lake env lean /path/to/three-dimensional-branching/Star3D.lean
```

Verified result: exits with status `0`, zero warnings, zero `sorry`, and `#print axioms` confirms all 16 theorems depend exclusively on `[propext, Classical.choice, Quot.sound]`.

---

## References

1. Sofia open-problem collection (§1, Question 1.2 and Theorem 1.3), [arXiv:2611.03403](https://arxiv.org/pdf/2611.03403).
2. D. Cherkashin, Gilbert–Steiner branching degree bounds, [arXiv:2507.13532](https://arxiv.org/abs/2507.13532).
3. Companion four-dimensional construction and bounded mass-ratio obstruction (`NOELOO6`, merged 30 November 2026): [PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952) and [`../four-dimensional-branching/README.md`](../four-dimensional-branching/README.md).
4. Prior Unsolved Science catalog contribution (`albertojrigail`): [PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382).
