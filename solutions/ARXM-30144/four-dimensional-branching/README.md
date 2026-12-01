# Unbounded Gilbert–Steiner Branching Degree in Four Dimensions

## Abstract

We prove that for every integer $N \ge 4$ and every exponent $p \in [1 - 2/N^2,\, 1)$, there exists an optimal Euclidean single-source Gilbert–Steiner tree in $\mathbb{R}^4$ containing a nonterminal junction vertex of degree $N + 3$. The construction places two heavy sinks of mass $1$ and $N$ light sinks of equal mass $t > 0$ on the unit sphere $\mathbb{S}^3$, with the light directions forming an axial perturbation of a regular $N$-gon in an orthogonal two-plane and the heavy directions spanning the complementary plane. For sufficiently small $t > 0$, the star satisfies the exact calibration conditions of Volz, Brazil, Ras, Swanepoel, and Thomas.

This resolves Cherkashin's dimension-only branching-degree question immediately following Question 1.2 of the Sofia collection (`arXiv:2611.03403`): no upper bound on the branching degree of optimal single-source Gilbert trees can depend solely on the ambient dimension $d$ for any $d \ge 4$. Moreover, choosing $N = \lfloor \sqrt{2/(1 - p)} \rfloor$ shows that the maximum achievable branching degree in $\mathbb{R}^4$ grows at least as $\Omega((1 - p)^{-1/2})$ as $p \to 1^-$. Conversely, we prove a matching **dimension-only upper bound** whenever the ratio $\rho = \max_i m_i / \min_i m_i$ of outgoing masses is bounded, showing that separated mass scales are structurally necessary. The three-dimensional case ($d = 3$) remains open.

This solution is **merged** upstream on Unsolved Science ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952), merged 30 November 2026). The distinct maximal-distance rectangle problem (Question 3.3 of the Sofia collection) is resolved in the companion paper [RECTANGLE.md](RECTANGLE.md).

---

## 1. Introduction and Status Overview

In the Euclidean single-source **Gilbert–Steiner** (branched optimal transport) problem with concavity exponent $p \in (0, 1)$, a single source of mass $M = \sum_{i=1}^m m_i$ supplies $m$ sinks of positive masses $m_1, \dots, m_m$ via a geometric network $T \subset \mathbb{R}^d$, where each directed edge $e$ of length $\ell(e)$ carrying flow $f_e > 0$ incurs cost $f_e^p \ell(e)$. A basic structural question asks how large the degree of a nonterminal (Steiner) branching vertex in an optimal network can be.

Immediately following Question 1.2 of the Sofia collection [1], Cherkashin asked whether the maximum branching degree of an optimal single-source Gilbert–Steiner tree admits an upper bound depending **only on the ambient dimension $d$** (uniformly over $p \in (0, 1)$ and over sink masses). An earlier catalog contribution by `albertojrigail` ([PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382)) established a lower bound growing with the dimension $d$ together with an upper bound for each fixed exponent $p$. The construction proved here achieves arbitrarily high degree while keeping the dimension fixed at $d = 4$.

| Regime | Status | Result & attribution |
| --- | --- | --- |
| $d = 2$ | Bounded degree | Classical planar single-source branching bounds (see [1, 2]). |
| $d = 3$ | **Open** | Remains open for dimension-only bounds uniform in $p \in (0, 1)$. |
| $d \ge 4$, unrestricted masses | **Unbounded degree** | **This work** ([PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952)): degree $N + 3$ in $\mathbb{R}^4$ for every $N \ge 4$ and $p \in [1 - 2/N^2, 1)$, yielding $\Omega((1-p)^{-1/2})$ as $p \to 1^-$. |
| Fixed $p \in (0, 1)$, varying $d$ | Growing lower & fixed-$p$ upper bounds | Earlier catalog contribution by `albertojrigail` ([PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382)). |
| Fixed $d$ and bounded mass ratio $\rho$ | **Dimension-only upper bound** | **This work** (Theorem 2): $n/2 \le (1 + 2\sqrt{2\rho \ln n})^d$, uniformly in $p \in (0, 1)$. |

**Theorem 1 (Unbounded Branching Degree in $\mathbb{R}^4$).** *For every integer $N \ge 4$ and every exponent $p \in [1 - 2/N^2,\, 1)$, there exists an optimal single-source Gilbert–Steiner star in $\mathbb{R}^4$ with one source, two heavy sinks of mass $1$, and $N$ light sinks of equal sufficiently small mass $t > 0$, whose central nonterminal vertex has degree $N + 3$. By isometric embedding, the same holds in every $\mathbb{R}^d$ with $d \ge 4$.*

**Corollary 1 (Asymptotic Growth in $\mathbb{R}^4$).** *For every $p \in [7/8, 1)$, there exists an optimal single-source Gilbert–Steiner tree in $\mathbb{R}^4$ with a nonterminal vertex of degree at least*

$$\left\lfloor \sqrt{\frac{2}{1 - p}} \right\rfloor + 3 = \Omega\!\left((1 - p)^{-1/2}\right).$$

**Theorem 2 (Bounded Mass-Ratio Obstruction).** *Let $S$ be an optimal single-source Gilbert–Steiner star in $\mathbb{R}^d$ with exponent $p \in (0, 1)$ and $n$ outgoing sinks whose masses satisfy $\max_i m_i / \min_i m_i \le \rho$. Then*

$$\frac{n}{2} \le \left(1 + 2\sqrt{2\rho \ln n}\right)^d.$$

*In particular, for every fixed dimension $d$ and mass ratio $\rho \ge 1$, the branching degree is bounded independently of $p$.*

---

## 2. Calibration Criterion for Star Optimality

Fix $p \in (0, 1)$, sink masses $m_1, \dots, m_m > 0$ with total mass $M = \sum_{i=1}^m m_i$, and unit vectors $z, e_1, \dots, e_m \in \mathbb{S}^{d-1}$. Place the single source at $-z$, the proposed Steiner junction at the origin $0$, and sink $i$ at $e_i$ for $i = 1, \dots, m$. The candidate star $S$ consists of one incoming edge $(-z, 0)$ of flow $M$ and $m$ outgoing edges $(0, e_i)$ of flows $m_i$, with total cost

$$C(S) = M^p + \sum_{i=1}^m m_i^p.$$

### Lemma 1 (Sufficient Calibration Conditions)

*Suppose the sink directions and masses satisfy the balance identity and all subset splitting inequalities:*

$$\sum_{i=1}^m m_i^p e_i = M^p z,$$

$$\left\|\sum_{i \in I} m_i^p e_i\right\| \le \left(\sum_{i \in I} m_i\right)^p \qquad \text{for every } I \subseteq \{1, \dots, m\}.$$

*Then the star $S$ is globally optimal among all single-source Gilbert–Steiner networks connecting $-z$ to $\{e_1, \dots, e_m\}$.*

**Proof.** This is the sufficiency direction of Theorem 1.3 in [1] (attributed there to Volz, Brazil, Ras, Swanepoel, and Thomas), which reduces the single-source concave-cost problem to directed arborescences rooted at $-z$. Let $T$ be any competing arborescence rooted at $-z$ supplying all $m$ sinks, with directed edges $e = (u_e, v_e)$ oriented away from the root. For each edge $e \in E(T)$, let $I(e) \subseteq \{1, \dots, m\}$ denote the set of sinks downstream of $e$, so that the edge carries flow $f_e = \sum_{i \in I(e)} m_i$, and define the vector flux $w_e := \sum_{i \in I(e)} m_i^p e_i$.

By Cauchy–Schwarz and the subset inequality applied to $I(e)$,

$$w_e \cdot (v_e - u_e) \le \|w_e\|\,\|v_e - u_e\| \le \left(\sum_{i \in I(e)} m_i\right)^p \|v_e - u_e\| = f_e^p \|v_e - u_e\|.$$

Summing over all edges $e \in E(T)$ and exchanging the order of summation, the edges $e$ with $i \in I(e)$ form the unique directed path $P_i$ in $T$ from $-z$ to $e_i$, whose displacements telescope to $\sum_{e \in P_i} (v_e - u_e) = e_i - (-z) = e_i + z$. Therefore,

$$C(T) = \sum_{e \in E(T)} f_e^p \|v_e - u_e\| \ge \sum_{e \in E(T)} w_e \cdot (v_e - u_e) = \sum_{i=1}^m m_i^p e_i \cdot (e_i + z).$$

Using $\|e_i\| = 1$, the balance identity $\sum_{i=1}^m m_i^p e_i = M^p z$, and $\|z\| = 1$, the right-hand side evaluates to

$$\sum_{i=1}^m m_i^p + \left(\sum_{i=1}^m m_i^p e_i\right) \cdot z = \sum_{i=1}^m m_i^p + M^p = C(S).$$

Hence $C(T) \ge C(S)$ for every competing arborescence $T$, with equality achieved by $S$. $\square$

---

## 3. Quantitative Subset Norm Bounds on a Regular $N$-Gon

To build the light-sink directions, we place $N$ unit vectors symmetrically on a circle in a two-plane and quantify their strict triangle-inequality deficit.

### Lemma 2 (Regular $N$-Gon Subset Bound)

*Let $N \ge 4$, and let $u_1, \dots, u_N \in \mathbb{S}^1 \subset \mathbb{R}^2$ be the vertices of a regular $N$-gon ordered cyclically (so $\sum_{r=1}^N u_r = 0$). Then for every exponent $p \in [1 - 2/N^2,\, 1)$ and every subset $I \subseteq \{1, \dots, N\}$ of cardinality $k = |I| \ge 2$,*

$$\left\|\sum_{i \in I} u_i\right\| < k^p.$$

*(For mere unboundedness at fixed $N$, existence of some $p < 1$ close to $1$ follows immediately by continuity from $p = 1$, since finitely many sums are involved and distinct unit vectors satisfy the strict triangle inequality. The explicit bound below yields the quantitative threshold $1 - 2/N^2$.)*

**Proof.** First suppose $2 \le k \le N/2$, and let $I^*$ maximize $\left\|\sum_{i \in I} u_i\right\|$ among all $k$-element subsets. If $\sum_{i \in I^*} u_i = 0$, the strict inequality $0 < k^p$ holds trivially. Otherwise, set $w := \left(\sum_{i \in I^*} u_i\right) / \left\|\sum_{i \in I^*} u_i\right\| \in \mathbb{S}^1$, so that

$$\left\|\sum_{i \in I^*} u_i\right\| = \sum_{i \in I^*} (u_i \cdot w).$$

Because $u \mapsto u \cdot w$ is strictly decreasing in angular distance from $w$ on $\mathbb{S}^1$, replacing $I^*$ by $k$ vertices with largest projections onto $w$ (resolving any symmetric tie at the two endpoints consecutively) yields a consecutive arc $A$ of $k$ vertices satisfying

$$\left\|\sum_{i \in I^*} u_i\right\| = \sum_{i \in I^*} (u_i \cdot w) \le \sum_{i \in A} (u_i \cdot w) \le \left\|\sum_{i \in A} u_i\right\|.$$

Thus the maximum norm over $k$-element subsets is attained on $k$ consecutive vertices, say $u_1, \dots, u_k$. Expanding the sum of squared unordered pairwise distances gives

$$\sum_{1 \le r < s \le k} \|u_r - u_s\|^2 = \sum_{1 \le r < s \le k} (2 - 2 u_r \cdot u_s) = k^2 - \left\|\sum_{r=1}^k u_r\right\|^2.$$

Vertices separated by $j = s - r \in \{1, \dots, k - 1\}$ steps have chord length $\|u_r - u_s\| = 2\sin(\pi j / N)$. Since $0 < \pi j / N < \pi / 2$ for $j < k \le N/2$, concavity of $\sin$ on $[0, \pi/2]$ gives $2\sin(\pi j / N) \ge 4j / N$. There are $(k - j)$ pairs at separation $j$, and

$$\sum_{j=1}^{k-1} (k - j) j^2 = k \cdot \frac{(k - 1)k(2k - 1)}{6} - \frac{(k - 1)^2 k^2}{4} = \frac{k^2(k^2 - 1)}{12}.$$

Consequently,

$$k^2 - \left\|\sum_{r=1}^k u_r\right\|^2 \ge \frac{16}{N^2} \cdot \frac{k^2(k^2 - 1)}{12} = \frac{4 k^2 (k^2 - 1)}{3 N^2},$$

and dividing by $k^2$ yields

$$\frac{1}{k^2}\left\|\sum_{r=1}^k u_r\right\|^2 \le 1 - \frac{4(k^2 - 1)}{3 N^2}.$$

Consider $g(x) := x^2 - 1 - 3\ln x$ for $x \ge 2$. We have $g(2) = 3(1 - \ln 2) > 0$ and $g'(x) = (2x^2 - 3)/x > 0$ for all $x \ge 2$, hence $k^2 - 1 > 3\ln k$ for every integer $k \ge 2$. Together with $0 < 1 - p \le 2/N^2$ and the elementary inequality $1 - y \le e^{-y}$, this gives

$$\frac{1}{k^2}\left\|\sum_{r=1}^k u_r\right\|^2 < 1 - \frac{4\ln k}{N^2} \le 1 - 2(1 - p)\ln k \le e^{-2(1 - p)\ln k} = k^{-2(1 - p)}.$$

Multiplying by $k^2$ and taking square roots establishes $\left\|\sum_{i \in I} u_i\right\| < k^p$ for all $2 \le k \le N/2$.

Finally, suppose $N/2 < k \le N$, and set $I^c := \{1, \dots, N\} \setminus I$ with $m := |I^c| = N - k < N/2$. Because $\sum_{i=1}^N u_i = 0$, we have $\left\|\sum_{i \in I} u_i\right\| = \left\|\sum_{i \in I^c} u_i\right\|$. If $m = 0$, the norm is $0 < N^p$. If $m = 1$, then $k = N - 1 \ge 3$ and the norm is $1 < k^p$. If $2 \le m < N/2$, the first part gives $\left\|\sum_{i \in I^c} u_i\right\| < m^p < k^p$. $\square$

---

## 4. Construction in $\mathbb{R}^4$ and Proof of Theorem 1

Decompose $\mathbb{R}^4 = \mathbb{R} z \oplus \mathbb{R} v \oplus P$, where $z$ and $v$ are orthogonal unit vectors and $P \cong \mathbb{R}^2$ is their orthogonal complement. Let $n := N \ge 4$, let $u_1, \dots, u_n \in \mathbb{S}^1 \subset P$ be the vertices of a regular $n$-gon, and fix any exponent $p \in [1 - 2/n^2,\, 1)$. Notice that $N \ge 4$ automatically forces $p \ge 7/8 > 1/2$, hence $2p > 1$.

Let the two heavy sinks each have mass $1$, and let each of the $n$ light sinks have mass $t > 0$, so the total mass is $M = 2 + nt$. Define

$$h := p t^{1 - p}, \qquad x := \frac{(2 + nt)^p - npt}{2}, \qquad a := 2^{p - 1} \in (0, 1).$$

Define the $n + 2$ sink directions by

$$e_+ := x z + \sqrt{1 - x^2}\,v, \qquad e_- := x z - \sqrt{1 - x^2}\,v,$$

$$f_i := h z + \sqrt{1 - h^2}\,u_i \qquad (i = 1, \dots, n).$$

**Proof of Theorem 1.** As $t \to 0^+$, we have $h = p t^{1 - p} \to 0^+$ and $x \to 2^p / 2 = a \in (0, 1)$. Thus for all sufficiently small $t > 0$, both $h$ and $x$ lie strictly inside $(0, 1)$, so $e_+, e_-, f_1, \dots, f_n$ are well-defined unit vectors in $\mathbb{S}^3$. They are pairwise distinct (and distinct from $-z$): $e_\pm$ have opposite nonzero $v$-coordinates and zero $P$-component, while each $f_i$ has zero $v$-coordinate and distinct nonzero $P$-component $\sqrt{1 - h^2}\,u_i$.

#### Step 1: Exact Balance

Each light sink contributes axial weight $t^p h = t^p (p t^{1 - p}) = pt$. Because $\sum_{i=1}^n u_i = 0$ and the $v$-components of $e_+$ and $e_-$ cancel,

$$e_+ + e_- + \sum_{i=1}^n t^p f_i = (2x + npt) z = (2 + nt)^p z = M^p z.$$

Hence the balance identity of Lemma 1 holds identically for every valid $t > 0$.

#### Step 2: Squared Splitting Inequalities

Fix an arbitrary sink subset $I$ consisting of $r \in \{0, 1, 2\}$ heavy sinks and $k \in \{0, \dots, n\}$ light sinks, and write $U := \sum_{i \in I_{\mathrm{light}}} u_i \in P$. We verify the squared splitting inequality $\left\|\sum_{j \in I} m_j^p d_j\right\|^2 \le (r + kt)^{2p}$ in each case.

1. **Zero heavy sinks ($r = 0$).** The subset vector is $kpt\, z + t^p \sqrt{1 - h^2}\, U$. Using $kpt = t^p k h$ and orthogonality $z \perp P$, dividing its squared norm by $t^{2p}$ gives

$$\frac{1}{t^{2p}}\left\|\sum_{i \in I_{\mathrm{light}}} t^p f_i\right\|^2 = k^2 h^2 + (1 - h^2)\|U\|^2.$$

For $k \in \{0, 1\}$, $\|U\| = k$ and the right-hand side equals $k^2 = k^{2p}$ identically. For $2 \le k \le n$, as $t \to 0^+$ we have $h \to 0$, so the right-hand side converges to $\|U\|^2 < k^{2p}$ by Lemma 2. Thus strict inequality holds for all sufficiently small $t > 0$.

2. **One heavy sink ($r = 1$).** By symmetry take $e_+$. For $k = 0$, $\|e_+\|^2 = 1 = 1^{2p}$ identically. For $1 \le k \le n$, the subset vector is $(x + kpt)z + \sqrt{1 - x^2}\,v + t^p \sqrt{1 - h^2}\,U$. Since $z, v, P$ are mutually orthogonal and $x^2 + (1 - x^2) = 1$, its squared norm is

$$1 + 2x kpt + (kpt)^2 + t^{2p}(1 - h^2)\|U\|^2.$$

Subtracting this from $(1 + kt)^{2p}$ and dividing by $t$, observe that $t^{2p - 1} \to 0$ as $t \to 0^+$ because $2p > 1$. Therefore,

$$\lim_{t \to 0^+} \frac{(1 + kt)^{2p} - \left(1 + 2x kpt + k^2 p^2 t^2 + t^{2p}(1 - h^2)\|U\|^2\right)}{t} = 2pk - 2apk = 2pk(1 - a) > 0,$$

since $p > 0$, $k \ge 1$, and $a = 2^{p - 1} < 1$. Hence strict inequality holds for all sufficiently small $t > 0$.

3. **Two heavy sinks ($r = 2$).** The $v$-components of $e_+$ and $e_-$ cancel, and by balance $2x + kpt = (2 + nt)^p - (n - k)pt$. Thus the squared norm is

$$\left[(2 + nt)^p - (n - k)pt\right]^2 + t^{2p}(1 - h^2)\|U\|^2.$$

For $k = n$, we have $U = 0$ and the expression equals $(2 + nt)^{2p}$ identically. For $0 \le k < n$, note that $2^p = 2a$ and $2^{2p - 1} = 2a^2$. Differentiating both smooth powers at $t = 0$ and again using $t^{2p - 1} \to 0$ (since $2p > 1$), we obtain

$$\lim_{t \to 0^+} \frac{(2 + kt)^{2p} - \left[(2 + nt)^p - (n - k)pt\right]^2 - t^{2p}(1 - h^2)\|U\|^2}{t}$$

$$= 2pk \cdot 2^{2p - 1} - 2 \cdot 2^p \left(pn \cdot 2^{p - 1} - (n - k)p\right) = 4a^2 pk - 4ap\big(an - (n - k)\big) = 4ap(n - k)(1 - a) > 0,$$

since $a \in (0, 1)$, $p > 0$, and $k < n$. Strict inequality therefore holds for all sufficiently small $t > 0$.

Because there are only $2^{n + 2}$ subsets for fixed $n$ and $p$, a single sufficiently small $t > 0$ satisfies all subset inequalities simultaneously (strictly for every subset with $2 \le |I| \le n + 1$). By Lemma 1, the resulting star is optimal. Its central junction $0$ has $n + 2$ outgoing edges and $1$ incoming edge, hence degree $N + 3$.

For Corollary 1, whenever $p \in [7/8, 1)$, setting $N := \lfloor \sqrt{2/(1 - p)} \rfloor$ gives $N \ge 4$ and $1 - 2/N^2 \le p < 1$, so Theorem 1 applies directly and yields degree $N + 3 = \lfloor \sqrt{2/(1 - p)} \rfloor + 3$. $\square$

---

## 5. Necessity of Separated Mass Scales (Proof of Theorem 2)

The construction of Theorem 1 sends the mass ratio $1/t \to \infty$. Theorem 2 shows that this separation of mass scales is unavoidable: if all outgoing sink masses lie within a fixed ratio $\rho$, then the branching degree is bounded solely in terms of $d$ and $\rho$, uniformly over $p \in (0, 1)$.

**Proof of Theorem 2.** Let $e_1, \dots, e_n \in \mathbb{S}^{d - 1}$ be the outgoing unit directions of an optimal single-source star in $\mathbb{R}^d$ with masses $m_1, \dots, m_n > 0$ satisfying $\max_i m_i / \min_i m_i \le \rho$, and set $\delta := 1 - p \in (0, 1)$. Define the normalized weights and barycenter

$$w_i := \frac{m_i^p}{S}, \qquad S := \sum_{j=1}^n m_j^p, \qquad \mu := \sum_{i=1}^n w_i e_i.$$

#### Step 1: Concentration Around the Barycenter

By balance, $\sum_{i=1}^n m_i^p e_i = M^p z$ with $M = \sum_{j=1}^n m_j$ and $\|z\| = 1$, so $\|\mu\| = M^p / S$. By Jensen's inequality applied to the concave function $x \mapsto x^p$,

$$\frac{S}{n} = \frac{1}{n}\sum_{j=1}^n m_j^p \le \left(\frac{M}{n}\right)^p = n^{-p} M^p \implies \|\mu\| = \frac{M^p}{S} \ge n^{-(1 - p)} = n^{-\delta}.$$

Furthermore, $m_j \le \rho m_i$ implies $m_j^p \le \rho^p m_i^p \le \rho m_i^p$ for all $i, j$, so $S \le n\rho m_i^p$ and hence $w_i \ge 1/(n\rho)$. Using $\|e_i\| = 1$ and $1 - n^{-2\delta} = 1 - e^{-2\delta \ln n} \le 2\delta \ln n$,

$$\frac{1}{n}\sum_{i=1}^n \|e_i - \mu\|^2 \le \rho \sum_{i=1}^n w_i \|e_i - \mu\|^2 = \rho(1 - \|\mu\|^2) \le \rho(1 - n^{-2\delta}) \le 2\rho\delta \ln n.$$

By Markov's inequality, the subset $J := \{i : \|e_i - \mu\| \le 2\sqrt{\rho\delta \ln n}\}$ has cardinality $|J| \ge n/2$.

#### Step 2: Uniform Pairwise Angular Separation

For any two distinct outgoing edges with masses $A \ge B > 0$ and unit directions $e_i, e_j$, optimality of the star implies the necessary two-sink splitting inequality $\|A^p e_i + B^p e_j\| \le (A + B)^p$ (Theorem 1.3 of [1]). Using the identity $\|A^p e_i + B^p e_j\|^2 = (A^p + B^p)^2 - A^p B^p \|e_i - e_j\|^2$, we obtain

$$A^p B^p \|e_i - e_j\|^2 \ge (A^p + B^p)^2 - (A + B)^{2p} = \big(A^p + B^p - (A + B)^p\big)\big(A^p + B^p + (A + B)^p\big).$$

For fixed $B > 0$, the function $A \mapsto (A + B)^p - A^p$ is strictly decreasing on $(0, \infty)$, so $A \ge B$ gives $(A + B)^p - A^p \le (2^p - 1)B^p$, i.e., $A^p + B^p - (A + B)^p \ge (2 - 2^p)B^p$. Meanwhile $A^p + B^p + (A + B)^p > 2A^p$. Dividing by $A^p B^p$ yields

$$\|e_i - e_j\|^2 \ge 2(2 - 2^p) = 2(2 - 2^{1 - \delta}) \ge 2\delta,$$

where $2 - 2^{1 - \delta} \ge \delta$ holds on $[0, 1]$ by concavity of $\delta \mapsto 2 - 2^{1 - \delta} - \delta$ (which vanishes at $\delta = 0$ and $\delta = 1$).

#### Step 3: Volume Packing

The open balls $B(e_i, r_0)$ of radius $r_0 := \sqrt{2\delta}/2 = \sqrt{\delta/2}$ centered at $i \in J$ are pairwise disjoint and all lie inside the ball $B(\mu, R_0)$ of radius $R_0 := 2\sqrt{\rho\delta \ln n} + r_0$. Comparing $d$-dimensional Euclidean volumes cancels $\delta$ completely:

$$\frac{n}{2} \le |J| \le \left(\frac{R_0}{r_0}\right)^d = \left(1 + \frac{2\sqrt{\rho\delta \ln n}}{\sqrt{\delta/2}}\right)^d = \left(1 + 2\sqrt{2\rho \ln n}\right)^d.$$

Because the right-hand side grows as $O((\ln n)^{d/2}) = o(n)$, $n$ is bounded by a constant depending only on $d$ and $\rho$. $\square$

---

## 6. Verification, Scope, and Reproducibility

| Component | Artifact | Verification Scope |
| --- | --- | --- |
| Explicit degree-$11$ optimal star in $\mathbb{R}^4$ | [check.py](check.py) | Exact Python `fractions.Fraction` + iterated `math.isqrt` $32$nd-root interval arithmetic (width $2^{-180}$, zero floating-point) for $N = 8$ rational unit directions, $p = 31/32$, $t = 2^{-64}$, certifying all $2^{10} = 1{,}024$ subsets and all $27$ cardinality classes. |
| Algebraic star identities & first-order margins | [Star.lean](Star.lean) | Lean 4 / Mathlib proofs of axial balance (`balance`), squared-norm decompositions (`one_heavy`, `two_heavy`, `light_margin`), and positivity of both mixed first-order coefficients (`one_heavy_margin`, `two_heavy_margin`). |
| Arbitrary degree $N + 3$, polygon bound, calibration, mass-ratio bound | This paper (Sections 2–5) | Complete analytic proofs for all $N \ge 4$, $p \in [1 - 2/N^2, 1)$, and bounded mass ratio $\rho$. |
| Question 3.3 (rectangle maximal-distance minimizers) | [RECTANGLE.md](RECTANGLE.md), [Rectangle.lean](Rectangle.lean) | Companion classification for the four vertices ($r \ge 0$) and the boundary / filled rectangle ($r \ge b$), with Lean checks for midpoint obstruction and segment ordering. |

### Reproducing the Exact Python Certificate

Run the standalone verifier (Python 3 standard library only):

```sh
python3 check.py
```

Verified output:

```text
Degree 11 in R^4: verified all 1024 subsets and 27 cardinality classes with exact power intervals.
```

---

## References

1. Sofia open-problem collection (§1, Question 1.2 and Theorem 1.3; §3, Question 3.3), [arXiv:2611.03403](https://arxiv.org/pdf/2611.03403).
2. Cherkashin, earlier Gilbert–Steiner branching paper, [arXiv:2507.13532](https://arxiv.org/abs/2507.13532).
3. Unsolved Science upstream pull request (this solution, merged 30 November 2026): [PR #1952](https://github.com/Okidoki9903/unsolved-science/pull/1952).
4. Prior Unsolved Science catalog contribution (`albertojrigail`): [PR #382](https://github.com/Okidoki9903/unsolved-science/pull/382).
5. Companion manuscript for Question 3.3: [RECTANGLE.md](RECTANGLE.md) and [Rectangle.lean](Rectangle.lean).
