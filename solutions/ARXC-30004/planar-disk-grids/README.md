# Sharp $2^{\Theta(n)}$ Integer Grids for Planar Disk-Intersection Graphs

## Abstract

We prove that the worst-case integer grid side length required to represent an $n$-vertex simple planar graph as the intersection graph of closed planar disks is **$2^{\Theta(n)}$**, and that the worst-case total bit length of an explicit binary listing of the integer centers is **$\Theta(n^2)$**.

For the **lower bound**, the edge-subdivided square-cylinder family $G_L$ (order $n = 12L - 4$, bipartite, planar, maximum degree $4$, and constant pathwidth) forces $\Omega(L)$ linearly many disjoint nested disk rings whose filled areas expand geometrically by at least $256/255$ per layer. Even when **integer centers** are paired with **arbitrary real radii**, this forces grid side length $2^{\Omega(n)}$ and $\Omega(n^2)$ total center bits; we also provide an explicit exponential integer model realizing every $G_L$ with strict edge overlaps.

For the **upper bound**, embedding any $n$-vertex simple planar graph $G$ as an induced subgraph of a guarded triangulation $T^+$ of order $O(n)$, applying a Koebe circle packing together with the Aharonov–Stephenson Ring Lemma ($R/r = 2^{O(n)}$), proving a uniform non-edge clearance of at least $2r/3$, and rounding on a square grid of spacing $h = r/1000$ produces a representation on a $2^{O(n)} \times 2^{O(n)}$ grid with **both integer centers and integer radii**. Simultaneously, the rounded disks enforce **strict overlap on every edge**, **no point common to three disks**, and **no center contained in another disk**, resolving the quantitative grid-size question in Therese Biedl's *Kissing Circle Representation* problem (CCCG 2002) and supplying explicit sufficient precision for both strengthened forms of weak circle representation in Günter Rote's Dagstuhl question.

This solution is **merged** upstream on Unsolved Science ([PR #2919](https://github.com/Okidoki9903/unsolved-science/pull/2919), merged 30 November 2026). Full technical details of the upper bound, approximation tolerance, and algorithmic computation appear in [UPPER.md](UPPER.md).

---

## 1. Introduction, Prior Work, and Main Theorems

A **disk-intersection representation** of a simple graph $G = (V, E)$ assigns to each vertex $v \in V$ a closed Euclidean disk $D_v = B(c_v, r_v) \subset \mathbb{R}^2$ such that $D_u \cap D_v \ne \varnothing$ if and only if $uv \in E$. By the Koebe–Andreev–Thurston circle packing theorem, every simple planar graph admits a kissing-circle (interior-disjoint tangency) representation over $\mathbb{R}$.

In her CCCG 2002 problem *Kissing Circle Representation* [1], Therese Biedl asked whether planar graphs can be represented using integer coordinates (and how large an integer grid is required). For general (not necessarily planar) disk graphs, McDiarmid and Müller [2] established the qualitative existence of rational/integer realizations (and exponential coordinate bounds in the general class), and the Unsolved Science catalog already credits `unbowedgod`'s formalization of qualitative rational realizability [3]. Separately, Günter Rote's Dagstuhl problem [4] asks for explicit precision bounds for two strengthened forms of weak circle representation (strict overlaps without triple intersections, and without one disk containing another's center).

| Aspect | Prior status | This work ([PR #2919](https://github.com/Okidoki9903/unsolved-science/pull/2919)) |
| --- | --- | --- |
| Qualitative rational / integer realizability | Proved for general disk graphs (McDiarmid–Müller [2]); formalized in catalog (`unbowedgod` [3]). | Quantitative sharp bounds specifically for the **planar** subclass. |
| Worst-case planar grid side length | Open in Biedl's CCCG 2002 problem [1]. | **Sharp $2^{\Theta(n)}$** (Theorems 1 and 2). |
| Explicit binary center listing | — | **Sharp $\Theta(n^2)$** total bits. |
| Geometric strength of lower bound | — | Holds for **integer centers + arbitrary real radii**, bipartite planar graphs, $\Delta \le 4$, bounded pathwidth. |
| Geometric strength of upper bound & Dagstuhl variants | Rote's Dagstuhl question (§5.4) [4]. | **Integer centers + integer radii**, strict overlap on edges, **no triple points**, **no center in another disk**; $O(n)$-bit precision suffices. |

**Theorem 1 (Exponential Lower Bound on Bipartite Planar Graphs).** *For every integer $L \ge 3$, let $G_L$ be the $(12L - 4)$-vertex simple bipartite planar graph of maximum degree $4$ and constant pathwidth obtained by subdividing every edge of the square cylinder $H_L = C_4 \mathbin{\square} P_L$ once. In every closed-disk intersection representation of $G_L$ with integer centers (and arbitrary real radii), the coordinate grid has side length $2^{\Omega(L)} = 2^{\Omega(n)}$, and the explicit binary encoding of all integer centers requires $\Omega(L^2) = \Omega(n^2)$ bits. Padding with isolated vertices extends this lower bound to every sufficiently large $n$.*

**Theorem 2 (Matching Upper Bound and Dagstuhl Precision).** *Every $n$-vertex simple planar graph $G$ admits a closed-disk intersection representation with **integer centers** and **integer radii** of magnitude $2^{O(n)}$ (hence $O(n^2)$ total bits in an explicit binary listing) such that:*
1. *every edge $uv \in E(G)$ is realized by a strict overlap ($|c_u - c_v| < r_u + r_v$),*
2. *every non-edge $uv \notin E(G)$ is strictly disjoint ($|c_u - c_v| > r_u + r_v$),*
3. *no point in $\mathbb{R}^2$ belongs to three disks, and*
4. *no disk contains the center of another disk ($|c_u - c_v| > \max(r_u, r_v)$).*

*Moreover, approximating the Koebe circle packing of a guarded triangulation $T^+$ of order $O(n)$ to absolute Euclidean/radius accuracy $r/1000$ (where $r$ is the minimum radius in $T$) suffices to round to such an integer representation; combined with Dong, Lee, and Quanrud [6], this yields an expected $\widetilde{O}(n^2)$-operation randomized algorithm in their arithmetic model.*

---

## 2. Lower Bound: Nested Rings in the Subdivided Cylinder $G_L$

Fix $L \ge 3$ and form the Cartesian product $H_L = C_4 \mathbin{\square} P_L$, consisting of $L$ layers of $4$-cycles ($4L$ vertices) with corresponding vertices connected between consecutive layers ($4L + 4(L - 1) = 8L - 4$ edges). Subdivide every edge of $H_L$ once to obtain $G_L$. Then $|V(G_L)| = 12L - 4$ and $|E(G_L)| = 16L - 8$. The graph $G_L$ is planar, bipartite (partitioned into original vertices of $H_L$ and subdivision vertices), and has maximum degree $4$. Keeping two successive layers of $H_L$ together with their $8$ horizontal subdivision vertices and the $4$ intervening spoke subdivision vertices in each bag yields a path decomposition of bag size at most $20$ (pathwidth at most $19$, independent of $L$).

### Lemma 1 (Extracted Plane Embedding of $H_L$)

*Every closed-disk intersection representation of $G_L$ induces a plane embedding of $H_L$ in which each original vertex lies at the center of its disk and each original edge lies inside the union of its two endpoint disks and its subdivision disk.*

**Proof.** Because $G_L$ is bipartite, the disks representing original vertices of $H_L$ are pairwise disjoint, and the disks representing subdivision vertices (edges of $H_L$) are pairwise disjoint. Every vertex of $G_L$ has at least two mutually nonadjacent neighbors, so its disk must intersect two disjoint compact sets and therefore has strictly positive radius.

For each original edge $e = uv$ of $H_L$ with subdivision disk $D_e$, select contact points $p_{e,u} \in D_e \cap D_u$ and $p_{e,v} \in D_e \cap D_v$. By convexity of $D_e$, the line segment $p_{e,u}p_{e,v}$ lies entirely in $D_e$. Clip this segment to the closed subsegment $[q_{e,u}, q_{e,v}]$ running from its last point in $D_u$ to its first subsequent point in $D_v$. Its open interior $(q_{e,u}, q_{e,v})$ is disjoint from $D_u$, $D_v$, and every other original vertex disk (since $D_e$ meets no other original vertex disk). Because distinct edge disks are pairwise disjoint, the clipped segments for distinct edges are pairwise disjoint, and the boundary contact points $q_{e,u} \in \partial D_u$ for edges incident to $u$ are distinct. Joining each $q_{e,u}$ to the center $c_u$ of $D_u$ by a straight radius inside $D_u$ produces arcs that meet only at $c_u$ and never cross other disks or segments, yielding a plane embedding of $H_L$. $\square$

### Lemma 2 (Separation and Geometric Area Growth Across Nested Rings)

*For each layer $i \in \{0, \dots, L - 1\}$, let $S_i$ be the union of the $4$ original vertex disks and $4$ horizontal edge disks in layer $i$, let $F_i$ be the union of $S_i$ and all bounded connected components of $\mathbb{R}^2 \setminus S_i$, let $A_i := |F_i|$ be the planar area of $F_i$, and let $R_i$ be the maximum radius among the $8$ disks in $S_i$. Then there is a chain of at least $m + 1$ layers with $m \ge \lfloor (L - 1)/2 \rfloor$, re-indexed from innermost to outermost as $j = 0, 1, \dots, m$, satisfying*

$$\pi R_j^2 \le |S_j| \le A_j \le 256\pi R_j^2, \qquad A_j \ge \left(\frac{256}{255}\right)^j A_0 \qquad (0 \le j \le m).$$

**Proof.** Each $S_i$ is compact, connected, and contains the embedded Jordan curve $J_i$ of the $i$-th $4$-cycle from Lemma 1; moreover, $S_0, \dots, S_{L - 1}$ are pairwise disjoint because $G_L$ has no edges between non-spoke vertices of distinct layers.

For any internal layer $1 \le i \le L - 2$, label the four vertices of $J_i$ cyclically $a, b, c, d$. In the plane embedding of $H_L$, there is a path from $a$ to $c$ routed through layer $i - 1$ and a path from $b$ to $d$ routed through layer $i + 1$ whose open interiors are disjoint from $J_i$ and from each other. Two disjoint arcs in the same component of $S^2 \setminus J_i$ cannot connect alternating boundary pairs $\{a, c\}$ and $\{b, d\}$ on $J_i$; therefore the two paths lie in opposite complementary regions of $J_i$. Because the subgraphs on layers $< i$ and $> i$ are each connected and disjoint from $J_i$, the two entire ends of $H_L$ lie on opposite sides of $J_i$.

Choose the middle layer $i_0 = \lfloor L/2 \rfloor$. Whichever of the two ends of $H_L \setminus \text{layer } i_0$ lies in the bounded component $\operatorname{int}(J_{i_0})$ contains $m \ge \min(i_0, L - 1 - i_0) = \lfloor (L - 1)/2 \rfloor$ layers. Proceeding layer by layer from $i_0$ into that bounded end, at each internal layer $k$ the outer neighbor lies in $\operatorname{ext}(J_k)$ (being connected to $\operatorname{ext}(J_{i_0})$ away from $J_k$), forcing the next layer to lie strictly inside $\operatorname{int}(J_k)$. Because each $S_k$ is connected, contains $J_k$, and is disjoint from all other $S_{k'}$, it lies entirely in the same complementary region of every other $J_{k'}$ as its own curve $J_k$.

Re-index these $m + 1$ nested layers from innermost ($j = 0$) to outermost ($j = m$). For every $0 \le j < m$, we claim that $F_j \subset F_{j + 1}$ and $F_j \cap S_{j + 1} = \varnothing$. Indeed, $S_j \subset \operatorname{int}(J_{j + 1})$, so the connected unbounded set $\operatorname{ext}(J_{j + 1}) \cup J_{j + 1}$ avoids $S_j$ and thus lies in the unbounded component $U_j$ of $\mathbb{R}^2 \setminus S_j$. Since $S_{j + 1}$ is connected, intersects $J_{j + 1}$, and avoids $S_j$, we have $S_{j + 1} \subset U_j$, giving $F_j \cap S_{j + 1} = \varnothing$. Simultaneously, $\operatorname{ext}(J_{j + 1}) \subset U_j$ implies $F_j \subset \overline{\operatorname{int}(J_{j + 1})} \subset F_{j + 1}$ (every point of $\operatorname{int}(J_{j + 1})$ is separated from $\infty$ by $J_{j + 1} \subset S_{j + 1}$). Consequently,

$$A_j + |S_{j + 1}| \le A_{j + 1}.$$

Since $S_j$ contains a disk of radius $R_j$, we have $|S_j| \ge \pi R_j^2$. Conversely, any two points of $S_j$ are connected by a chain of at most $8$ intersecting disks of diameter at most $2 R_j$, so $\operatorname{diam}(S_j) \le 16 R_j$. Fixing any $p \in S_j$, the closed disk $B(p, 16 R_j)$ contains $S_j$ and hence contains $F_j$ (as $\mathbb{R}^2 \setminus B(p, 16 R_j)$ is connected, unbounded, and disjoint from $S_j$). Thus

$$\pi R_j^2 \le |S_j| \le A_j \le \pi(16 R_j)^2 = 256\pi R_j^2 \le 256 |S_j|.$$

Combining $A_j + |S_{j + 1}| \le A_{j + 1}$ with $A_{j + 1} \le 256 |S_{j + 1}|$ gives $256 A_j \le 255 A_{j + 1}$ (formalized as `area_step` in [DiskBounds.lean](DiskBounds.lean)). Iterating from $j = 0$ outward (formalized as `nested_area`) yields $A_j \ge (256/255)^j A_0$. $\square$

### Proof of Theorem 1

Assume now that every disk center lies in $\mathbb{Z}^2$ (while radii may be arbitrary positive reals). In the innermost ring $S_0$, two disjoint disks have distinct integer centers, hence center distance at least $1$. Thus $\operatorname{diam}(S_0) \ge 1$. Combined with $\operatorname{diam}(S_0) \le 16 R_0$, this yields $R_0 \ge 1/16$ and $A_0 \ge \pi R_0^2 \ge \pi / 256$. By Lemma 2, for every $0 \le j \le m$,

$$256\pi R_j^2 \ge A_j \ge \left(\frac{256}{255}\right)^j \frac{\pi}{256} \implies R_j \ge \frac{1}{256}\left(\frac{256}{255}\right)^{j / 2}.$$

In each ring $S_j$, let $D$ be a disk of maximum radius $R_j$ with center $(x_1, y_1)$. Every vertex of the $8$-cycle in layer $j$ has $5$ nonneighbors in the same ring; choose one such disjoint disk $D' \subset S_j$ with center $(x_2, y_2)$. Because $D \cap D' = \varnothing$, their center distance exceeds $R_j$, so $\max(|x_1 - x_2|, |y_1 - y_2|) > R_j / \sqrt{2}$. In **every** translated integer coordinate system,

$$\max(|x_1|, |x_2|, |y_1|, |y_2|) > \frac{R_j}{2\sqrt{2}} \ge \frac{1}{512\sqrt{2}}\left(\frac{256}{255}\right)^{j / 2}.$$

At the outermost nested ring $j = m \ge \lfloor (L - 1)/2 \rfloor$, this forces grid side length $2^{\Omega(L)} = 2^{\Omega(n)}$ ($\Omega(n)$ bits for a single coordinate). Because the rings $S_0, \dots, S_m$ are pairwise vertex-disjoint, summing the binary bit lengths $\Omega(j)$ over one extreme coordinate per ring for $j = \lfloor m/2 \rfloor, \dots, m$ yields $\Omega(m^2) = \Omega(L^2) = \Omega(n^2)$ total center bits. Adding isolated vertices on adjacent unused grid points pads $G_L$ to every sufficiently large order $n$. $\square$

### Explicit Exponential Integer Realization of $G_L$

Every $G_L$ ($L \ge 1$) is explicitly realized with integer centers, integer radii, strict edge overlaps, and no center inside another disk as follows. Let $e_0 = (1, 0)$, $e_1 = (0, 1)$, $e_2 = (-1, 0)$, $e_3 = (0, -1)$ (indices modulo $4$). For layer $i \in \{0, \dots, L - 1\}$, set the layer scale $u_i := 10^{L - 1 - i}$ and place:

| Vertex type | Index range | Center | Radius |
| --- | --- | --- | --- |
| Corner $(v, i, j)$ | $0 \le i < L,\; 0 \le j < 4$ | $200 u_i e_j$ | $100 u_i$ |
| Horizontal side $(h, i, j)$ | $0 \le i < L,\; 0 \le j < 4$ | $100 u_i (e_j + e_{j + 1})$ | $42 u_i$ |
| Spoke $(s, i, j)$ | $0 \le i < L - 1,\; 0 \le j < 4$ | $65 u_i e_j$ | $36 u_i$ |

In the $\ell^\infty$ norm, every disk of layer $i$ lies outside the open square $(-29 u_i, 29 u_i)^2$ (since $65 - 36 = 29$) and inside the closed square $[-300 u_i, 300 u_i]^2$ (since $200 + 100 = 300$). For any two layers with $|i - i'| \ge 2$, the scale ratio is at least $100$ and $300 / 100 = 3 < 29$, so all non-adjacent layers are strictly disjoint. All pairs within the same layer (scale $1$) and between consecutive layers (scale $10$) reduce to two finite $12 \times 12$ templates verified exhaustively in [DiskBounds.lean](DiskBounds.lean) (`cylinder_templates`) and independently across $L = 1, \dots, 12$ in [check.py](check.py).

---

## 3. Matching Upper Bound and Dagstuhl Precision Theorem

We now synthesize the universal upper bound and precision analysis proved in full detail in [UPPER.md](UPPER.md).

### Step 1: Induced Guarded Triangulation and Koebe Radius Ratio

Given an $n$-vertex simple planar graph $G$, pad with isolated vertices to at least $4$ vertices and add edges in a plane embedding to form a simple triangulation $T_0$. For each added edge $e = uv \in E(T_0) \setminus E(G)$, subdivide $e$ with a new vertex $w_e$ and connect $w_e$ to the two opposite vertices of its two incident triangular faces (distinct in any simple triangulation on $\ge 4$ vertices). This preserves simplicity and triangulation without adding any edge between vertices of $G$, yielding a triangulation $T$ of order $|V(T)| = O(n)$ containing $G$ as an **induced** subgraph.

Surround the outer triangular face of $T$ by an extra guard triangle and triangulate the intervening annulus to obtain a simple triangulation $T^+$ with $|V(T^+)| = |V(T)| + 3 = O(n)$. Realize $T^+$ by a Koebe circle packing whose outer face is the guard triangle. Then every disk of $T$ is surrounded by a closed univalent flower of tangent neighbors in $T^+$.

Let $r$ and $R$ be the minimum and maximum radii among the disks of $T$. By the Ring Lemma of Aharonov and Stephenson (Theorem 11 of [5]), there exists a universal constant $K > 1$ such that if a disk of degree $d$ is surrounded by a closed univalent flower, every neighboring petal has radius at least $K^{-d}$ times the central disk's radius. Multiplying this inequality along a simple path in $T$ from a maximum-radius disk to a minimum-radius disk visits each vertex at most once, so the sum of full degrees along the path is at most $\sum_{v \in V(T^+)} \deg_{T^+}(v) < 6|V(T^+)|$. Hence

$$\frac{R}{r} \le K^{6|V(T^+)|} = 2^{O(n)}.$$

### Step 2: Uniform Non-Edge Clearance

#### Lemma 3 (Contact Shielding and Non-Edge Separation)

*In the Koebe packing of $T$, every pair of nonadjacent vertices $u, v \in V(T)$ has disk clearance at least $2r/3$, i.e., $|c_u - c_v| \ge r_u + r_v + 2r/3$.*

**Proof.** First consider two interior-disjoint tangent disks of radii $a, b \ge r$ touching at $P = (0, 0)$, with centers $(-a, 0)$ and $(b, 0)$, and a third interior-disjoint disk $D_3$ of radius $s \ge r$ centered at $X = (x, y)$. If $x \ge 0$, interior-disjointness from the right disk gives $|X - (b, 0)|^2 \ge (b + s)^2$, so

$$|X|^2 = |X - (b, 0)|^2 + 2bx - b^2 \ge s^2 + 2b(s + x) \ge s^2 + 2rs.$$

The case $x \le 0$ is symmetric. Since $(s + 2r/3)^2 \le s^2 + 2rs$ for $s \ge r > 0$ (`contact_gap` in [DiskBounds.lean](DiskBounds.lean)), we get $|X| \ge s + 2r/3$, so $\operatorname{dist}(P, D_3) \ge 2r/3$. Consequently, any point $Y$ on the segment joining the two tangent centers at distance $t = |Y - P|$ from $P$ lies at depth $t$ inside one of the two disks, so $\operatorname{dist}(Y, D_3) \ge \max(t,\, 2r/3 - t) \ge r/3$ (`shield_segment`).

Now take any nonadjacent pair $u, v \in V(T)$ and draw the straight segment $c_u c_v$ inside the convex triangular outer boundary of the center triangulation of $T$. If $c_u c_v$ passes through a third center $c_w$, collinearity and interior-disjointness yield clearance at least $2 r_w \ge 2r > 2r/3$. Otherwise, $c_u c_v$ exits a triangle incident to $c_u$ across its opposite edge $c_p c_q$ ($p, q \notin \{u, v\}$) at an interior point $Y$. Applying segment shielding at $Y$ to $D_u$ and $D_v$ yields $\operatorname{dist}(Y, D_u) \ge r/3$ and $\operatorname{dist}(Y, D_v) \ge r/3$, giving clearance at least $2r/3$ along the chord $c_u c_v$. $\square$

### Step 3: Integer Rounding and Both Dagstuhl Variants

Fix a square grid of spacing $h := r/1000$, round each center of $T$ to a nearest grid point, add $r/32$ to each radius, and round each resulting radius to a nearest multiple of $h$. (More generally, as shown in [UPPER.md](UPPER.md), starting from any numerical approximation with Euclidean center error and radius error at most $r/1000$ and rounding on a grid of spacing at most $\hat{r}/1000$, where $\hat{r}$ is the observed minimum radius, preserves all margins below.) In every case, every center moves by less than $r/100$, and every radius increases by a net amount in $[r/50, r/20]$.

1. **Strict edge overlap:** For each tangent pair $uv \in E(T)$ ($|c_u - c_v| = r_u + r_v$), the rounded center distance is at most $r_u + r_v + 2(r/100) < r_u + r_v + 2(r/50) \le r'_u + r'_v$ (`rounding_margins`).
2. **Strict non-edge separation:** For each non-edge $uv \notin E(T)$ ($|c_u - c_v| \ge r_u + r_v + 2r/3$), the rounded center distance is at least $r_u + r_v + 2r/3 - 2(r/100) > r_u + r_v + 2(r/20) \ge r'_u + r'_v$ (`rounding_margins`).
3. **No center in another disk:** For every distinct pair $u, v$, original center distance is at least $r_u + r_v$, so the rounded distance satisfies $d' \ge r_u + r_v - r/50 > r_u + r/20 \ge r'_u$ since $r_v \ge r$.
4. **No triple intersections:** Any point $q$ lying in three rounded disks lies in the three corresponding original disks expanded by $\delta := r/10$ (since $r/100 + r/20 < r/10$). Among the three rays from $q$ to their original centers, two form an angle at most $120^\circ$ (a zero-length ray pairs trivially with the same bound). If those two disks have original radii $a, b \ge r$, the law of cosines yields

$$|c_1 - c_2|^2 \le (a + \delta)^2 + (b + \delta)^2 + (a + \delta)(b + \delta) < (a + b)^2,$$

since $(a + b)^2 - \big[(a + \delta)^2 + (b + \delta)^2 + (a + \delta)(b + \delta)\big] = ab - 3\delta(a + b) - 3\delta^2 \ge \frac{37}{100} r^2 > 0$ (`no_triple_slack` in [DiskBounds.lean](DiskBounds.lean)). This contradicts interior-disjointness ($|c_1 - c_2| \ge a + b$).

Dividing all coordinates and radii by $h$, discarding the auxiliary disks of $T \setminus G$, and translating the minimum coordinates to $0$ yields an integer-center, integer-radius realization of $G$. Because $T$ is connected, any two centers lie within $2|V(T)|R$, so all integer coordinates and radii have magnitude $O(|V(T)| R / h) = O(n R / r) = 2^{O(n)}$ ($O(n)$ bits per vertex, $O(n^2)$ bits total).

### Step 4: Numerical Computation Scope

As detailed in [UPPER.md](UPPER.md), applying Theorem 1.4 and Corollary 2.10 of Dong, Lee, and Quanrud [6] to $T^+$ (with outer dual radius normalized to $1$ and primal-dual ratio $U$ satisfying $\log U = O(m \log m)$ on the linear-size augmented input) approximates all centers and radii to absolute accuracy $r/1000$ in expected $\widetilde{O}(n^2)$ arithmetic operations in their randomized arithmetic model, followed by $O(n)$ rounding and translation operations. We emphasize that this algorithmic bound uses their randomized numerical solver and arithmetic model; neither the lower bound nor this upper bound addresses compressed descriptions or establishes a bit-operation complexity bound for the numerical solver itself.

---

## 4. Verification, Scope, and Reproducibility

| Component | Artifact | Verification Scope |
| --- | --- | --- |
| Explicit integer realizations of $G_1, \dots, G_{12}$ | [check.py](check.py) | Exact Python integer arithmetic checking all pairs of disks across $L = 1, \dots, 12$ ($42{,}708$ unordered pairs), confirming exact graph incidence, strict overlap on every edge, no tangencies, and no center inside another disk. |
| Core inequalities & finite incidence templates | [DiskBounds.lean](DiskBounds.lean) | Lean 4 / Mathlib proofs of `contact_gap`, `shield_segment`, `rounding_margins`, `no_triple_slack`, `area_step`, `nested_area`, and `cylinder_templates` (exhaustive $12 \times 12$ same-layer and adjacent-layer incidence check). |
| Topological nesting, bit counting, Koebe/Ring Lemma, precision & solver analysis | This paper & [UPPER.md](UPPER.md) | Complete analytic proofs for all $L \ge 3$ and all $n$-vertex simple planar graphs $G$. |

### Reproducing the Exact Python Certificate

Run the standalone verifier (Python 3 standard library only):

```sh
python3 check.py
```

Verified output:

```text
42,708 unordered disk pairs checked exactly over 12 cylinders
```

---

## References

1. Therese Biedl, *Kissing Circle Representation* (CCCG 2002), [arXiv:cs/0212050](https://arxiv.org/abs/cs/0212050).
2. McDiarmid and Müller, general disk graphs, [arXiv:1111.2931](https://arxiv.org/abs/1111.2931).
3. `unbowedgod`, qualitative rational disk realization in the Unsolved Science catalog: [unbowedgod-rational-disk-realization.json](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXC-30004/unbowedgod-rational-disk-realization.json).
4. Günter Rote, Dagstuhl question on weak circle representation, Dagstuhl Reports **15**(9) (§5.4), [PDF](https://drops.dagstuhl.de/storage/04dagstuhl-reports/volume15/issue09/25372/DagRep.15.9.21/DagRep.15.9.21.pdf#page=15).
5. Aharonov and Stephenson, Ring Lemma and sharp exponential ring constants (§6, Theorem 11), [Math-Net.Ru aa782](https://www.mathnet.ru/eng/aa782).
6. Dong, Lee, and Quanrud, circle packing and plane triangulations (Theorem 1.4, Corollary 2.10, §§2.3, 3.7), [arXiv:1911.00612](https://arxiv.org/abs/1911.00612).
7. Unsolved Science upstream pull request (this solution, merged 30 November 2026): [PR #2919](https://github.com/Okidoki9903/unsolved-science/pull/2919).
8. Companion upper-bound manuscript: [UPPER.md](UPPER.md).
