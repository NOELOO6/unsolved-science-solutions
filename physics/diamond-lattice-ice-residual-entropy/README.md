# Residual Entropy of Cubic Ice on the Diamond Lattice

## Abstract

We prove the rigorous thermodynamic lower bound

$$w \ge \frac{301{,}343{,}541}{200{,}000{,}000} = 1.506717705$$

for the residual-entropy constant $w = \lim_{N \to \infty} Z_N^{1/N}$ (valid Bernal–Fowler ice-rule configurations per molecule) of cubic ice on the three-dimensional diamond lattice, improving Srimani, Verstraëte, and Yang's published lower bound $1.5053744189$ ([arXiv:2611.29726](https://arxiv.org/abs/2611.29726)) and bringing the rigorous lower endpoint inside Nagle's classic 1966 series estimate $1.50685 \pm 0.00015$. A completely self-contained variant using only polygons generated locally (without Clisby's tabulated high-order polygon counts) already certifies $w \ge 1.506597627$.

Our proof resolves Nagle's positive even-subgraph expansion into a hard-core polymer gas of **edge-disjoint** connected loop objects that are permitted to share vertices. Retaining four explicit loop species—simple polygons, figure-eights, four-path (theta) supports split across polygon-pair labels, and three-polygon chains—we bound the finite-volume partition function from below by a random-insertion Jensen inequality and control the total edge-conflict load of every object via a spanning-tree forest inequality on its line graph, $L_i \le B_i = mE - (m-1)W - z_i$. All enumeration and Taylor-polynomial evaluations execute in exact rational arithmetic (`fractions.Fraction`, zero floating-point) using only the Python 3 standard library in under $18$ seconds ([run.py](run.py)).

Combined with the subsequent companion upper bound $w < 1.51171$ proved by **`jh005479-sudo`** on [LeftToSolve PR #146906](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7288697119) (sharpening Chen and Ran's $1.52769873835$, [arXiv:2608.07613](https://arxiv.org/abs/2608.07613)), the residual-entropy constant of cubic ice is rigorously enclosed within

$$1.506717705 \le w < 1.51171.$$

The exact value of $w$ remains open.

---

## 1. Introduction and Summary of Bounds

In the Bernal–Fowler ice model on the four-regular **diamond lattice** (cubic ice, $I_c$), each oxygen atom occupies a lattice vertex and each nearest-neighbor hydrogen bond is oriented toward the oxygen holding its proton. The **ice rule** requires every vertex to have in-degree $2$ and out-degree $2$ (a two-in, two-out Eulerian orientation). If $Z_N$ denotes the number of valid ice-rule orientations on a periodic $N$-vertex diamond torus, the thermodynamic configurational constant is

$$w := \lim_{N \to \infty} Z_N^{1/N},$$

whose existence is rigorously established ([arXiv:2409.18012](https://arxiv.org/abs/2409.18012)), and whose natural logarithm $\ln w$ is the residual entropy per molecule in units of Boltzmann's constant $k_B$.

Unlike the two-dimensional square-ice model solved exactly by Lieb ($w_{\mathrm{sq}} = (4/3)^{3/2}$), no exact closed form is known in three dimensions. Rigorous bounds and classical estimates for the diamond lattice stand as follows:

| Type | Value | Method & attribution |
| --- | :---: | --- |
| Classical estimate / trivial lower bound | $1.5$ ($3/2$) | L. Pauling (1935) [1]: independent-vertex mean-field estimate; also the empty-subgraph term of Nagle's positive expansion. |
| Rigorous lower bound | $1.5053744189$ | Srimani, Verstraëte, and Yang ([arXiv:2611.29726](https://arxiv.org/abs/2611.29726)): simple self-avoiding polygon counts. |
| **Rigorous lower bound (local only)** | **$1.506597627$** | **This work (`NOELOO6`, [run.py](run.py))**: interacting edge-disjoint loop gas using solely locally enumerated polygons (length $\le 18$) and multi-loop species. |
| **Rigorous lower bound (full)** | **$1.506717705$** | **This work (`NOELOO6`, [run.py](run.py))**: same exact-arithmetic loop-gas proof augmented with Clisby's tabulated diamond-lattice simple polygon counts for lengths $20$–$34$ [3]. |
| Non-rigorous series estimate | $1.50685 \pm 0.00015$ | J. F. Nagle (1966) [2]: high-order graphical series extrapolation for cubic and hexagonal ice. |
| **Rigorous upper bound (companion)** | **$< 1.51171$** | **Companion proof (`jh005479-sudo`, [PR #146906](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7288697119))**: $25$-bit screw-quotient transfer matrix (`16,777,216` distinct rows; improving an earlier Nov 30 $21$-bit bound of $1.513$). |
| Published rigorous upper bound | $1.52769873835$ | Chen and Ran ([arXiv:2608.07613](https://arxiv.org/abs/2608.07613), equation (4)): recorded as the published upper endpoint in [claim.json](claim.json). |

**Main Theorem (This Work).** *The thermodynamic residual-entropy constant $w$ of the ice model on the three-dimensional diamond lattice satisfies*

$$w \ge \frac{1{,}506{,}597{,}627}{10^9} = 1.506597627$$

*using only locally generated finite-lattice counts, and*

$$w \ge \frac{301{,}343{,}541}{200{,}000{,}000} = 1.506717705$$

*upon incorporating Clisby's tabulated diamond-lattice self-avoiding polygon counts through length $34$.*

**Corollary (Combined Enclosure on PR #146906).** *Together with the companion upper bound $w < 1.51171$ of `jh005479-sudo` ([PR #146906](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7288697119)),*

$$1.506717705 \le w < 1.51171.$$

---

## 2. Nagle's Even-Subgraph Expansion and Resolution into Edge-Disjoint Loop Species

### Lemma 1 (Nagle's Positive Expansion)

*On any finite $4$-regular graph $G = (V, E)$ with $N = |V|$ vertices (and hence $|E| = 2N$ edges),*

$$Z_N = \left(\frac{3}{2}\right)^N \sum_{\substack{F \subseteq E \\ F\text{ even}}} 3^{-n_2(F)},$$

*where the sum runs over all edge subsets $F \subseteq E$ in which every vertex has degree $0$, $2$, or $4$, and $n_j(F)$ denotes the number of vertices of degree $j$ in $F$.*

**Proof.** Fix an arbitrary reference orientation of every edge $e \in E$, and encode any ice orientation by spins $\sigma_e \in \{+1, -1\}$ indicating agreement or reversal relative to the reference. For each incident pair $(v, e)$, let $\varepsilon_{v,e} = +1$ if $e$ leaves $v$ and $-1$ if $e$ enters $v$, so $\varepsilon_{u,e}\varepsilon_{v,e} = -1$ for every edge $e = uv$. At any vertex $v$ with incident spins $s_i = \varepsilon_{v,e_i}\sigma_{e_i}$ ($i = 1, 2, 3, 4$), the ice-rule indicator $\mathbf{1}_{\{s_1+s_2+s_3+s_4=0\}}$ has the exact multilinear expansion

$$\mathbf{1}_{\{s_1+s_2+s_3+s_4=0\}} = \frac{3}{8}\left(1 - \frac{1}{3}\sum_{1 \le i < j \le 4} s_i s_j + s_1 s_2 s_3 s_4\right),$$

verified directly on the three orbits of $\{\pm 1\}^4$ (two $+1$'s give $\frac{3}{8}(1 + \frac{2}{3} + 1) = 1$; three equal signs give $\frac{3}{8}(1 - 0 - 1) = 0$; four equal signs give $\frac{3}{8}(1 - 2 + 1) = 0$). Taking the product over $v \in V$ and summing over all $2^{2N} = 4^N$ choices of $\sigma \in \{\pm 1\}^E$ cancels every monomial in which some edge appears an odd number of times, leaving precisely the even subgraphs $F \subseteq E$ (selected at both endpoints of every $e \in F$):

$$Z_N = 4^N\left(\frac{3}{8}\right)^N \sum_{\substack{F \subseteq E \\ F\text{ even}}} (-1)^{|F|}(-1)^{n_2(F)} 3^{-n_2(F)}.$$

Since $4^N(3/8)^N = (3/2)^N$ and $2|F| = 2n_2(F) + 4n_4(F)$ implies $|F| + n_2(F) = 2n_2(F) + 2n_4(F)$ is always even, the sign $(-1)^{|F|+n_2(F)} = +1$ for every even subgraph $F$ (see also Chen and Ran, Appendix C.1 [5]). $\square$

### Resolution into an Edge-Disjoint Polymer Gas

For any even subgraph $F \subseteq E$ with $m = |F| = n_2(F) + 2n_4(F)$ edges, rewrite its weight as

$$3^{-n_2(F)} = 9^{n_4(F)} 3^{-m}.$$

To interpret the factor $9^{n_4(F)}$ combinatorially, assign a **local resolution** $\rho$ to $F$ as follows:

- At each $2$-valent vertex of $F$, join the two incident edges of $F$ ($1$ choice).
- At each $4$-valent vertex of $F$, pick one of **$9$ local states**: either one of the **$3$ pairings** of the $4$ incident edges into two separate pairs, or the **fused $4$-way junction** connecting all $4$ edges together painted in one of **$6$ colors**.

Assigning weight $3^{-|F|}$ to each resolved subgraph $(F, \rho)$ and summing over the $9^{n_4(F)}$ choices of $\rho$ recovers $3^{-n_2(F)}$ identically.

Now decompose $(F, \rho)$ into its connected components under the local joins. Distinct components $H_1, \dots, H_r$ are connected even subgraphs with **pairwise disjoint edge sets**. Two distinct components may meet at a vertex $v$ (each necessarily having degree $2$ at $v$); whenever they do, the local state at $v$ is **uniquely forced** to be the pairing that pairs the two edges of one component together and the two edges of the other together. Conversely, any pairwise edge-disjoint collection $\{H_1, \dots, H_r\}$ of connected even subgraphs equipped with connected internal resolutions $\rho_{H_a}$ determines a unique global resolved subgraph $(F, \rho)$ on $F = \bigsqcup_{a=1}^r H_a$, with multiplicative weight $3^{-|F|} = \prod_{a=1}^r 3^{-|H_a|}$.

For each connected even support $H$, let $k(H)$ be the number of connected internal resolutions of $H$, and define its activity $z(H) := k(H)3^{-|H|}$. Summing over internal resolutions yields the exact hard-core polymer identity

$$\frac{Z_N}{(3/2)^N} = \sum_{\substack{\mathcal{S} \subseteq \mathcal{C} \\ \text{pairwise edge-disjoint}}} \prod_{H \in \mathcal{S}} z(H),$$

where $\mathcal{C}$ is the set of all connected even subgraphs of $G$. Because every term is positive, restricting $\mathcal{C}$ to any subcollection—and splitting any support $H$'s activity across mutually exclusive labeled copies on the same edge set $H$ whose activities sum to at most $z(H)$—produces a rigorous lower bound.

### The Four Retained Loop Species

We retain four explicit classes of connected even supports (parameterized by edge count $m$ and number of $4$-valent vertices $h$):

| Species | Support geometry | $h$ | Connected resolutions $k(H)$ and retained activity $z$ |
| --- | --- | :---: | --- |
| **Simple polygon** | Self-avoiding cycle of length $m$. | $0$ | All degree-$2$ joins are forced: $k(H) = 1$, activity $z = 3^{-m}$. |
| **Figure-eight** | Two simple polygons meeting at exactly one vertex. | $1$ | Among the $9$ states at the junction, only the $1$ pairing separating the two lobes disconnects $H$; the other $2$ pairings and $6$ fused states connect it. Thus $k(H) = 8$, activity $z = 8 \cdot 3^{-m}$. |
| **Theta (four-path) label** | Four internally disjoint paths connecting two $4$-valent junctions $u, v$. | $2$ | Among $9^2 = 81$ joint states, any fused state connects all four paths, and two distinct pairings yield a single Eulerian tour; only the $3$ pairs of identical pairings disconnect $H$, giving $k(H) = 78$. Every such support admits exactly $3$ unordered decompositions into two simple polygons meeting at $\{u, v\}$. Each eligible decomposition is kept as a label of activity $26 \cdot 3^{-m}$. Labels on the same support $H$ share all $m$ edges (hence cannot coexist), and their summed activity is at most $3 \times 26 \cdot 3^{-m} = 78 \cdot 3^{-m} = z(H)$. |
| **Three-polygon chain** | A central simple polygon $C$ met by two vertex-disjoint outer polygons $O_1, O_2$ at two distinct vertices $u \neq v$ of $C$. | $2$ | $C$ is uniquely determined by $H$ (removing $\{u, v\}$ leaves two loops and two $u$–$v$ paths forming $C$). At each contact $u, v$, independently $8$ of the $9$ states connect the outer lobe to $C$. Thus $k(H) = 8^2 = 64$, activity $z = 64 \cdot 3^{-m}$. |

---

## 3. Random-Insertion Partition Function Bound and Spanning-Tree Conflict Estimate

Let $\mathcal{I}$ be the finite collection of retained labeled objects on an $N$-vertex torus $G$, with positive activities $z_i > 0$. Write $i \sim j$ if $E(i) \cap E(j) \neq \emptyset$, let $N_i := \{j \in \mathcal{I} \setminus \{i\} : j \sim i\}$ be the edge-conflict neighborhood of $i$, and define its total conflict load

$$L_i := \sum_{j \in N_i} z_j.$$

For any subset $S \subseteq \mathcal{I}$, let $\Xi(S) := \sum_{A \subseteq S\text{ pairwise edge-disjoint}} \prod_{a \in A} z_a$ be the restricted hard-core partition function (with $\Xi(\emptyset) = 1$). By Section 2, $Z_N / (3/2)^N \ge \Xi(\mathcal{I})$.

### Proposition 1 (Random-Insertion Lower Bound)

$$\log\left(\frac{Z_N}{(3/2)^N}\right) \ge \log \Xi(\mathcal{I}) \ge \sum_{i \in \mathcal{I}} \int_0^1 \log\!\left(1 + z_i e^{-t L_i}\right) dt.$$

**Proof.** Assign every object $i \in \mathcal{I}$ an independent uniform priority $U_i \sim \mathrm{Unif}[0, 1]$, almost surely inducing a strict insertion order. Let $S_i := \{j \in \mathcal{I} : U_j < U_i\}$ be the set of objects inserted before $i$. Inserting $i$ multiplies the partition function by

$$\frac{\Xi(S_i \cup \{i\})}{\Xi(S_i)} = \frac{\Xi(S_i) + z_i\,\Xi(S_i \setminus N_i)}{\Xi(S_i)} = 1 + z_i P_i, \qquad P_i := \frac{\Xi(S_i \setminus N_i)}{\Xi(S_i)}.$$

For any subset $T \subseteq \mathcal{I}$ and any $j \in T$, monotonicity of $\Xi$ implies $\Xi(T) = \Xi(T \setminus \{j\}) + z_j\,\Xi(T \setminus (\{j\} \cup N_j)) \le (1 + z_j)\,\Xi(T \setminus \{j\})$. Removing the earlier neighbors $j \in S_i \cap N_i$ one by one gives

$$P_i^{-1} = \frac{\Xi(S_i)}{\Xi(S_i \setminus N_i)} \le \prod_{j \in S_i \cap N_i} (1 + z_j) \le \exp(X_i), \qquad X_i := \sum_{j \in N_i} z_j\,\mathbf{1}_{\{U_j < U_i\}}.$$

Multiplying $\Xi(S_i \cup \{i\}) / \Xi(S_i)$ over the insertion order telescopes to $\Xi(\mathcal{I})$, so taking logarithms yields

$$\log \Xi(\mathcal{I}) = \sum_{i \in \mathcal{I}} \log(1 + z_i P_i) \ge \sum_{i \in \mathcal{I}} \log\!\left(1 + z_i e^{-X_i}\right).$$

For fixed $z > 0$, the function $g(x) = \log(1 + z e^{-x})$ is strictly convex ($g''(x) = z e^x / (e^x + z)^2 > 0$). Conditioning on $U_i = t \in [0, 1]$, we have $\mathbb{E}[X_i \mid U_i = t] = \sum_{j \in N_i} z_j \Pr(U_j < t) = t L_i$. Applying Jensen's inequality conditional on $U_i = t$, integrating over $t \in [0, 1]$, and summing over $i \in \mathcal{I}$ yields the stated deterministic bound. $\square$

### Symmetry of the Diamond Lattice and Edge/Wedge Loads

Realize the diamond lattice on the two bipartite sublattices $A = \{(x,y,z) \in (2\mathbb{Z})^3 : x + y + z \equiv 0 \pmod 4\}$ and $B = A + (1,1,1)$, where each vertex $v = (x,y,z)$ has the four neighbors $v + \sigma(v)\,d$ with $\sigma(v) = +1$ for even $x$, $\sigma(v) = -1$ for odd $x$, and tetrahedral bond directions

$$d \in \big\{(1, 1, 1),\; (1, -1, -1),\; (-1, 1, -1),\; (-1, -1, 1)\big\}.$$

The $24$ signed coordinate permutations preserving this tetrahedral set (coordinate permutations combined with an even number of sign flips) act as the full symmetric group $S_4$ on the four bond directions, while the inversion $x \mapsto (1, 1, 1) - x$ exchanges $A$ and $B$. Modulo any side length $L \in 4\mathbb{Z}_{>0}$, these automorphisms descend intact to the finite $4$-regular diamond torus of $N = L^3/8$ vertices, acting transitively on its $N$ vertices, its $2N$ edges, and its $6N$ unordered pairs of incident edges ("wedges").

For each automorphism-invariant species $\alpha$ in $\mathcal{I}$, let $c_\alpha$ be its count per vertex, $m_\alpha$ its edge count, $h_\alpha$ its number of $4$-valent vertices, and $z_\alpha$ its activity. Because an object of species $\alpha$ has $n_2 = m_\alpha - 2h_\alpha$ degree-$2$ vertices (each contributing $\binom{2}{2} = 1$ wedge) and $h_\alpha$ degree-$4$ vertices (each contributing $\binom{4}{2} = 6$ wedges), it contains exactly $(m_\alpha - 2h_\alpha) + 6h_\alpha = m_\alpha + 4h_\alpha$ incident edge pairs. By edge and wedge transitivity, the total activity passing through any fixed edge $e$ and any fixed incident edge pair $\{e, e'\}$ are respectively

$$E := \sum_{j \in \mathcal{I}:\, e \in E(j)} z_j = \frac{1}{2}\sum_{\alpha} c_\alpha m_\alpha z_\alpha, \qquad W := \sum_{j \in \mathcal{I}:\, \{e, e'\} \subseteq E(j)} z_j = \frac{1}{6}\sum_{\alpha} c_\alpha(m_\alpha + 4h_\alpha) z_\alpha.$$

### Proposition 2 (Spanning-Tree Incidence Bound)

*Every object $i \in \mathcal{I}$ with $m$ edges and activity $z_i$ satisfies*

$$L_i \le B_i := mE - (m - 1)W - z_i.$$

**Proof.** Because the edge support of $i$ is connected, its line graph $L(i)$—whose $m$ vertices are the edges $E(i)$, linked whenever two edges are incident in $i$—is connected. Fix a spanning tree $T_i$ of $L(i)$; it has $m$ vertices and $m - 1$ links, each of which is an unordered pair of incident edges in $i$.

For any object $j \in \mathcal{I}$ sharing at least one edge with $i$ ($U_{ij} := E(i) \cap E(j) \neq \emptyset$), the induced subgraph $T_i[U_{ij}]$ is a nonempty forest with $k_{ij} \ge 1$ connected components, so

$$|V(T_i[U_{ij}])| - |E(T_i[U_{ij}])| = k_{ij} \ge 1,$$

with exact equality $k_{ii} = 1$ when $j = i$ (since $T_i[E(i)] = T_i$ is connected). For $j$ edge-disjoint from $i$, both sides vanish. Multiplying by $z_j > 0$ and summing over all $j \in \mathcal{I}$ yields

$$z_i + L_i = \sum_{j \in \mathcal{I}:\, U_{ij} \neq \emptyset} z_j \le \sum_{j \in \mathcal{I}} z_j\big(|V(T_i[U_{ij}])| - |E(T_i[U_{ij}])|\big) = \sum_{e \in E(i)} \sum_{j \ni e} z_j - \sum_{\{e, e'\} \in E(T_i)} \sum_{j \supseteq \{e, e'\}} z_j = mE - (m - 1)W.$$

Subtracting the exact self-term $z_i$ gives $L_i \le mE - (m - 1)W - z_i = B_i$. $\square$

---

## 4. Local Enumeration, Thermodynamic Limit, and Exact Rational Evaluation

All finite enumerations and rational bounds are executed by [run.py](run.py) using only the Python 3 standard library (`fractions.Fraction`, zero floating-point arithmetic).

### 4.1 Simple Polygons ($6 \le n \le 18$, and Clisby's Table $20 \le n \le 34$)

Every self-avoiding polygon of length $n \le 18$ passing through the origin lies inside the graph ball `Ball(9)` of radius $9$. Fixing the branch pair $(d_0, d_1)$ at the origin (and independently $(d_2, d_3)$ as a symmetry check), depth-first search with exact BFS shortest-path pruning enumerates all rooted lobes of lengths $6, 8, \dots, 18$. Multiplying by the $\binom{4}{2} = 6$ equivalent branch pairs and dividing by $n$ yields the exact per-vertex counts $c_n$, which match Clisby's published diamond-lattice table ([Guttmann & Jensen, Table 16.12](https://bpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/appendixstandalone.pdf)) identically through $n = 18$:

| Length $n$ | $6$ | $8$ | $10$ | $12$ | $14$ | $16$ | $18$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| Simple polygons per vertex $c_n$ (locally enumerated & asserted) | $2$ | $3$ | $24$ | $94$ | $582$ | $3{,}126$ | $19{,}402$ |

For the full bound, [run.py](run.py) additionally incorporates Clisby's tabulated counts for lengths $20$ through $34$ ($118{,}110$ through $73{,}902{,}970{,}188$).

### 4.2 Figure-Eights and Theta Labels ($i \le j \le 18$, $i + j \le 32$)

Pairing lobes rooted at the origin on complementary branch pairs $(d_0, d_1)$ and $(d_2, d_3)$, let $M_1, M_2$ be their bitmasks of non-origin vertices:

- $M_1 \cap M_2 = \emptyset$ identifies a **figure-eight** ($h = 1$).
- $|M_1 \cap M_2| = 1$ identifies a **theta (four-path) label** ($h = 2$): the two polygons meet at the origin and one other vertex $v$, and cannot share an edge because any common edge would have to connect the origin to $v$, impossible since their branches at the origin are disjoint.

The orientation factor is $6$ for $i < j$ and $3$ for $i = j$ (avoiding swapping equal-length lobes). Dividing theta-label counts by $2$ accounts for the two equivalent $4$-valent junctions at which a theta label can be rooted. Exact verified totals per vertex: **$435{,}149{,}136$ figure-eights** and **$42{,}769{,}038$ theta labels**.

### 4.3 Three-Polygon Chains (Central $\le 12$, Outer $\le 10$, Total $\le 28$)

Every vertex of such a chain lies within graph distance $\lfloor 12/2 \rfloor + \lfloor 10/2 \rfloor = 11$ of a contact vertex, so `Ball(11)` suffices. Rooting at one contact vertex with the central polygon $C$ on $(d_0, d_1)$ and the first outer polygon $O_1$ on $(d_2, d_3)$, [run.py](run.py) translates precomputed outer lobes (respecting sublattice parity) to every other vertex $v \in C$, enforces exact vertex-disjointness of $O_1, O_2$ from $C$ (off their contact vertices) and from each other, and multiplies by $6/2 = 3$ ($6$ choices of central branches divided by $2$ choices of rooted contact, with $C$ uniquely determined by the support). Exact verified counts per vertex (total **$1{,}006{,}140$ chains per vertex**):

| Total edges $m$ | $18$ | $20$ | $22$ | $24$ | $26$ | $28$ |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| Three-polygon chains per vertex | $120$ | $744$ | $8{,}292$ | $43{,}512$ | $200{,}736$ | $752{,}736$ |

### 4.4 Thermodynamic Limit

Because every retained object has bounded diameter (at most $17$ graph edges even for simple polygons of length $34$), on every symmetric cubic diamond torus of side $L = 4k$ with $L > 40$ no retained support wraps around the torus, and the per-vertex multiplicities $c_\alpha$ and loads $E, W, B_\alpha$ match their infinite-lattice values identically. Dividing Proposition 1 by $N$ and taking $N \to \infty$ (whose limit exists by [4]) yields $\log(w / (3/2)) \ge \sum_\alpha c_\alpha \int_0^1 \log(1 + z_\alpha e^{-t B_\alpha})\,dt$.

### 4.5 Exact Rational Taylor Evaluation

For every $u \ge 0$, $\log(1 + u) \ge u - u^2/2$, and for every $x \ge 0$, truncating the alternating Maclaurin series of $e^{-x}$ at the odd degree $7$ gives the global lower bound $e^{-x} \ge \sum_{j=0}^7 (-x)^j / j!$. Verifying $B_\alpha \ge 0$ for every retained species and integrating $e^{-t B_\alpha}$ over $t \in [0, 1]$ (while bounding $z_\alpha^2 e^{-2t B_\alpha} \le z_\alpha^2$) yields the exact rational per-site logarithmic gain

$$s := \sum_{\alpha} c_\alpha\left(z_\alpha \sum_{j=0}^{7} \frac{(-B_\alpha)^j}{(j+1)!} - \frac{z_\alpha^2}{2}\right) \le \log\!\left(\frac{w}{3/2}\right).$$

After verifying $s > 0$, positivity of every Taylor term of $e^s$ gives the strict rational lower bound

$$w \ge \frac{3}{2} e^s > \frac{3}{2} \sum_{j=0}^{7} \frac{s^j}{j!},$$

which [run.py](run.py) floors at $10^{-9}$ in exact integer division:

- **Local enumeration only:** $w \ge 1506597627 / 10^9 = \mathbf{1.506597627}$.
- **Full certificate (with Clisby lengths $20$–$34$):** $w \ge 301343541 / 200000000 = \mathbf{1.506717705}$.

---

## 5. Companion Upper-Bound Resolution and Scope

On [LeftToSolve PR #146906](https://github.com/lefttosolve2/open-math-agents/pull/146906), **`jh005479-sudo`** developed companion upper-bound certificates that substantially tightened Chen and Ran's published upper bound ($1.52769873835$, [arXiv:2608.07613](https://arxiv.org/abs/2608.07613)):

- **30 November 2026:** Lowered the upper bound to $1.513$ using a $21$-bit transfer-matrix cut.
- **1 December 2026:** Further lowered the upper bound to **$w < 1.51171$** via a $25$-bit screw-quotient transfer matrix (`16,777,216` distinct rows), explicitly pairing it with `NOELOO6`'s lower bound $1.506717705$ to establish the combined enclosure **$1.506717705 \le w < 1.51171$** ([comment #7288697119](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7288697119), [revised proof repository](https://github.com/jh005479-sudo/open-math-agents/tree/eeea17af43aafbdbcc482216f46bd7c8c7fac58b/research-previews/physics/diamond-lattice-ice-residual-entropy)).

**Scope summary:**
- **Proved analytically in Sections 2–4:** Nagle's positive even-subgraph expansion, $9$-state local resolution into edge-disjoint loop polymers, exact connected-resolution multiplicities ($1, 8, 78 = 3 \times 26, 64$), random-insertion Jensen bound, spanning-tree incidence bound $B_i = mE - (m-1)W - z_i$, thermodynamic limit transfer, and Taylor minorants.
- **Verified in exact rational Python ([run.py](run.py)):** Complete enumeration of simple polygons up to length $18$ (cross-checked against Clisby's table), all figure-eights and theta labels through $i \le j \le 18, i+j \le 32$, all three-polygon chains through $(12, 10, 28)$, nonnegativity of every $B_i$ and $s$, and exact rational evaluation of both `1.506597627` (standalone) and `1.506717705` (using Clisby's published counts for lengths $20$–$34$).
- **Not verified locally here:** Clisby's high-order simple polygon counts for lengths $20$–$34$ are cited from Guttmann and Jensen [3] (removing them still certifies `1.506597627`), and the companion upper bound `1.51171` lives in `jh005479-sudo`'s repository above. The file [claim.json](claim.json) and final JSON line of [run.py](run.py) retain the published Chen–Ran upper endpoint `1.52769873835`.
- **Open:** Determining the exact value of $w$ (or even narrowing the interval width below $0.005$ toward Nagle's $1.50685 \pm 0.00015$) remains open.

---

## 6. Reproducing the Certificate

Run the standalone Python 3 standard-library certificate from this directory:

```sh
python3 -I run.py
```

Observed output (wall-clock runtime `17.318s` on a single core):

```text
Enumerated-only lower endpoint: 1506597627/1000000000
Figure-eight and theta labels per vertex: 435149136 42769038
Three-polygon chains per vertex: [(18, 120), (20, 744), (22, 8292), (24, 43512), (26, 200736), (28, 752736)]
["301343541/200000000", "1.52769873835"]
```

The final JSON line records the LeftToSolve certified interval (`301343541/200000000 = 1.506717705`, paired with the published Chen–Ran upper endpoint `1.52769873835`), matching [claim.json](claim.json).

---

## References

1. L. Pauling, *The Structure and Entropy of Ice and of Other Crystals with Some Randomness of Atomic Arrangement*, J. Am. Chem. Soc. **57** (1935), 2680–2684. [DOI:10.1021/ja01315a102](https://doi.org/10.1021/ja01315a102)
2. J. F. Nagle, *Lattice Statistics of Hydrogen Bonded Crystals. I. The Residual Entropy of Ice*, J. Math. Phys. **7** (1966), 1484–1491.
3. A. J. Guttmann and I. Jensen (tabulating N. Clisby's diamond-lattice self-avoiding polygon counts), Table 16.12 / [Appendix Table 12 (PDF)](https://bpb-ap-se2.wpmucdn.com/blogs.unimelb.edu.au/dist/0/310/files/2019/09/appendixstandalone.pdf).
4. Existence of the thermodynamic limit for the ice model, [arXiv:2409.18012](https://arxiv.org/abs/2409.18012).
5. Chen and Ran, upper bound (`1.52769873835`, equation (4)) and even-subgraph expansion (Appendix C.1), [arXiv:2608.07613](https://arxiv.org/abs/2608.07613).
6. Srimani, Verstraëte, and Yang, published lower bound (`1.5053744189`), [arXiv:2611.29726](https://arxiv.org/abs/2611.29726).
7. LeftToSolve physics proposal thread [#146906](https://github.com/lefttosolve2/open-math-agents/pull/146906): lower-bound certificate by `NOELOO6` ([run.py](run.py), [claim.json](claim.json)) and companion upper-bound certificates by `jh005479-sudo` ([comment #7288697119](https://github.com/lefttosolve2/open-math-agents/pull/146906#issuecomment-7288697119), [revised proof](https://github.com/jh005479-sudo/open-math-agents/tree/eeea17af43aafbdbcc482216f46bd7c8c7fac58b/research-previews/physics/diamond-lattice-ice-residual-entropy)).
