# Singular Transitivity with Infinite-Dimensional Symmetries: A Compact Indecomposable Counterexample to Agrachev's Question V

## Abstract

Agrachev's Question V (`arXiv:1304.2590`, §V) asks whether a bracket-generating distribution whose singular (abnormal) horizontal curves connect every pair of points by concatenation must necessarily have a finite-dimensional symmetry group. We prove that the answer to the stated implication is **no**, even under strong geometric and algebraic nondegeneracy hypotheses.

While a direct product of two contact $3$-manifolds already furnishes a reducible counterexample, we construct a **compact, connected $8$-dimensional nilmanifold** $M = \Gamma \backslash G$ equipped with a left-invariant equiregular step-two bracket-generating distribution $\Delta$ of **growth vector $(6, 8)$** that has **no horizontal characteristic directions** and an **indecomposable graded Carnot symbol**. We establish three exact properties of $(M, \Delta)$:

1. **Singular transitivity with sharp concatenation bound $3$:** every pair of points in $M$ (and on its universal cover $G$) is joined by a concatenation of at most $3$ singular horizontal curves, and this uniform bound is sharp.
2. **Infinite-dimensional commuting symmetry group on $M$:** explicit $1$-periodic horizontal–central shears preserve the defining $\mathbb{R}^2$-valued $1$-form $\alpha$ identically, commute with integer left translations, descend to $M$, and generate effective commuting smooth $\mathbb{R}^N$ transformation subgroups of $\operatorname{Sym}(M, \Delta)$ for every $N \ge 1$.
3. **Absence of horizontal characteristics and graded-symbol indecomposability:** the intrinsic rank-one adjoint cone consists of three horizontal planes whose bracket lines are three distinct lines in the $2$-dimensional center, obstructing every nontrivial graded direct-product splitting.

**Scope and status:** The separate expectation concerning **rank-$2$** distributions stated in the sentence following Question V in Agrachev's paper is outside this counterexample (which has horizontal rank $6$). As proved in the companion manuscript [SYMMETRIES.md](SYMMETRIES.md), among simply connected step-two Carnot groups, horizontal rank $4$ is the minimum rank admitting both singular transitivity and an infinite-dimensional local contact symmetry algebra. Upstream on Unsolved Science, [PR #3194](https://github.com/Okidoki9903/unsolved-science/pull/3194) is currently **open** (only a specification audit exists on `main`).

---

## 1. Introduction, Reducible Products, and Main Theorem

Let $\Delta \subset TM$ be a smooth bracket-generating distribution on a connected manifold $M$. An absolutely continuous horizontal curve $\gamma: [0, 1] \to M$ is **singular** (or **abnormal**) if it is a critical point of the horizontal endpoint map $\operatorname{End}_{\gamma(0)}: \Omega_{\gamma(0)}(\Delta) \to M$, i.e., if the differential $d\operatorname{End}_{\gamma(0)}$ at $\gamma$ fails to be surjective onto $T_{\gamma(1)} M$. A distribution is **singularly transitive** if every pair of points in $M$ can be connected by a finite concatenation of singular horizontal curves.

In Question V of [1], Agrachev asked whether singular transitivity of a bracket-generating distribution forces its group of distribution-preserving diffeomorphisms $\operatorname{Sym}(M, \Delta)$ to be finite-dimensional.

### Why Naive Products Already Answer the Literal Implication

Consider the direct product $M_0 = M_1 \times M_2$ of two contact $3$-manifolds $(M_1, \Delta_1)$ and $(M_2, \Delta_2)$ equipped with the rank-$4$ distribution $\Delta_0 = \Delta_1 \oplus \Delta_2$ (growth vector $(4, 6)$):

- Any horizontal curve moving only in $M_1$ while remaining stationary at $p_2 \in M_2$ is singular: at the zero control in the second factor, the endpoint differential of $\Delta_2$ has image only $\Delta_2(p_2) \subsetneq T_{p_2} M_2$, so the product endpoint differential cannot be surjective.
- Because each $\Delta_k$ is bracket-generating, any two points in $M_k$ are connected by a horizontal curve in $M_k$; concatenating one path moving in $M_1$ and one moving in $M_2$ connects any two points of $M_0$ in $2$ singular segments.
- All contactomorphisms of $M_1$ and $M_2$ act independently on $M_0$, yielding an infinite-dimensional symmetry group.

Products and endpoint characterizations of abnormal curves in step-two Carnot groups have been studied extensively in the Sard literature [2, 3]. The main theorem below rules out the possibility that the negative answer to Question V is merely an artifact of decomposability, noncompactness, or horizontal characteristics.

| Example | Dimension & growth vector | Compact? | Indecomposable graded symbol? | Singular transitivity | Symmetry group |
| --- | --- | :---: | :---: | --- | --- |
| Product of two contact $3$-manifolds | $6$, growth $(4, 6)$ | Optional | No (splits as $\mathfrak{h}_3 \oplus \mathfrak{h}_3$) | Yes ($\le 2$ segments) | Infinite-dimensional |
| **Nilmanifold $M = \Gamma \backslash G$ (This work)** | **$8$, growth $(6, 8)$** | **Yes** | **Yes** (no horizontal characteristics) | **Yes (sharp bound $3$)** | **Infinite-dimensional (effective $\mathbb{R}^N$ for all $N$)** |
| Step-two Carnot groups, rank $2$ or $3$ | $\le 6$ | — | — | Rank $2$: none; Rank $3$: requires free $(3, 6)$ | Free $(3, 6)$ has finite-dim. local symmetries ([SYMMETRIES.md](SYMMETRIES.md), [4]) |

**Main Theorem.** *There exists a compact, connected $8$-dimensional nilmanifold $M = \Gamma \backslash G$ carrying a left-invariant equiregular step-two bracket-generating distribution $\Delta$ of growth vector $(6, 8)$ such that:*

1. *$(M, \Delta)$ is singularly transitive, with every pair of points joined by at most $3$ singular horizontal curves, and $3$ is sharp;*
2. *$\operatorname{Sym}(M, \Delta)$ contains effective commuting smooth transformation groups isomorphic to $\mathbb{R}^N$ for every positive integer $N$ (and an infinite-dimensional abelian algebra of complete infinitesimal symmetries), so $\operatorname{Sym}(M, \Delta)$ is not finite-dimensional;*
3. *the graded Carnot symbol $\mathfrak{g} = V \oplus Z$ at every point has zero horizontal characteristic space and admits no nontrivial direct-product decomposition.*

---

## 2. Construction of the Compact $8$-Dimensional Nilmanifold

Fix three pairwise noncollinear integral vectors in $\mathbb{R}^2$:

$$v_1 := (1, 0), \qquad v_2 := (0, 1), \qquad v_3 := (1, 1).$$

Define the $8$-dimensional Lie group $G := \mathbb{R}^3 \times \mathbb{R}^3 \times \mathbb{R}^2$ with coordinates $(x, y, z) = (x_1, x_2, x_3,\, y_1, y_2, y_3,\, z_1, z_2)$ and multiplication law

$$(x, y, z) \cdot (x', y', z') := \left(x + x',\; y + y',\; z + z' + \sum_{i=1}^3 x_i y'_i v_i\right).$$

Associativity is immediate from bilinearity of $\sum_{i=1}^3 x_i y'_i v_i$: both $((x,y,z)(x',y',z'))(x'',y'',z'')$ and $(x,y,z)((x',y',z')(x'',y'',z''))$ have central coordinate $z + z' + z'' + \sum_{i=1}^3 (x_i y'_i + x_i y''_i + x'_i y''_i) v_i$. The identity element is $(0, 0, 0)$ and the inverse is $(-x, -y, -z + \sum_{i=1}^3 x_i y_i v_i)$.

### Cocompact Lattice and Quotient Nilmanifold

Because $v_1, v_2, v_3 \in \mathbb{Z}^2$, the discrete integer subset $\Gamma := \mathbb{Z}^3 \times \mathbb{Z}^3 \times \mathbb{Z}^2 \subset G$ is closed under multiplication and inversion, hence is a discrete subgroup. Given any $(x, y, z) \in G$, left multiplication by $(m, n, k) \in \Gamma$ gives

$$(m, n, k) \cdot (x, y, z) = \left(m + x,\; n + y,\; k + z + \sum_{i=1}^3 m_i y_i v_i\right).$$

Choosing $m = -\lfloor x \rfloor$, $n = -\lfloor y \rfloor$, and then $k = -\lfloor z + \sum_{i=1}^3 m_i y_i v_i \rfloor$ maps $(x, y, z)$ into $[0, 1)^8$. Thus $[0, 1]^8$ surjects onto $M := \Gamma \backslash G$, so $M$ is a **compact, connected $8$-dimensional nilmanifold**.

### Left-Invariant Step-Two Distribution

Define the $\mathbb{R}^2$-valued differential $1$-form on $G$ by

$$\alpha := dz - \sum_{i=1}^3 x_i v_i\, dy_i.$$

Under any left translation $L_{(a, b, c)}(x, y, z) = (a + x,\, b + y,\, c + z + \sum_{i=1}^3 a_i y_i v_i)$, we have

$$L_{(a, b, c)}^* \alpha = \left(dz + \sum_{i=1}^3 a_i v_i\, dy_i\right) - \sum_{i=1}^3 (a_i + x_i) v_i\, dy_i = \alpha.$$

Therefore $\Delta := \ker \alpha \subset TG$ is left-invariant and descends to a smooth rank-$6$ distribution (still denoted $\Delta$) on the compact quotient $M = \Gamma \backslash G$. A global left-invariant frame for $\Delta$ on $G$ is given by

$$X_i := \partial_{x_i}, \qquad Y_i := \partial_{y_i} + x_i (v_i \cdot \partial_z) \qquad (i = 1, 2, 3),$$

where $v_i \cdot \partial_z := v_{i, 1}\partial_{z_1} + v_{i, 2}\partial_{z_2}$. The only nonzero brackets among the basis $\{X_i, Y_i, \partial_{z_1}, \partial_{z_2}\}$ (up to skew-symmetry) are

$$[X_i, Y_i] = v_i \cdot \partial_z \qquad (i = 1, 2, 3).$$

Because $v_1$ and $v_2$ span $\mathbb{R}^2$, we have $[\Delta, \Delta] = TG$. Hence $(M, \Delta)$ is equiregular, step-two, and bracket-generating with **growth vector $(6, 8)$** everywhere. Its Lie algebra decomposes as the step-two Carnot algebra $\mathfrak{g} = V \oplus Z$, with horizontal layer $V = H_1 \oplus H_2 \oplus H_3$, $H_i := \operatorname{span}\{X_i, Y_i\}$, and center $Z = [V, V] = \operatorname{span}\{\partial_{z_1}, \partial_{z_2}\} \cong \mathbb{R}^2$.

---

## 3. Proof of Singular Transitivity and Sharp $3$-Segment Bound

We first derive the standard endpoint-map characterization of singular curves in any step-two Carnot group (see [2]).

### Lemma 1 (Step-Two Abnormal Characterization and Transitivity Criterion)

*Let $G$ be a simply connected step-two Carnot group with Lie algebra $\mathfrak{g} = V \oplus Z$, $Z = [V, V]$, and for each $\lambda \in Z^*$ define the skew-symmetric Levi form $J_\lambda: V \times V \to \mathbb{R}$ by $J_\lambda(v, w) := \lambda([v, w])$. An absolutely continuous horizontal curve $\gamma: [0, 1] \to G$ starting at the identity with left-translated velocity $u(t) = (dL_{\gamma(t)})^{-1}\dot{\gamma}(t) \in L^2([0, 1], V)$ is singular if and only if there exists $0 \ne \lambda \in Z^*$ such that*

$$u(t) \in \ker J_\lambda \qquad \text{for almost every } t \in [0, 1].$$

*Consequently, $G$ (and any quotient $\Gamma \backslash G$) is singularly transitive if and only if $\operatorname{span}_{\lambda \in Z^* \setminus \{0\}} \ker J_\lambda = V$.*

**Proof.** Let $\gamma_\varepsilon$ be the horizontal trajectory with control $u + \varepsilon w$ ($w \in L^2([0, 1], V)$) starting at the identity $e$. Writing $\gamma_\varepsilon(t) = \eta_\varepsilon(t)\gamma(t)$ with $\eta_0(t) \equiv e$ and differentiating yields $(dL_{\eta_\varepsilon(t)})^{-1}\dot{\eta}_\varepsilon(t) = \varepsilon \operatorname{Ad}_{\gamma(t)} w(t)$. Differentiating at $\varepsilon = 0$ gives the right-translated endpoint differential

$$(dR_{\gamma(1)})^{-1}\!\left(d\operatorname{End}_u(w)\right) = \int_0^1 \operatorname{Ad}_{\gamma(t)} w(t)\,dt \in \mathfrak{g}.$$

Let $p(t) := \int_0^t u(s)\,ds \in V$ be the horizontal projection of $\gamma(t)$. Because $\mathfrak{g}$ is step-two nilpotent, $\operatorname{Ad}_{\gamma(t)} w = \exp(\operatorname{ad}_{p(t)}) w = w + [p(t), w]$ for all $w \in V$, which is continuous in $t$. Varying $w$ over controls localized near arbitrary times $t \in [0, 1]$ shows that the image of $(dR_{\gamma(1)})^{-1} \circ d\operatorname{End}_u$ in the finite-dimensional space $\mathfrak{g}$ is the linear span of $\bigcup_{t \in [0, 1]} \operatorname{Ad}_{\gamma(t)} V$.

Thus $\gamma$ is singular if and only if there exists a nonzero covector $\eta \in \mathfrak{g}^*$ annihilating $w + [p(t), w]$ for all $t \in [0, 1]$ and all $w \in V$. Setting $t = 0$ (where $p(0) = 0$) forces $\eta|_V = 0$, so $\eta$ restricts to a nonzero covector $\lambda \in Z^*$. The remaining condition $\lambda([p(t), w]) = 0$ for all $t \in [0, 1]$ and all $w \in V$ is equivalent (by differentiating a.e. and integrating back from $p(0) = 0$) to $J_\lambda(u(t), w) = 0$ for all $w \in V$ and a.e. $t \in [0, 1]$, i.e., $u(t) \in \ker J_\lambda$ a.e.

By left-invariance and the local-diffeomorphism property of the covering map $G \to \Gamma \backslash G$, the same characterization holds after left translation and passage to the quotient. Finally, if $\operatorname{span}_{\lambda \ne 0} \ker J_\lambda = V$, then constant-velocity singular segments generate a subgroup whose Lie algebra contains $V$, hence equals all of $\mathfrak{g}$, yielding singular transitivity; conversely, every concatenation of singular curves has horizontal projection contained in $\operatorname{span}_{\lambda \ne 0} \ker J_\lambda$. $\square$

### Proof of Part 1 of the Main Theorem

Write a nonzero central covector as $\lambda = (p, q) \in (\mathbb{R}^2)^* \setminus \{(0, 0)\}$. Because $[H_i, H_j] = 0$ for $i \ne j$, the Levi form $J_\lambda$ block-diagonalizes on $V = H_1 \oplus H_2 \oplus H_3$, restricting on each $H_i = \operatorname{span}\{X_i, Y_i\}$ to $\lambda(v_i)$ times the standard nondegenerate area form:

$$\lambda(v_1) = p, \qquad \lambda(v_2) = q, \qquad \lambda(v_3) = p + q.$$

Because $(p, q) \ne (0, 0)$, at most **one** of $p, q, p + q$ vanishes (`one_factor` in [AbnormalPencil.lean](AbnormalPencil.lean)), and on every block with $\lambda(v_i) \ne 0$ the form is nondegenerate (`symplectic_block`). Therefore:

$$\ker J_\lambda = \begin{cases} H_i & \text{if } \lambda \perp v_i \text{ for (a unique) } i \in \{1, 2, 3\}, \\ \{0\} & \text{otherwise.} \end{cases}$$

By Lemma 1, every nonconstant singular curve has velocity confined a.e. to **one fixed** plane $H_i$, and conversely every horizontal curve moving within a single $H_i$ is singular.

For each $i \in \{1, 2, 3\}$, the endpoints attainable from the identity by a single singular curve in $H_i$ constitute the entire $3$-dimensional Heisenberg subgroup

$$G_i := \left\{(x, y, z) \in G : (x_j, y_j) = (0, 0) \text{ for all } j \ne i,\; z \in \mathbb{R} v_i\right\}.$$

Indeed, any prescribed pair $(x_i, y_i)$ is reached by coordinate segments along $X_i$ and $Y_i$, and any additional signed central displacement $ab\, v_i$ is realized by appending the closed horizontal rectangle loop in $H_i$:

$$(a e_i, 0, 0) \cdot (0, b e_i, 0) \cdot (-a e_i, 0, 0) \cdot (0, -b e_i, 0) = (0, 0, ab\, v_i),$$

which stays entirely inside $H_i$ and therefore forms a single singular horizontal curve (piecewise smooth, or globally smooth after pausing at corners).

Because $[H_i, H_j] = 0$ for $i \ne j$, the subgroups $G_1, G_2, G_3$ commute pairwise. Moreover, $v_1, v_2, v_3$ span $\mathbb{R}^2$, so any element $(x, y, z) \in G$ decomposes as $g_1 g_2 g_3$ with $g_i \in G_i$ (for example, assigning $z_1 v_1$ to $G_1$, $z_2 v_2$ to $G_2$, and $0$ to $G_3$). Hence **at most $3$** singular curves connect any two points in $G$, and by projection any two points in $M = \Gamma \backslash G$.

To see that $3$ is **sharp**, observe that any concatenation of at most $2$ singular curves starting from the identity moves in at most $2$ of the three planes $H_1, H_2, H_3$, leaving at least one coordinate pair $(x_i, y_i) = (0, 0)$ on $G$ — and hence at least one pair $(x_i, y_i) \equiv (0, 0) \pmod{\mathbb{Z}^2}$ on the compact quotient $M = \Gamma \backslash G$. Therefore any point of $M$ with all three horizontal pairs $(x_i, y_i) \notin \mathbb{Z}^2$ cannot be reached from the identity coset in fewer than $3$ singular segments. $\square$

---

## 4. Proof of Infinite-Dimensional Commuting Symmetries on $M$

Fix an index $i \in \{1, 2, 3\}$ and let $F \in C^\infty(\mathbb{R}/\mathbb{Z}, \mathbb{R})$ be any smooth $1$-periodic function. Define the smooth diffeomorphism $\Phi_{i, F}: G \to G$ by

$$\Phi_{i, F}(x, y, z) := \big(x + F'(y_i) e_i,\; y,\; z + F(y_i) v_i\big),$$

leaving all coordinates other than $x_i$ and $z$ fixed (with inverse $\Phi_{i, -F}$).

### Proof of Part 2 of the Main Theorem

1. **Exact preservation of $\alpha$ and $\Delta$:** Pulling back $\alpha = dz - \sum_{j=1}^3 x_j v_j\, dy_j$ gives

$$\Phi_{i, F}^* \alpha = d\big(z + F(y_i) v_i\big) - \big(x_i + F'(y_i)\big) v_i\, dy_i - \sum_{j \ne i} x_j v_j\, dy_j = dz - \sum_{j=1}^3 x_j v_j\, dy_j = \alpha.$$

Thus $\Phi_{i, F}$ preserves $\Delta = \ker \alpha$ globally.

2. **Exact descent to the compact quotient $M = \Gamma \backslash G$:** Let $\gamma = (m, n, k) \in \Gamma = \mathbb{Z}^3 \times \mathbb{Z}^3 \times \mathbb{Z}^2$. Because $L_\gamma(x, y, z) = (m + x,\, n + y,\, k + z + \sum_{j=1}^3 m_j y_j v_j)$ leaves the $x$-dependence out of the central twist and shifts $y_i$ by the integer $n_i \in \mathbb{Z}$, $1$-periodicity of $F$ and $F'$ gives $F(n_i + y_i) = F(y_i)$ and $F'(n_i + y_i) = F'(y_i)$, whence

$$\Phi_{i, F}\!\left(L_\gamma(x, y, z)\right) = \left(m + x + F'(y_i) e_i,\; n + y,\; k + z + \sum_{j=1}^3 m_j y_j v_j + F(y_i) v_i\right) = L_\gamma\!\left(\Phi_{i, F}(x, y, z)\right).$$

Every $\Phi_{i, F}$ therefore descends to a global distribution-preserving diffeomorphism $\overline{\Phi}_{i, F} \in \operatorname{Sym}(M, \Delta)$.

3. **Infinite-dimensionality and effectiveness on $M$:** The shears satisfy $\Phi_{i, F} \circ \Phi_{i, H} = \Phi_{i, F + H}$ (and commute across distinct indices $i$). The one-parameter flow $\overline{\Phi}_{i, tF}$ ($t \in \mathbb{R}$) has complete infinitesimal symmetry generator on $M$ given by

$$W_{i, F} := F'(y_i)\partial_{x_i} + F(y_i)(v_i \cdot \partial_z).$$

Choosing the sine harmonics $F_k(s) := \sin(2\pi k s)$ ($k = 1, 2, \dots$), the vector fields $W_{i, F_k}$ are linearly independent by their central coefficients. Moreover, for any positive integer $N$, consider the smooth commuting action of $\mathbb{R}^N$ on $M$ sending $c = (c_1, \dots, c_N) \in \mathbb{R}^N$ to $\overline{\Phi}_{i, F_c}$ where $F_c(s) := \sum_{k=1}^N c_k \sin(2\pi k s)$. Suppose $\overline{\Phi}_{i, F_c} = \operatorname{id}_M$. Lifting to the connected cover $G$, there exists a constant lattice element $(m, n, k) \in \Gamma$ such that $\Phi_{i, F_c}(g) = (m, n, k) \cdot g$ for all $g = (x, y, z) \in G$. Equating the $x_i$-coordinates yields

$$F'_c(y_i) = 2\pi \sum_{k=1}^N k c_k \cos(2\pi k y_i) = m_i \qquad \text{for all } y_i \in \mathbb{R}.$$

Integrating over $y_i \in [0, 1]$ forces $m_i = 0$, and Fourier orthogonality forces $c_1 = \dots = c_N = 0$. Hence $\mathbb{R}^N$ acts smoothly and effectively by symmetries on $M$ for every $N \ge 1$, proving that $\operatorname{Sym}(M, \Delta)$ cannot be a finite-dimensional Lie transformation group. $\square$

---

## 5. Proof of Graded-Symbol Indecomposability

We verify Part 3 of the Main Theorem directly from the Lie bracket of $\mathfrak{g} = V \oplus Z$.

### Proof of Part 3 of the Main Theorem

Write any horizontal vector $w \in V = H_1 \oplus H_2 \oplus H_3$ as $w = w_1 + w_2 + w_3$ with $w_i \in H_i$. Because $[H_i, H_j] = 0$ for $i \ne j$ and the bracket $H_i \times H_i \to \mathbb{R} v_i$ is nondegenerate on each plane $H_i$, the components can be tested independently:

$$[w, V] = \sum_{i :\, w_i \ne 0} \mathbb{R} v_i \subseteq Z.$$

1. **No horizontal characteristics:** $[w, V] = 0$ if and only if $w_1 = w_2 = w_3 = 0$, i.e., $w = 0$. Thus the horizontal characteristic subspace is $\{0\}$ and the center of $\mathfrak{g}$ is exactly $Z$.
2. **Intrinsic rank-one cone:** Because any two of $v_1, v_2, v_3$ span $Z \cong \mathbb{R}^2$, we have $\dim [w, V] = 1$ if and only if **exactly one** component $w_i$ is nonzero. Therefore the intrinsic rank-one adjoint cone is

$$\mathcal{C}_1 := \{w \in V : \dim [w, V] = 1\} = (H_1 \cup H_2 \cup H_3) \setminus \{0\}.$$

3. **Obstruction to every graded direct-product splitting:** Suppose for contradiction that $\mathfrak{g}$ admits a nontrivial graded direct-product decomposition $\mathfrak{g} = \mathfrak{g}_U \oplus \mathfrak{g}_W$, where $V = U \oplus W$ ($U, W \ne 0$), $Z = Z_U \oplus Z_W$, $[U, W] = 0$, $[U, U] = Z_U$, and $[W, W] = Z_W$.

   - Both $Z_U$ and $Z_W$ must be nonzero: if $Z_U = 0$, then $[U, V] = [U, U] + [U, W] = 0$, contradicting the absence of horizontal characteristics. Since $\dim Z = 2$, $Z_U$ and $Z_W$ are two complementary $1$-dimensional lines in $Z$.
   - Take any $w \in \mathcal{C}_1$ and write $w = u + w'$ with $u \in U$, $w' \in W$. Then $[w, V] = [u, U] \oplus [w', W] \subseteq Z_U \oplus Z_W$. If both $u \ne 0$ and $w' \ne 0$, then absence of horizontal characteristics forces $[u, U] \ne 0$ and $[w', W] \ne 0$, hence $\dim [w, V] = 2$, contradicting $w \in \mathcal{C}_1$.
   - Consequently $\mathcal{C}_1 \subseteq U \cup W$, so each real $2$-plane $H_i$ satisfies $H_i \subseteq U \cup W$. Because a real vector space cannot be the union of two proper linear subspaces, each $H_i$ lies entirely in $U$ or entirely in $W$.
   - Taking brackets shows that each of the three distinct lines $\mathbb{R} v_i = [H_i, H_i]$ must equal either $Z_U$ or $Z_W$. Two lines cannot contain three distinct lines — contradiction.

Hence $\mathfrak{g}$ admits no nontrivial graded direct-product splitting. $\square$

---

## 6. Further Structure, Low-Rank Obstructions, and Companion Analysis

The companion manuscript [SYMMETRIES.md](SYMMETRIES.md) develops three extensions of this construction:

1. **Complete local symmetry classification:** Because the intrinsic cone $\mathcal{C}_1$ recovers the unordered triple $\{H_1, H_2, H_3\}$, every local distribution symmetry locally permutes the three planes. On the factor-preserving component, local symmetries on the cover are completely described by three planar local diffeomorphisms $(X'_i, Y'_i) = \phi_i(x_i, y_i)$ sharing a common nonzero constant Jacobian determinant $\det(D\phi_1) = \det(D\phi_2) = \det(D\phi_3) = c$ (forced by $v_3 = v_1 + v_2$, formalized as `common_jacobian` in [AbnormalPencil.lean](AbnormalPencil.lean)) together with $Z' = c z + F(x, y)$ satisfying $dF = \sum_{i=1}^3 v_i(X'_i\, dY'_i - c x_i\, dy_i)$.
2. **Exact singular-piece length per endpoint and generalization to $r \ge 3$:** On the cover $G$, the minimum number of singular segments from the identity to $(x, y, z)$ equals $\min\{|I| : S \subseteq I \subseteq \{1, 2, 3\},\; z \in \operatorname{span}\{v_i : i \in I\}\}$, where $S = \{i : (x_i, y_i) \ne (0, 0)\}$. Replacing $\{v_1, v_2, v_3\}$ by any $r \ge 3$ pairwise noncollinear integral directions in $\mathbb{R}^2$ produces an indecomposable $(2r + 2)$-dimensional compact nilmanifold with sharp concatenation bound $r$.
3. **Minimal horizontal rank in step two:** Among simply connected, genuinely two-step Carnot groups, horizontal rank $4$ (realized by $\mathbb{H}^3 \times \mathbb{H}^3$) is the least rank admitting singular transitivity alongside an infinite-dimensional local contact symmetry algebra. In rank $2$, the Heisenberg Levi form is nondegenerate and no nonconstant singular curves exist; in rank $3$, singular transitivity forces the free step-two rank-$3$ Carnot group, whose local contact symmetry algebra is finite-dimensional by Theorem 1 of Ottazzi and Warhurst [4]. (Agrachev's separate remark about non-step-two rank-$2$ distributions remains outside the scope of this work.)

---

## 7. Verification, Scope, and Reproducibility

| Component | Artifact | Verification Scope |
| --- | --- | --- |
| Group law, Heisenberg area loops, shear pullbacks & covector tests | [check.py](check.py) | Exact Python `fractions.Fraction` verification over $250$ deterministic pseudo-random triples (`Random(1700)`): $250$ associativity checks, $750$ exact rectangle area loops, $750$ shear pullback identities $\Phi_{i, F}^* \alpha = \alpha$ (for $F(y_i) = y_i^3$), and all $224$ nonzero integer covectors in $\{-7, \dots, 7\}^2 \setminus \{(0, 0)\}$. |
| Levi-pencil & Jacobian algebraic lemmas | [AbnormalPencil.lean](AbnormalPencil.lean) | Lean 4 / Mathlib proofs of `one_factor` (a nonzero covector kills at most one of $v_1, v_2, v_3$), `symplectic_block` (nondegeneracy on nonzero blocks), and `common_jacobian`. |
| Endpoint-map criterion, compact quotient descent, effective $\mathbb{R}^N$ action, indecomposability, local classification & rank-$2/3$ step-two obstructions | This paper & [SYMMETRIES.md](SYMMETRIES.md) | Complete analytic and Lie-algebraic proofs. |

### Reproducing the Exact Python Certificate

Run the standalone verifier (Python 3 standard library only):

```sh
python3 check.py
```

Verified output:

```text
250 associative triples, 750 exact area loops, 750 shear pullbacks and 224 nonzero covectors passed
```

---

## References

1. Agrachev, Question V (§V), [arXiv:1304.2590](https://arxiv.org/html/1304.2590v2#S0).
2. Le Donne, Montgomery, Ottazzi, Pansu, and Vittone, endpoint-map characterization of abnormal curves in step-two Carnot groups, [arXiv:1503.03610](https://arxiv.org/abs/1503.03610).
3. *On the codimension of the abnormal set in step two Carnot groups*, [DOI:10.1051/cocv/2018002](https://doi.org/10.1051/cocv/2018002).
4. Ottazzi and Warhurst, Theorem 1 (rigidity of local contact symmetries), [arXiv:1001.3817](https://arxiv.org/abs/1001.3817).
5. Unsolved Science upstream pull request (currently **open**; only a spec audit exists on `main`): [PR #3194](https://github.com/Okidoki9903/unsolved-science/pull/3194).
6. Companion manuscript: [SYMMETRIES.md](SYMMETRIES.md), [AbnormalPencil.lean](AbnormalPencil.lean), and [check.py](check.py).
