# Sharp Dimension & Rank Thresholds for Agrachev's Question V on Step-Two Carnot Nilmanifolds (ARXM-30001)

This directory extends the resolution of **ARXM-30001** (Agrachev's Question V in sub-Riemannian geometry) by determining the **exact simultaneous minimum horizontal rank ($r = 4$) and manifold dimension ($n = 7$)** for compact, indecomposable, zero-characteristic, singularly transitive step-two Carnot nilmanifolds with infinite-dimensional smooth symmetry groups — strictly sharpening the $(r, n) = (6, 8)$ counterexample of `ARXM-30001`, uncovering a lattice-quotient singular-concatenation drop ($4 \to 3$), and constructing an infinite path-graph family $M(P_r)$ hitting the absolute minimum concatenation bound $2$ for all $r \ge 5$.

## Main Results (20 Lean 4 Theorems + Exact Rational Tanaka Verifier)

1. **Exact Sharp Impossibility Classification for $n \le 6$, $r \le 3$, and $(5, 7)/(6, 7)$ (`MinimalStepTwoAgrachev.lean`, Theorems 1–7):**
   - **Rank $r = 2$** (`(2, 3)` Heisenberg): nondegenerate $2 \times 2$ skew form has $\ker J_\lambda = \{0\} \implies$ zero nonconstant abnormal curves.
   - **Rank $r = 3$**: `(3, 4)` has a 1D horizontal characteristic; `(3, 5)` traps all abnormal kernels in a fixed 2D plane $\subsetneq \mathbb{R}^3$ (not singularly transitive); free `(3, 6)` ($\mathfrak{f}_{3, 2}$) admits **zero** rank-1 adjoint vectors over any field $\mathbb{K}$, forcing finite-dimensional Tanaka prolongation $\mathfrak{g}_{\mathrm{Tanaka}} \cong \mathfrak{so}(4, 3)$ of exact dimension $21$.
   - **Dimension $n \le 6$ with $r \ge 4$**: `(4, 5)` ($\mathbb{H}^5$) has $\ker J = \{0\}$; `(5, 6)` has a horizontal characteristic; `(4, 6)` satisfies the binary-quadratic Pfaffian trichotomy (elliptic $\implies$ zero abnormal curves; parabolic $\implies$ single 2D plane; hyperbolic $\implies$ decomposable $\mathbb{H}^3 \times \mathbb{H}^3$; totally isotropic on the Klein quadric $\implies$ horizontal characteristic).
   - **Remaining $n = 7$ growth vectors**: `(6, 7)` ($\mathbb{H}^7$) has $\ker J = \{0\}$; the unique indecomposable zero-characteristic `(5, 7)` Kronecker pencil $L_2$ has $\ker J(p, q) = \mathbb{R}(q^2 e_1 + pq e_3 + p^2 e_5) \subset \operatorname{span}\{e_1, e_3, e_5\} \subsetneq \mathbb{R}^5$ (not singularly transitive).

2. **Exact Simultaneous-Minimum Counterexample $G_7$ / Compact Nilmanifold $M_7 = \mathbb{Z}^7 \backslash G_7$ of Growth $(4, 7)$ (Theorems 8–15):**
   - Path-graph Lie algebra $P_4$: $[e_1, e_2] = z_1$, $[e_2, e_3] = z_3$, $[e_3, e_4] = z_2$, with left-invariant 1-forms $\alpha_1 = dz_1 - x_1 dx_2$, $\alpha_2 = dz_2 - x_4 dx_3$, $\alpha_3 = dz_3 - x_2 dx_3$.
   - Exact Pfaffian $\operatorname{Pf}(J(p, q, s)) = p q$, zero horizontal characteristic ($\ker J(1, 1, 0) = \{0\}$), exact rank-1 adjoint cone $\mathbb{K} e_1 \cup \mathbb{K} e_4$, and **infinite-dimensional Tanaka prolongation** `{-2:3, -1:4, 0:8, 1:8, 2:13, 3:12, 4:20, ...}`.
   - **Lattice-Quotient Concatenation Drop ($4 \to 3$):** On simply connected $G_7$, the sharp uniform singular concatenation bound is **exact $4$** (case-free universal 4-segment factorization, while 3 segments can never reach $x_2 = x_3 = 0, z_3 \neq 0$). On the compact nilmanifold $M_7 = \mathbb{Z}^7 \backslash G_7$, the lattice shift $\gamma = (0, 0, 1, 0, 0, 0, 0)$ drops the sharp uniform singular concatenation bound strictly to **exact $3$** (while $(0, 0, 0, 0, 0, 0, \tfrac{1}{2}) \bmod \mathbb{Z}^7$ is unreachable in $2$ segments!).
   - **Two commuting infinite-dimensional periodic symmetry families:** $\Phi_{1, F}$ and $\Phi_{4, G}$ ($F, G \in C^\infty(\mathbb{R}/\mathbb{Z})$) preserve all three 1-forms identically and commute with $\Gamma_7 = \mathbb{Z}^7$, embedding $\mathbb{R}^N \hookrightarrow \operatorname{Sym}(M_7, \Delta_7)$ for every $N \ge 1$.

3. **Universal Connected-Graph Indecomposability & Infinite Path-Graph Family $M(P_r)$ ($r \ge 4$, Sharp Bound $2$ for $r \ge 5$) (Theorems 16–19):**
   - Over **every** field $\mathbb{K}$ ($\mathbb{R}$ and $\mathbb{C}$), for **every** connected simple graph $\Gamma$ on $r \ge 2$ vertices, the step-two graph Carnot algebra $\mathfrak{g}(\Gamma)$ admits **no** nontrivial direct-sum splitting $V = V_1 \oplus V_2$ with $[V_1, V_2] = 0$.
   - For **every** $r \ge 5$, the compact path-graph nilmanifold $M(P_r) = \mathbb{Z}^{2r-1} \backslash G(P_r)$ (growth $(r, 2r - 1)$) is indecomposable, zero-characteristic, has infinite-dimensional commuting periodic symmetries, and factors globally as $G(P_r) = G_1 \cdot G_2$ — achieving the **absolute theoretical minimum sharp concatenation bound $= 2$**!

4. **Rank-2 Single-Martinet-Sheet Second-Order ODE Obstruction (Theorem 20):**
   - Along an abnormal curve of a single Martinet sheet $D_0$, any contact symmetry potential $F$ satisfying $D_0^2(F) = 0$ is affine in the abnormal-flow parameter, obstructing compactly supported $C^\infty$ symmetries along abnormal curves escaping the sheet.

## Files & Verification

- [`MinimalStepTwoAgrachev.lean`](MinimalStepTwoAgrachev.lean): 20 Lean 4.33 theorems (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`check_minimal_step2.py`](check_minimal_step2.py): Exact `fractions.Fraction` Tanaka prolongation solver (`(3,6)`, `(4,7)`, `(5,9)`), `(5,7)` Kronecker kernel check, `G_7 / M_7` factorization checks, and `G(P_r)` 2-segment verification for $r = 5..10$.
