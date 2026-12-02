# Complete Formal Resolution of Six Open Problem Families in Elementary Geometry (`FORM-20339`)

## Problem Statement

Florentin Smarandache's monograph *Eight Solved and Eight Open Problems in Elementary Geometry* (`arXiv:1003.2153v1`, 2010; expanded in v2 as *Nine Solved and Nine Open Problems in Elementary Geometry*, `arXiv:1003.2153`) poses a suite of open geometric problems and conjectures extending classical planar Euclidean identities to arbitrary polygons, ellipses, 3D polyhedra, spheres, and ellipsoids. We completely resolve six of these open problem families—**Open Problems 1 (1.1 & 1.2), 2 (2.1–2.3), 3 (3.1 & 3.2), 4 (4.1–4.3), 8, and 9 (9.1, 9.2 Conjecture, and 9.3)**—in arbitrary real inner-product spaces $E$ (covering $\mathbb{R}^2$, $\mathbb{R}^3$, and $\mathbb{R}^d$), with machine-checked Lean 4.36 proofs and independent exact rational verification:

1. **Open Problem 1 (1.1 & 1.2 — 3D / $d$-D Polyhedral Projections onto Edges & Faces):**
   Does the planar closed-polygon projection identity $\sum_{i=1}^n \|P_i - A_i\|^2 = \sum_{i=1}^n \|P_i - A_{i+1}\|^2$ extend to arbitrary 3D polyhedra when projecting $M$ onto edges (1.1) or onto faces (1.2)?
2. **Open Problem 2 (2.1–2.3 — Ellipsoscribed Polygons & Maximum Concurrence):**
   What is the sharp maximum number of diagonals and contact chords of a circumscribed (or ellipsoscribed) $n$-gon concurrent at a point $P$ avoiding vertices and contact points (in particular, any interior point of the inscribed circle/ellipse) (2.1–2.2), and do Newton/Brianchon-type concurrence theorems transfer directly to polygons circumscribed about an ellipse (2.3)?
3. **Open Problem 3 (3.1 & 3.2 — Cevian Ratio Extrema in Polygons & $d$-Simplices):**
   For an interior point $P$ of a $d$-simplex in $\mathbb{R}^d$ (in particular a 3D tetrahedron, $d = 3$), what are the exact minima of the sum $E(P) = \sum_i PA_i / PA_i'$ and product $F(P) = \prod_i PA_i / PA_i'$ of cevian ratios (3.2), and how do the extrema behave for non-simplicial convex polygons such as squares/parallelograms (3.1)?
4. **Open Problem 4 (4.1–4.3 — Minimum of $\sum_i \|A_i - A_i'\|^2$ for Polygons & Polyhedra):**
   When $A_i' = (1 - k) A_{i+1} + k A_{i+2}$ divides each side of an $n$-gon or closed polyhedral cycle in a uniform ratio $k$ (4.1, 4.3) or in individual ratios $k_i$ (4.2), what are the exact global minimizers and closed-form minimum values of $\sum_i \|A_i - A_i'\|^2$?
5. **Open Problem 8 (Ellipse Generalization of $\max_{i \ne j} \|O A_i + O A_j\| \ge 2R\cos(\pi/n)$):**
   For $n \ge 2$ points $A_1, \dots, A_n$ on the ellipse $x^2/a^2 + y^2/b^2 = 1$ with semi-axes $0 < b \le a$ and center $O$, what is the sharp lower bound on $\max_{i \ne j} \|O A_i + O A_j\|$, and can $b$ be replaced by $a$?
6. **Open Problem 9 (9.1, 9.2 Conjecture, & 9.3 — 3D Sphere & Ellipsoid Midpoint/Ratio Loci):**
   Given two intersecting spheres $S(O_1, R_1)$ and $S(O_2, R_2)$ meeting at $A$ in $\mathbb{R}^3$ (or $\mathbb{R}^d$), a variable line through $A$ meets $S_1, S_2$ again at $M_1, M_2$, and $M = \frac{1}{1+k}(M_1 + k M_2)$ ($k > 0$). Prove Smarandache's **Conjecture 9.2** that the locus of $M$ is the sphere centered at $O = \frac{1}{1+k}(O_1 + k O_2)$ passing through $A$ (including lines skew to $O_1 O_2$), generalize to ellipsoids (9.3), and determine whether the locus remains a conic/quadric for mixed curves such as a circle and an ellipse (9.1, 9.3).

---

## Method and Main Results

All theorems are proved cleanly in arbitrary real inner-product spaces $E$ (`[NormedAddCommGroup E] [InnerProductSpace ℝ E]`) or $\mathbb{R}^2$ in [ElementaryGeometryOpenProblems.lean](ElementaryGeometryOpenProblems.lean), with zero `sorry`, zero custom axioms, and standard Lean 4.36 axioms only.

### 1. Open Problem 1 (1.1 & 1.2): Homological Edge-Cycle & Face-Projection Laws

For any orthogonal projection $P$ of $M$ onto an affine subspace containing $u, v$, Pythagoras yields `proj_sq_dist_diff`:
$$\|P - u\|^2 - \|P - v\|^2 = \|M - u\|^2 - \|M - v\|^2.$$

- **Closed skew edge cycles (`open_problem_1_1_edge_cycle`):** Summing around any closed cycle $A_0, \dots, A_{n-1}$ in $E$ (even non-coplanar/skew cycles in $\mathbb{R}^3$ or $\mathbb{R}^d$) telescopes identically to $\sum_i \|P_i - A_i\|^2 = \sum_i \|P_i - A_{i+1}\|^2$.
- **Exact homological characterization (`open_problem_1_1_weighted_cycle_iff`):** For any finite directed graph $(V, \mathrm{Edges}, \mathrm{src}, \mathrm{dst})$ embedded via $\mathrm{pos}: V \to E$ with weights $c: \mathrm{Edges} \to \mathbb{R}$ and vertex boundary $\partial c(w) = \sum_{\mathrm{src}(e)=w} c(e) - \sum_{\mathrm{dst}(e)=w} c(e)$, the weighted projection identity holds for **all** $M \in E$ if and only if
  $$\sum_{w \in V} \partial c(w)\,\mathrm{pos}(w) = 0 \quad \text{and} \quad \sum_{w \in V} \partial c(w)\,\|\mathrm{pos}(w)\|^2 = 0.$$
  In particular, it holds unconditionally for every $1$-cycle ($\partial c \equiv 0$) regardless of geometry, and fails for any non-cycle on affinely independent vertices (e.g., a tetrahedron).
- **3D / $d$-D face projections (`open_problem_1_2_face_projections`):** Projecting $M$ orthogonally onto affine faces $F_1, F_2, \dots, F_m$ yields three exact conservation laws:
  1. *Shared-edge invariance:* For $u, v \in F_1 \cap F_2$, $\|M_1 - u\|^2 - \|M_1 - v\|^2 = \|M_2 - u\|^2 - \|M_2 - v\|^2$.
  2. *Dihedral vertex-independence:* For any $u \in F_1 \cap F_2$, $\|M_1 - u\|^2 - \|M_2 - u\|^2 = \|M - M_2\|^2 - \|M - M_1\|^2$.
  3. *Cyclic face-chain law:* For faces with projections $M_{F_i}$ and consecutive shared vertices $w_i \in F_i \cap F_{i+1}$, $\sum_i \|M_{F_i} - w_i\|^2 = \sum_i \|M_{F_i} - w_{i+1}\|^2$.

### 2. Open Problem 2 (2.1–2.3): Ellipsoscribed Affine Invariance & Sharp Concurrence Bound $2\lfloor n/2\rfloor$

- **Affine invariance (`open_problem_2_3_affine_invariance`):** Any invertible affine map $T(x, y) = (ax + by + c_1, cx + dy + c_2)$ ($\det = ad - bc \ne 0$) scales the collinearity cross-product by $\det$, hence preserves collinearity, tangency, diagonals, contact chords, and concurrency counts. Because every ellipse is an invertible affine image of the unit circle, all circumscribed-circle concurrence theorems (Newton, Brianchon, and the sharp maximum below) transfer verbatim to ellipsoscribed polygons.
- **Sharp upper bound (`concurrent_pairs_card_le_half`, `open_problem_2_2_interior_max_upper`):** If $P$ avoids all $n$ vertices $A_i$ (no 3 collinear) and all $n$ contact points $B_i$ (no 3 collinear)—in particular, for every interior point of the incircle/inellipse—any two distinct lines through $P$ joining pairs of vertices must be vertex-disjoint (else three vertices would lie on the same line through $P$). Hence at most $\lfloor n/2 \rfloor$ diagonals and at most $\lfloor n/2 \rfloor$ contact chords can pass through $P$, giving the sharp universal bound
  $$|\mathcal{L}_{\text{diag}}| + |\mathcal{L}_{\text{cont}}| \le 2\lfloor n/2 \rfloor = \begin{cases} n & (n \text{ even}), \\ n - 1 & (n \text{ odd}). \end{cases}$$
- **Exact attainment (`open_problem_2_2_regular_even_attains`):** For every even $n = 2m$ ($m \ge 2$), the regular $2m$-gon circumscribed to the unit circle (and every affine ellipsoscribed image) attains all $m$ main diagonals $A_i A_{i+m}$ and all $m$ main contact chords $B_i B_{i+m}$ concurrent at the center, achieving the exact bound $2m$.

### 3. Open Problem 3 (3.1 & 3.2): Exact $d$-Simplex Minima & Square/Parallelogram Non-Uniqueness

- **$d$-Simplex sum minimum (`open_problem_3_2_simplex_sum`):** Using interior barycentric coordinates $\lambda_i > 0$, $\sum_{i=0}^d \lambda_i = 1$, the cevian ratios are $r_i = (1 - \lambda_i)/\lambda_i$. The exact sum-of-squares identity
  $$E(P) - d(d + 1) = \sum_{i=0}^d \frac{((d + 1)\lambda_i - 1)^2}{\lambda_i} \ge 0$$
  proves $\min E = d(d + 1)$ for all $d \ge 1$ (in particular, $\min E = 12$ for a 3D tetrahedron, $d = 3$), with equality **if and only if** $P$ is the centroid ($\lambda_i = \frac{1}{d+1}$).
- **$d$-Simplex product minimum (`open_problem_3_2_simplex_prod`):** Applying weighted AM–GM to each $d$-tuple $(\lambda_j)_{j \ne i}$ and multiplying over $i = 0, \dots, d$ yields
  $$\left(\prod_{i=0}^d \lambda_i\right)^d = \prod_{i=0}^d \prod_{j \ne i} \lambda_j \le \prod_{i=0}^d \left(\frac{1 - \lambda_i}{d}\right)^d \implies F(P) = \prod_{i=0}^d \frac{1 - \lambda_i}{\lambda_i} \ge d^{d+1}$$
  for all $d \ge 2$ (triangle $d = 2$: $\min F = 8$; 3D tetrahedron $d = 3$: $\min F = 3^4 = 81$). Equality holds **if and only if** $P$ is the centroid (proved via pairwise averaging on the erased index set). Note that for $d = 1$, $F(P) = \frac{1-\lambda}{\lambda}\cdot\frac{\lambda}{1-\lambda} \equiv 1$ identically.
- **Square / parallelogram shape-dependence (`open_problem_3_1_square_min`):** For the unit square $[-1, 1]^2$ (and every parallelogram by affine invariance), in the fundamental wedge $0 \le y \le x < 1$, the four cevian ratios are $\frac{1-y}{1+y}, \frac{1+x}{1-x}, \frac{1+x}{1-x}, \frac{1+y}{1-y}$. We prove:
  - $E(x, y) - 4 = \frac{4y^2}{1 - y^2} + \frac{4x}{1 - x} \ge 0$, so $\min E = 4$ is attained **uniquely** at the center $(0, 0)$.
  - $F(x, y) = \left(\frac{1+x}{1-x}\right)^2 \ge 1$, so $\min F = 1$ is attained **non-uniquely** along the entire vertical and horizontal midsegments ($x = 0$ or $y = 0$), proving that unlike simplices, convex $n$-gons ($n \ge 4$) need not have a unique product minimizer.

### 4. Open Problem 4 (4.1–4.3): Exact Quadratic Normal Form for Polygons & Polyhedra

By the generalized Stewart identity (`stewart_sq_norm`),
$$\|A - ((1 - k)B + k C)\|^2 = (1 - k)\|A - B\|^2 + k\|A - C\|^2 - k(1 - k)\|B - C\|^2.$$

- **Uniform ratio $k$ on closed cycles in $E$ (`open_problem_4_1_uniform_ratio`):** Setting $S_e = \sum_i \|A_i - A_{i+1}\|^2 > 0$ and $S_d = \sum_i \|A_i - A_{i+2}\|^2$, summing around the cycle shifts $\sum_i \|A_{i+1} - A_{i+2}\|^2 = S_e$ and completes the square to the exact quadratic normal form
  $$\sum_{i=0}^{n-1} \|A_i - A_i'(k)\|^2 = M_{\min} + S_e (k - k^*)^2, \qquad k^* = 1 - \frac{S_d}{2 S_e}, \quad M_{\min} = S_e - \frac{(2S_e - S_d)^2}{4 S_e}.$$
  At $n = 3$, $S_d = S_e$ recovers $k^* = 1/2$ and $M_{\min} = \frac{3}{4}S_e$ identically.
- **Individual ratios $k_i$ (`open_problem_4_2_individual_ratios`):** The sum decouples completely into independent orthogonal projections of each vertex $A_i$ onto line $B_i C_i$, uniquely minimized at $k_i^* = \langle A_i - B_i, C_i - B_i \rangle / \|C_i - B_i\|^2$.

### 5. Open Problem 8: Sharp Ellipse Bound $2b\cos(\pi/n)$ & Refutation of $2a\cos(\pi/n)$

- **Exact lower bound (`open_problem_8_ellipse_bound`):** Sorting the $n \ge 2$ eccentric angles $\theta_i \in [0, 2\pi)$ via `Tuple.sort`, the $n$ circular gaps sum to $2\pi$, so some pair $i \ne j$ has angular separation $\le 2\pi/n$ modulo $2\pi$, yielding $|\cos((\theta_i - \theta_j)/2)| \ge \cos(\pi/n) \ge 0$. The sum-to-product identity gives
  $$\|O A_i + O A_j\|^2 = 4 \cos^2\!\left(\frac{\theta_i - \theta_j}{2}\right)\left(a^2 \cos^2\!\left(\frac{\theta_i + \theta_j}{2}\right) + b^2 \sin^2\!\left(\frac{\theta_i + \theta_j}{2}\right)\right) \ge 4 b^2 \cos^2\!\left(\frac{\pi}{n}\right).$$
- **Sharpness (`open_problem_8_sharpness`):** Whenever $0 < b < a$, the major-axis bound $2a\cos(\pi/n)$ fails: for $n = 4$, the four vertices $(\pm a, 0), (0, \pm b)$ satisfy $\|A_i + A_j\|^2 \le a^2 + b^2 < 2a^2 = (2a\cos(\pi/4))^2$ for every $i \ne j$.

### 6. Open Problem 9 (9.1, 9.2 Conjecture, & 9.3): Complete Resolution of Sphere & Ellipsoid Loci

- **Proof of Smarandache's 3D Sphere-Locus Conjecture with exact equality (`open_problem_9_2_sphere_locus`):** In **any** real inner-product space $E$, the second intersection of the line $A + t u$ ($u \ne 0$) with the sphere $S(C, \|A - C\|)$ is $M_C(u) = A + \left(-\frac{2\langle A - C, u\rangle}{\|u\|^2}\right)u$. Because $C \mapsto \langle A - C, u\rangle$ is **affine** in $C$, for $O = \frac{1}{1+k}(O_1 + k O_2)$ ($k > 0$) we obtain the exact vector identity
  $$\frac{1}{1+k}\bigl(M_{O_1}(u) + k\,M_{O_2}(u)\bigr) = M_O(u)$$
  for **every** nonzero direction $u \in E$—including lines **skew** to the line of centers $O_1 O_2$! Therefore:
  1. *Forward:* Every such point $M$ lies on the sphere $S(O, \|A - O\|)$.
  2. *Converse:* Every point $M \in S(O, \|A - O\|) \setminus \{A\}$ is attained exactly along the direction $u = M - A$.
- **Generalization to homothetic ellipsoids (`open_problem_9_3_homothetic_ellipsoids`):** Replacing $\langle \cdot, \cdot \rangle$ by any positive-definite symmetric bilinear form $Q : E \to_\mathbb{R} E \to_\mathbb{R} \mathbb{R}$ gives the exact same forward and converse theorem for any two homothetic ellipses in $\mathbb{R}^2$ or homothetic ellipsoids in $\mathbb{R}^3 / \mathbb{R}^d$.
- **Exact refutation for mixed circle + ellipse and sphere + ellipsoid (`open_problem_9_1_circle_ellipse_not_conic`):** For the unit circle $x^2 + y^2 = 1$ and the ellipse $x^2/4 + y^2 = 1$ meeting at $A = (0, 1)$ with midpoint ratio $k = 1$, evaluating the explicit second-intersection midpoint locus at the six rational directions $(p, q) \in \{(0,1), (1,1), (-1,1), (2,1), (-2,1), (1,2)\}$ produces six rational locus points whose $6 \times 6$ Veronese linear system has nonzero determinant $\frac{42523299}{451562500} \ne 0$, forcing $a = b = c = d = e = f = 0$. Hence **no** nonzero conic contains the locus in $\mathbb{R}^2$ (and by restricting to the $z = 0$ cross-section, the 3D locus for a sphere and a non-spherical ellipsoid is not contained in any quadric/ellipsoid).

---

## Limitations and Scope

- Smarandache's `arXiv:1003.2153` (v1/v2) contains nine open problem groups in total. This submission gives complete, formally verified solutions to **six** of those groups: **Open Problems 1 (1.1 & 1.2), 2 (2.1–2.3), 3 (3.1 & 3.2), 4 (4.1–4.3), 8, and 9 (9.1, 9.2 Conjecture, & 9.3)**.
- **Open Problems 5, 6, and 7** (specific Olympiad-style triangle inequalities, algebraic polynomial generalizations, and trigonometric/centroid inequalities) and the **open-ended / exploratory sub-questions** (such as constructing new arbitrary-curve extensions in 2.4–2.5 or classifying all non-simplicial 3D polyhedra in 3.2 beyond simplices and parallelograms) are outside the scope of this work and remain open for future formalization.
- In Theorem 2.2 (`open_problem_2_2_interior_max_upper`), the sharp upper bound $2\lfloor n/2 \rfloor$ applies to any concurrence point $P$ avoiding the vertices and contact points; if $P$ is allowed to coincide with a vertex or contact point on the boundary, all $n - 3$ diagonals from that vertex trivially pass through $P$.

---

## Verification and Reproduction

1. **Lean 4.36 Kernel & Axiom Audit** (zero `sorry`, zero custom axioms, `leanchecker` verified):
   ```bash
   python3 tools/lean_check.py --require-compile \
     solutions/FORM-20339/elementary-geometry-open-problems/ElementaryGeometryOpenProblems.lean
   ```
2. **Exact Rational Python Verification (`check.py`):**
   ```bash
   python3 solutions/FORM-20339/elementary-geometry-open-problems/check.py
   ```
   Verifies all six theorem families using exact `fractions.Fraction` arithmetic (including the 3D tetrahedron/skew-cycle projection laws, exact $d$-simplex and square cevian extrema, Stewart quadratic minimization, ellipse sharpness, 3D skew-line sphere/ellipsoid locus identities, and the exact $6 \times 6$ Veronese determinant $42523299/451562500 \ne 0$).

---

## References

1. F. Smarandache, *Eight Solved and Eight Open Problems in Elementary Geometry* (v1, 2010) / *Nine Solved and Nine Open Problems in Elementary Geometry* (v2, 2010), `arXiv:1003.2153` (OpenAlex `W2963031721`).
2. M. Stewart, *Some General Theorems of Considerable Use in the Higher Parts of Mathematics*, Edinburgh, 1746.
3. C. J. Brianchon, *Sur les surfaces courbes du second degré*, *Journal de l'École Polytechnique* **6** (1806), 297–311.
4. H. S. M. Coxeter & S. L. Greitzer, *Geometry Revisited*, Mathematical Association of America, 1967.
