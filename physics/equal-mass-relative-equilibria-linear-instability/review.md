# Spectral Instability of Planar Equal-Mass Newtonian Relative Equilibria

## Abstract

We prove that every collision-free planar Newtonian relative equilibrium of $n$ equal positive masses is spectrally (and hence linearly) unstable for $n \in \{5, 6, 7\}$ and for every $n \ge 10$. This lowers Gareth Roberts's 1999 general instability threshold from $n \ge 24{,}306$ to $n \ge 10$ and resolves $24{,}299$ of the $24{,}301$ cases in the open range $5 \le n \le 24{,}305$.

For all $n \ge 10$, a two-frequency positive-definite Bessel kernel bounds the inverse-cube pair-distance sum strictly above $(1 - \frac{3}{2n})$ times the inverse-distance sum for every centered planar point configuration, violating the necessary second-trace condition for a purely imaginary reduced spectrum. For $n \in \{5, 6, 7\}$, exact outward-rounded integer interval arithmetic independently isolates and distinguishes all $28$ similarity classes ($5, 9, 14$ respectively, exhausting the rigorous classification of Moczurad and Zgliczyński) and certifies either a strictly positive reduced second trace ($T_2 > 0$) or a strictly negative reduced fourth trace ($T_4 < 0$) on every class.

Combined with classical results for $n = 3, 4$ and the subsequent companion proofs for $n = 8$ and $n = 9$ by `jh005479-sudo` (building directly on this result), **every planar Newtonian relative equilibrium of $n \ge 3$ equal positive masses is spectrally unstable**. All finite certificates for $n \in \{5, 6, 7\}$ and $n \ge 10$ run in under two seconds using only the Python standard library with zero floating-point arithmetic, and have been independently replayed by `alireza-karimi`.

---

## 1. Introduction and Complete Status Across All $n$

A **planar relative equilibrium** of the Newtonian $n$-body problem is a collision-free configuration $q = (q_1, \dots, q_n) \in (\mathbb{R}^2)^n$ that rotates rigidly at constant angular velocity $\omega \neq 0$ about its center of mass under mutual inverse-square gravitational attraction. Such configurations correspond precisely to planar **central configurations**.

A long-standing question in celestial mechanics—closely linked to Richard Moeckel's dominant-mass conjecture—asks whether *any* planar relative equilibrium of $n \ge 3$ equal positive masses can be linearly (spectrally) stable on the reduced phase space obtained after quotienting out translations, rotations, and Keplerian scaling.

| Number of bodies $n$ | Status | Proof & attribution |
| --- | --- | --- |
| $n = 3$ | Spectrally unstable | Classical: Euler (collinear); Gascheau (1843) & Routh (1875) (equilateral triangle: $\mu_1\mu_2+\mu_2\mu_3+\mu_3\mu_1 = 1/3 > 1/27$). |
| $n = 4$ | Spectrally unstable | Classical: Albouy (1995, 1996) classified all 4 equal-mass similarity classes (collinear, square, equilateral triangle + center, concave kite); all are spectrally unstable (Moeckel 1990; Roberts 1999). |
| $n = 5, 6, 7$ | **Spectrally unstable** | **This work (`NOELOO6`)**: exact interval contraction, separation, and $T_2 / T_4$ trace certification over all 28 Moczurad–Zgliczyński classes (`verify.py`); independently replayed by `alireza-karimi`. |
| $n = 8$ | **Spectrally unstable** | **Companion proof (`jh005479-sudo`)**: $T_2 / T_4$ trace exclusion over all 56 body triples on continuous triangle domains (`29,631` rational boxes); independently replayed by `alireza-karimi`. |
| $n = 9$ | **Spectrally unstable** | **Companion proof (`jh005479-sudo`)**: Roberts's trace criterion with nonnegative angular sums (`4,832` rational boxes; quantitative follow-up gives $\operatorname{Re}\lambda > \omega/\sqrt{350}$). |
| $n \ge 10$ | **Spectrally unstable** | **This work (`NOELOO6`)**: uniform two-frequency positive-definite Bessel-kernel proof (`geometry.py`, `80` + `1,118` exact rational intervals); independently replayed by `alireza-karimi`. |
| $n \ge 24{,}306$ | Spectrally unstable | Earlier general threshold by Gareth E. Roberts (*Nonlinearity*, 1999). |

**Main Theorem (This Work).** *Every collision-free planar Newtonian relative equilibrium of $n$ equal positive masses has at least one eigenvalue with strictly positive real part on the reduced linearized phase space whenever $n \in \{5, 6, 7\}$ or $n \ge 10$.*

**Corollary (Combined Full Resolution).** *Together with the classical cases $n \in \{3, 4\}$ and the companion proofs for $n \in \{8, 9\}$ on [LeftToSolve PR #147502](https://github.com/lefttosolve2/open-math-agents/pull/147502), no planar Newtonian relative equilibrium of $n \ge 3$ equal positive masses is spectrally (or linearly) stable.*

---

## 2. Rotating-Frame Linearization and Reduced Trace Obstructions

Normalize mass and time units so that each body has mass $m_i = 1/n$ (total mass $1$) and the rigid rotation has angular speed $\omega = 1$. Measure planar positions $q_i \in \mathbb{R}^2$ from the center of mass ($\sum_{i=1}^n q_i = 0$), and write

$$d_{ij} = q_i - q_j, \qquad r_{ij} = |d_{ij}| > 0, \qquad e_{ij} = \frac{d_{ij}}{r_{ij}} \qquad (i \neq j).$$

The positive Newtonian potential is $U(q) = \frac{1}{n^2}\sum_{1 \le i < j \le n} r_{ij}^{-1}$, and the central configuration equations are

$$F_i(q) := q_i - \frac{1}{n}\sum_{j \neq i} \frac{d_{ij}}{r_{ij}^3} = 0 \qquad (i = 1, \dots, n).$$

Let $H = n \nabla^2 U(q) \in \mathbb{R}^{2n \times 2n}$ denote the mass-normalized Hessian of $U$. Differentiating $-d/|d|^3$ yields the $2 \times 2$ symmetric pair blocks

$$Q_{ij} = \frac{3 e_{ij} e_{ij}^T - I_2}{n r_{ij}^3} \qquad (i \neq j).$$

Each unordered pair $\{i, j\}$ contributes $+Q_{ij}$ to the diagonal blocks $H_{ii}$ and $H_{jj}$, and $-Q_{ij}$ to the off-diagonal blocks $H_{ij}$ and $H_{ji}$. Because $\operatorname{tr}(Q_{ij}) = (3 - 2)/(n r_{ij}^3) = 1/(n r_{ij}^3)$, summing over all pairs gives

$$\operatorname{tr}(H) = \frac{2}{n}\sum_{1 \le i < j \le n} r_{ij}^{-3}.$$

In co-rotating position–velocity coordinates $(\xi, \dot{\xi}) \in \mathbb{R}^{2n} \times \mathbb{R}^{2n}$ (which are linearly conjugate to canonical position–momentum coordinates), the linearized equations of motion $\ddot{\xi} + 2J\dot{\xi} = (I + H)\xi$ take the first-order form

$$\frac{d}{dt}\begin{pmatrix}\xi \\ \dot{\xi}\end{pmatrix} = A \begin{pmatrix}\xi \\ \dot{\xi}\end{pmatrix}, \qquad A = \begin{pmatrix} 0 & I \\ K & -2J \end{pmatrix}, \qquad K := I + H,$$

where $J$ acts as counterclockwise rotation by $\pi/2$ on each $\mathbb{R}^2$ factor ($J^2 = -I$, $J^T = -J$).

### Lemma 1 (Exact Traces on the Reduced Phase Space)

*Let $A_{\mathrm{red}}$ denote the restriction of $A$ to the $(4n - 8)$-dimensional reduced phase space obtained by quotienting out the $8$-dimensional invariant subspace of translations, rotations, and Keplerian scalings. Then*

$$T_2 := \operatorname{tr}(A_{\mathrm{red}}^2) = 2\operatorname{tr}(H) - 4n + 6,$$

$$T_4 := \operatorname{tr}(A_{\mathrm{red}}^4) = 2\operatorname{tr}(H^2) - 12\operatorname{tr}(H) + 4n - 6.$$

**Proof.** We first compute the full traces of $A^2$ and $A^4$. Squaring $A$ gives

$$A^2 = \begin{pmatrix} K & -2J \\ -2JK & K - 4I \end{pmatrix},$$

so

$$\operatorname{tr}(A^2) = 2\operatorname{tr}(K) - 8n = 2(2n + \operatorname{tr} H) - 8n = 2\operatorname{tr}(H) - 4n.$$

Squaring $A^2$ and using $J^2 = -I$, the diagonal blocks of $A^4$ are $K^2 - 4K$ and $4JKJ + K^2 - 8K + 16I$. By cyclic invariance of the trace, $\operatorname{tr}(JKJ) = \operatorname{tr}(J^2 K) = -\operatorname{tr}(K)$, hence

$$\operatorname{tr}(A^4) = 2\operatorname{tr}(K^2) - 16\operatorname{tr}(K) + 32n.$$

Substituting $\operatorname{tr}(K) = 2n + \operatorname{tr}(H)$ and $\operatorname{tr}(K^2) = 2n + 2\operatorname{tr}(H) + \operatorname{tr}(H^2)$ yields

$$\operatorname{tr}(A^4) = 2\operatorname{tr}(H^2) - 12\operatorname{tr}(H) + 4n.$$

Next we evaluate the contribution of the $8$-dimensional trivial symmetry subspace:

1. **Translations ($4$ dimensions):** Uniform shifts $u = (v, \dots, v)$ lie in $\ker(H)$, so $\ddot{u} + 2J\dot{u} - u = 0$. Since $J$ has eigenvalues $\pm i$, the characteristic polynomial is $(\lambda^2 + 2i\lambda - 1)(\lambda^2 - 2i\lambda - 1) = (\lambda + i)^2(\lambda - i)^2$. The four eigenvalues are $+i, +i, -i, -i$, contributing $-4$ to $\operatorname{tr}(A^2)$ and $+4$ to $\operatorname{tr}(A^4)$.
2. **Keplerian scaling and rotation ($4$ dimensions):** The force $\nabla(nU)(q) = -q$ is homogeneous of degree $-2$ and equivariant under planar rotations. Differentiating $\nabla(nU)(\lambda q) = \lambda^{-2}\nabla(nU)(q)$ at $\lambda = 1$ gives $Hq = 2q$ (hence $Kq = 3q$); differentiating $\nabla(nU)(e^{\theta J} q) = e^{\theta J}\nabla(nU)(q)$ at $\theta = 0$ gives $H(Jq) = -Jq$ (hence $K(Jq) = 0$). Writing $\xi = a q + b Jq$ gives $\ddot{a} - 2\dot{b} = 3a$ and $\ddot{b} + 2\dot{a} = 0$, whose characteristic polynomial is $\det\begin{pmatrix}\lambda^2 - 3 & -2\lambda \\ 2\lambda & \lambda^2\end{pmatrix} = \lambda^2(\lambda^2 + 1)$. Its eigenvalues are $0, 0, +i, -i$, contributing $-2$ to $\operatorname{tr}(A^2)$ and $+2$ to $\operatorname{tr}(A^4)$.

Together the trivial subspace contributes $-6$ to $\operatorname{tr}(A^2)$ and $+6$ to $\operatorname{tr}(A^4)$. Subtracting these from the full traces yields $T_2$ and $T_4$. $\square$

### Proposition 1 (Trace Criterion for Spectral Instability)

*If either $T_2 > 0$ or $T_4 < 0$, then $A_{\mathrm{red}}$ possesses an eigenvalue with strictly positive real part, and the relative equilibrium is spectrally (and linearly) unstable.*

**Proof.** Let $\lambda_1, \dots, \lambda_{4n-8}$ be the eigenvalues of $A_{\mathrm{red}}$ counted with algebraic multiplicity. Because the linearized flow is real Hamiltonian, eigenvalues occur in symmetric pairs $\{\lambda, -\lambda\}$ (and complex quadruplets $\{\lambda, -\lambda, \bar\lambda, -\bar\lambda\}$). If the configuration were spectrally stable, every $\lambda_k$ would lie on $i\mathbb{R}$, forcing $\lambda_k^2 \le 0$ and $\lambda_k^4 \ge 0$ for every $k$, and therefore $T_2 = \sum \lambda_k^2 \le 0$ and $T_4 = \sum \lambda_k^4 \ge 0$ (even in the presence of nontrivial Jordan blocks). Conversely, $T_2 > 0$ or $T_4 < 0$ implies some $\lambda_k \notin i\mathbb{R}$, so $\max\{\operatorname{Re}(\lambda_k), \operatorname{Re}(-\lambda_k)\} > 0$. $\square$

*(The second-trace criterion $T_2 > 0$ is due to Roberts [5]; adding the fourth-trace obstruction $T_4 < 0$ closes all remaining small-$n$ configurations without computing individual eigenvalues.)*

---

## 3. Uniform Instability for All $n \ge 10$ via a Positive-Definite Bessel Kernel

### Theorem 1

*For every $n \ge 10$, every collision-free planar Newtonian relative equilibrium of $n$ equal positive masses satisfies $T_2 > 0$, and is therefore spectrally unstable.*

**Proof.** Rescale the planar configuration to $p_1, \dots, p_n \in \mathbb{R}^2$ satisfying the mean-square normalization

$$\sum_{i=1}^n p_i = 0, \qquad \sum_{i=1}^n |p_i|^2 = n,$$

and write $r_{ij} = |p_i - p_j|$ and $S_k = \sum_{1 \le i < j \le n} r_{ij}^{-k}$. With equal unit masses in these spatial units, the central equations read $\omega^2 p_i = \sum_{j \neq i} (p_i - p_j)/r_{ij}^3$. Taking the dot product with $p_i$ and summing over $i = 1, \dots, n$ yields the virial identity

$$\omega^2 n = \omega^2 \sum_{i=1}^n |p_i|^2 = \sum_{1 \le i < j \le n} \frac{|p_i - p_j|^2}{r_{ij}^3} = S_1 \implies \omega^2 = \frac{S_1}{n}.$$

The dimensionless Hessian trace $\operatorname{tr}(H)$ is therefore $2 S_3 / \omega^2 = 2n S_3 / S_1$, and Lemma 1 becomes

$$T_2 = \frac{4n}{S_1}\left(S_3 - \left(1 - \frac{3}{2n}\right) S_1\right).$$

Thus it suffices to prove that $S_3 - \left(1 - \frac{3}{2n}\right) S_1 > 0$ for *every* centered set of $n \ge 10$ distinct planar points normalized by $\sum |p_i|^2 = n$ (the central-configuration equations are used only via the virial identity).

#### Step 1: A Two-Frequency Positive-Definite Radial Kernel

Recall the zeroth-order Bessel function of the first kind,

$$J_0(x) = \frac{1}{2\pi}\int_0^{2\pi} \cos(x \cos u)\,du.$$

For every real frequency $a > 0$ and every finite configuration $p_1, \dots, p_n \in \mathbb{R}^2$, averaging a nonnegative squared modulus over the unit circle gives

$$\sum_{i=1}^n \sum_{j=1}^n J_0(a |p_i - p_j|) = \frac{1}{2\pi}\int_0^{2\pi} \left|\sum_{i=1}^n e^{i a\, p_i \cdot (\cos u, \sin u)}\right|^2 du \ge 0.$$

Define the two-frequency kernel

$$K(r) := \frac{23}{10}\,J_0\!\left(\frac{27}{10} r\right) + \frac{37}{40}\,J_0\!\left(\frac{23}{5} r\right), \qquad K(0) = \frac{129}{40}.$$

Since both weights are positive, $\sum_{i,j} K(|p_i - p_j|) \ge 0$. Separating the $n$ diagonal terms $i = j$ yields

$$\sum_{i \neq j} K(r_{ij}) \ge -n K(0).$$

#### Step 2: Pointwise Potential Majorization and Concave Interpolation

For $c > 0$ and $r > 0$, define $f_c(r) := r^{-3} - c r^{-1}$. Using exact rational arithmetic (Section 3.1 below), we prove the strict pointwise inequalities

$$f_c(r) \ge b - \frac{311}{1000} r^2 + K(r) \qquad \text{for all } r > 0$$

at the two parameter endpoints:

| Endpoint | $c$ | $b$ | Certified intervals on $[2/5, 4]$ |
| --- | :---: | :---: | ---: |
| $t = 0$ ($n \to \infty$) | $1$ | $7/10$ | $80$ |
| $t = 1$ ($n = 10$) | $17/20$ | $527/500$ | $1{,}118$ |

For any integer $n \ge 10$, set $t := 10/n \in (0, 1]$. Linearly interpolating the two endpoint inequalities with weights $(1 - t)$ and $t$ produces

$$c(t) = (1 - t)\cdot 1 + t \cdot \frac{17}{20} = 1 - \frac{3}{2n}, \qquad b(t) = (1 - t)\frac{7}{10} + t\frac{527}{500} = \frac{7}{10} + \frac{177}{500} t,$$

so $f_{c(t)}(r) \ge b(t) - \frac{311}{1000} r^2 + K(r)$ holds for all $r > 0$.

Now sum this inequality over all $n(n-1)$ ordered pairs $(i, j)$ with $i \neq j$. Note that $\sum_{i \neq j} f_{c(t)}(r_{ij}) = 2(S_3 - c(t) S_1)$ and, by the centering and normalization conditions,

$$\sum_{i \neq j} r_{ij}^2 = \sum_{i,j} |p_i - p_j|^2 = 2n\sum_{i=1}^n |p_i|^2 - 2\left|\sum_{i=1}^n p_i\right|^2 = 2n^2.$$

Combining these with $\sum_{i \neq j} K(r_{ij}) \ge -n K(0)$ and dividing by $n^2$ (with $1/n = t/10$) gives

$$\frac{2}{n^2}\left(S_3 - \left(1 - \frac{3}{2n}\right) S_1\right) \ge \Phi(t) := \left(1 - \frac{t}{10}\right) b(t) - \frac{622}{1000} - \frac{t}{10} K(0).$$

The quadratic function $\Phi(t)$ has strictly negative second derivative $\Phi''(t) = -\frac{1}{5} b'(t) = -\frac{177}{2500} < 0$, so it is strictly concave on $[0, 1]$ and attains its minimum at an endpoint:

$$\Phi(0) = \frac{7}{10} - \frac{622}{1000} = \frac{39}{500} = 0.078 > 0,$$

$$\Phi(1) = \frac{9}{10}\cdot\frac{527}{500} - \frac{622}{1000} - \frac{129}{400} = \frac{41}{10000} = 0.0041 > 0.$$

Consequently $\Phi(t) \ge \frac{41}{10000} > 0$ for every $t \in [0, 1]$, proving $S_3 > (1 - \frac{3}{2n}) S_1$ and $T_2 > 0$ uniformly for all $n \ge 10$. $\square$

#### 3.1 Exact Rational Certification of the Two Scalar Inequalities (`geometry.py`)

From the integral representation of $J_0(x)$ we have $|J_0(x)| \le 1$ and $|J_0(x) - J_0(y)| \le |x - y|$ for all $x, y \in \mathbb{R}$. Furthermore, starting from $1 - \cos x \ge 0$ and integrating twice repeatedly on $x \ge 0$ gives the alternating Maclaurin bounds for $\cos x$, terminating with a nonnegative degree-$72$ upper bound. Averaging over the circle using $\frac{1}{2\pi}\int_0^{2\pi} \cos^{2k} u\,du = \binom{2k}{k} / 4^k$ yields the global majorant

$$J_0(x) \le P_{36}(x) := \sum_{k=0}^{36} \frac{(-x^2/4)^k}{(k!)^2} \qquad \text{for all } x \in \mathbb{R}.$$

The domain $(0, \infty)$ is split into three regions, all verified in exact `fractions.Fraction` arithmetic by [geometry.py](geometry.py):

1. **Short-range tail ($0 < r \le 2/5$):** Since $c \le 1$, $r \mapsto (1 - c r^2)/r^3$ decreases on $(0, 2/5]$, while $K(r) \le K(0)$ and $\frac{311}{1000} r^2 \ge 0$. Checking $(1 - c(2/5)^2)/(2/5)^3 - b - K(0) > 0$ certifies $(0, 2/5]$.
2. **Long-range tail ($r \ge 4$):** Using $f_c(r) \ge -c/4$, $K(r) \le K(0)$, and $r^2 \ge 16$, checking $\frac{311}{1000}\cdot 16 - c/4 - b - K(0) > 0$ certifies $[4, \infty)$.
3. **Compact middle region ($[2/5, 4]$):** On any subinterval $[\alpha, \beta]$ with midpoint $m = (\alpha + \beta)/2$, monotonicity bounds $f_c(r) + \frac{311}{1000} r^2 \ge \beta^{-3} - c \alpha^{-1} + \frac{311}{1000} \alpha^2$, while the Lipschitz and polynomial bounds give $J_0(f r) \le \min(1, P_{36}(f m) + f(\beta - \alpha)/2)$. Exact dyadic bisection certifies every subinterval with a strictly positive rational margin in **$80$ intervals** ($c = 1$) and **$1{,}118$ intervals** ($c = 17/20$).

---

## 4. Exhaustive Certification for $n = 5, 6, 7$

### Theorem 2

*Every collision-free planar Newtonian relative equilibrium of $n \in \{5, 6, 7\}$ equal positive masses satisfies either $T_2 > 0$ or $T_4 < 0$, and is therefore spectrally unstable.*

**Proof.** Moczurad and Zgliczyński [6] rigorously proved that the exact numbers of similarity classes of planar equal-mass central configurations (identifying rotations, reflections, and body permutations) are **$5$** for $n = 5$, **$9$** for $n = 6$, and **$14$** for $n = 7$ (total **$28$ classes**). We rely solely on these three rigorous totals for exhaustion; existence, uniqueness within boxes, pairwise non-equivalence, and trace signs are all proved afresh by [verify.py](verify.py) using outward-rounded integer arithmetic at scale $10^{12}$ (no floating-point arithmetic anywhere).

#### Step 1: Gauge Fixing and Exact Contraction Enclosure

Fix $\omega = 1$ and equal masses $m_i = 1/n$. To remove rotational degeneracy, fix the penultimate body's vertical coordinate $q_{n-1, y} = 0$ while requiring $q_{n-1, x} > 0$, and define the modified map $\widetilde{F}: \mathbb{R}^{2n} \to \mathbb{R}^{2n}$ by replacing the component $F_{n-1, y}(q)$ with $q_{n-1, y}$.

Any zero of $\widetilde{F}$ with $q_{n-1, x} > 0$ automatically solves the full central equations $F(q) = 0$ and is centered at the origin:
- Pairwise antisymmetry of $d_{ij}/r_{ij}^3$ gives the torque identity $\sum_{i=1}^n (q_i \times F_i(q)) \equiv 0$. Since $F_i = 0$ for $i \neq n-1$, $F_{n-1, x} = 0$, and $q_{n-1, y} = 0$, this reduces to $q_{n-1, x} F_{n-1, y} = 0$, forcing $F_{n-1, y} = 0$ because $q_{n-1, x} > 0$.
- Summing $F_i(q) = 0$ over all $i$ cancels all pairwise forces and yields $\sum_{i=1}^n q_i = 0$.

For each of the $28$ rounded coordinate centers $x \in \mathbb{R}^{2n}$ (taken from the published coordinate tables of Moczurad and Zgliczyński [7]), form the closed $\ell^\infty$ box $B(x, \rho)$ of radius $\rho = 10^{-8}$. Note that $D\widetilde{F}(y)$ agrees with $I + H(y)$ on all rows except the replaced row, which is the standard basis vector $e_{2n-3}^T$. Let $C$ be a fixed-scale integer rounding of the exact rational inverse of the midpoint matrix of $D\widetilde{F}(B(x, \rho))$ (computed via exact Gaussian elimination over $\mathbb{Q}$). For every row $i$, [verify.py](verify.py) verifies the strict Krawczyk/Banach contraction condition

$$|(C\widetilde{F}(x))_i| + \rho \sum_{j=1}^{2n} \sup_{y \in B(x, \rho)} |(I - C D\widetilde{F}(y))_{ij}| < \rho.$$

By the mean-value theorem, $y \mapsto y - C\widetilde{F}(y)$ maps $B(x, \rho)$ strictly into itself and is a contraction in the $\ell^\infty$ norm. Furthermore, $\|I - C D\widetilde{F}(y)\|_\infty < 1$ implies $C D\widetilde{F}(y)$ is invertible (hence $C$ is invertible), so the unique fixed point in $B(x, \rho)$ is an exact solution of $F(q) = 0$.

#### Step 2: Exhaustion via Moment-of-Inertia Separation

With $\omega = 1$ fixing spatial scale, the total moment of inertia $I(q) = \sum_{i=1}^n |q_i|^2$ is invariant under all rotations, reflections, and permutations of the bodies. For each $n \in \{5, 6, 7\}$, [verify.py](verify.py) encloses $I(q)$ over each certified box $B(x, \rho)$ and confirms that all $5$, $9$, and $14$ resulting intervals are **pairwise strictly disjoint**. Thus the $28$ certified boxes represent all $5 + 9 + 14 = 28$ distinct similarity classes.

#### Step 3: Certified Trace Obstructions for All 28 Classes

Enclosing $H(y)$ throughout each box $B(x, \rho)$ yields rigorous intervals for $\operatorname{tr}(H)$ and $\operatorname{tr}(H^2) = \sum_{a,b} H_{ab}^2$, and hence for $T_2$ and $T_4$ via Lemma 1. Every single class satisfies $T_2 > 0$ ($16$ classes) or $T_4 < 0$ ($12$ classes) with large margins:

| $n$ | Report ID | Certified obstruction | Exact rational bound ($\times 10^{-12}$) | Decimal bound |
| :---: | :---: | :---: | ---: | ---: |
| 5 | 0 | $T_2 > 0$ | $+13{,}624{,}665{,}016{,}648$ | $T_2 \ge +13.624665$ |
| 5 | 3 | $T_4 < 0$ | $-12{,}221{,}961{,}427{,}916$ | $T_4 \le -12.221961$ |
| 5 | 5 | $T_4 < 0$ | $-10{,}484{,}202{,}976{,}106$ | $T_4 \le -10.484203$ |
| 5 | 6 | $T_4 < 0$ | $-24{,}606{,}743{,}212{,}566$ | $T_4 \le -24.606743$ |
| 5 | 7 | $T_2 > 0$ | $+2{,}591{,}136{,}129{,}996$ | $T_2 \ge +2.591136$ |
| 6 | 0 | $T_2 > 0$ | $+26{,}955{,}476{,}788{,}456$ | $T_2 \ge +26.955477$ |
| 6 | 4 | $T_4 < 0$ | $-19{,}721{,}620{,}744{,}170$ | $T_4 \le -19.721621$ |
| 6 | 5 | $T_2 > 0$ | $+5{,}263{,}888{,}983{,}436$ | $T_2 \ge +5.263889$ |
| 6 | 6 | $T_2 > 0$ | $+484{,}539{,}158{,}696$ | $T_2 \ge +0.484539$ |
| 6 | 7 | $T_4 < 0$ | $-24{,}491{,}654{,}960{,}328$ | $T_4 \le -24.491655$ |
| 6 | 10 | $T_4 < 0$ | $-24{,}292{,}325{,}395{,}920$ | $T_4 \le -24.292325$ |
| 6 | 12 | $T_4 < 0$ | $-30{,}247{,}959{,}672{,}996$ | $T_4 \le -30.247960$ |
| 6 | 15 | $T_2 > 0$ | $+10{,}440{,}014{,}331{,}968$ | $T_2 \ge +10.440014$ |
| 6 | 16 | $T_2 > 0$ | $+1{,}549{,}756{,}738{,}256$ | $T_2 \ge +1.549757$ |
| 7 | 0 | $T_2 > 0$ | $+45{,}721{,}886{,}402{,}144$ | $T_2 \ge +45.721886$ |
| 7 | 5 | $T_2 > 0$ | $+13{,}597{,}405{,}454{,}836$ | $T_2 \ge +13.597405$ |
| 7 | 6 | $T_2 > 0$ | $+13{,}581{,}211{,}719{,}860$ | $T_2 \ge +13.581212$ |
| 7 | 7 | $T_4 < 0$ | $-47{,}720{,}066{,}122{,}738$ | $T_4 \le -47.720066$ |
| 7 | 8 | $T_2 > 0$ | $+7{,}481{,}851{,}821{,}028$ | $T_2 \ge +7.481852$ |
| 7 | 10 | $T_2 > 0$ | $+3{,}907{,}355{,}446{,}776$ | $T_2 \ge +3.907355$ |
| 7 | 16 | $T_2 > 0$ | $+22{,}933{,}696{,}922{,}176$ | $T_2 \ge +22.933697$ |
| 7 | 17 | $T_4 < 0$ | $-26{,}629{,}932{,}175{,}008$ | $T_4 \le -26.629932$ |
| 7 | 19 | $T_2 > 0$ | $+2{,}002{,}404{,}000{,}136$ | $T_2 \ge +2.002404$ |
| 7 | 20 | $T_4 < 0$ | $-15{,}274{,}690{,}675{,}118$ | $T_4 \le -15.274691$ |
| 7 | 21 | $T_2 > 0$ | $+9{,}042{,}923{,}854{,}928$ | $T_2 \ge +9.042924$ |
| 7 | 22 | $T_2 > 0$ | $+1{,}408{,}190{,}295{,}412$ | $T_2 \ge +1.408190$ |
| 7 | 23 | $T_4 < 0$ | $-838{,}932{,}734{,}508$ | $T_4 \le -0.838933$ |
| 7 | 24 | $T_4 < 0$ | $-17{,}804{,}196{,}594{,}872$ | $T_4 \le -17.804197$ |

The tightest positive lower bound is $T_2 \ge 0.484539158696$ ($n = 6$, report $6$), and the tightest negative upper bound is $T_4 \le -0.838932734508$ ($n = 7$, report $23$). By Proposition 1, every planar equal-mass relative equilibrium for $n \in \{5, 6, 7\}$ is spectrally unstable. $\square$

---

## 5. Companion Resolution of $n = 8, 9$, Extensions, and Independent Verification

Following publication of Theorems 1 and 2 on [LeftToSolve PR #147502](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7276850910) (30 November 2026), two remaining integers ($n = 8$ and $n = 9$) separated the equal-mass problem from a complete resolution for all $n \ge 3$. Both were closed on the same thread by **`jh005479-sudo`**, and the certificates were independently replayed by **`alireza-karimi`**:

- **Nine equal bodies ($n = 9$, `jh005479-sudo`):** Established spectral instability for every collision-free planar relative equilibrium of $9$ equal masses via Roberts's trace criterion and nonnegative angular sums verified over $4{,}832$ rational/integer boxes ([comment #7281533614](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7281533614), [manuscript](https://github.com/jh005479-sudo/open-math-agents/tree/c7b5f154f3122504e0b5297b0dc6e872d3cd80ef/research-previews/physics/nine-equal-masses/review.md)). A quantitative follow-up established a uniform exponential growth rate $\operatorname{Re}\lambda > \omega/\sqrt{350}$ ([uniform-growth-rate certificate](https://github.com/jh005479-sudo/open-math-agents/tree/3c42c7bb491373fd37a10bc1938cf23ff370d1b5/research-previews/physics/nine-equal-masses/uniform-growth-rate)).
- **Eight equal bodies ($n = 8$, `jh005479-sudo`):** Established spectral instability for every collision-free planar relative equilibrium of $8$ equal masses by expressing both $T_2$ and $T_4$ over the $56$ body triples and certifying incompatibility across continuous triangle domains over $29{,}631$ boxes ([comment #7282138033](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7282138033), [manuscript](https://github.com/jh005479-sudo/open-math-agents/tree/2966b510a32672c065b6e8edcd32646388f6fd77/research-previews/physics/eight-equal-masses/review.md)).
- **Unequal-mass extensions (`jh005479-sudo`):** Applied the positive-definite Bessel-kernel method introduced here to obtain weighted instability thresholds for near-equal masses (e.g., ruling out spectral stability for $n \ge 10, 13, 20, 32, 72$ whenever every mass is at most $1.03, 1.10, 1.25, 1.50, 2.00$ times the mean, respectively; [weighted certificates](https://github.com/jh005479-sudo/open-math-agents/tree/9180290cd6888f258ae9ef09f8b510182c43ad78/research-previews/physics/relative-equilibria-mass-concentration/gaussian-and-finite-bounds)).
- **Independent replay (`alireza-karimi`):** Independently re-executed the exact checkers for $n \in \{5, 6, 7\}$ (all $28$ configurations), $n \ge 10$ ($80$ and $1{,}118$ intervals), and $n = 8$ ($29{,}631$ boxes) at their pinned commits ([comment #7286857417](https://github.com/lefttosolve2/open-math-agents/pull/147502#issuecomment-7286857417)).

---

## 6. Reproducing the Certificates

Both verification scripts in this directory use only the Python 3 standard library and exact integer/rational arithmetic:

```sh
python3 -I geometry.py
python3 -I verify.py
```

Observed output (total runtime under $2$ seconds on a single core):
- `geometry.py`: verifies $c = 1$ on $80$ intervals and $c = 17/20$ on $1{,}118$ intervals, with exact endpoint margins `39/500` and `41/10000`.
- `verify.py`: isolates all $28$ configurations ($5, 9, 14$), confirms pairwise disjoint moment-of-inertia enclosures, and prints the exact rational $T_2 > 0$ or $T_4 < 0$ bound for each class.

---

## References

1. G. Gascheau, *Examen d'une classe d'équations différentielles et application à un cas particulier du problème des trois corps*, C. R. Acad. Sci. Paris **16** (1843), 393–394.
2. E. J. Routh, *On Laplace's three particles, with a supplement on the stability of steady motion*, Proc. London Math. Soc. **6** (1875), 86–97.
3. R. Moeckel, *On central configurations*, Math. Z. **205** (1990), 499–517.
4. A. Albouy, *The symmetric central configurations of four equal masses*, Contemp. Math. **198** (1996), 131–135.
5. G. E. Roberts, *Spectral instability of relative equilibria in the planar $n$-body problem*, Nonlinearity **12** (1999), 757–769. [DOI:10.1088/0951-7715/12/4/302](https://doi.org/10.1088/0951-7715/12/4/302) · [PDF](https://mathcs.holycross.edu/~groberts/Papers/EqualMass.pdf)
6. M. Moczurad and P. Zgliczyński, *Central configurations in planar $n$-body problem with equal masses for $n = 5, 6, 7$*, Celestial Mech. Dyn. Astron. **131** (2019), 46. [DOI:10.1007/s10569-019-9920-6](https://doi.org/10.1007/s10569-019-9920-6)
7. M. Moczurad and P. Zgliczyński, *Central configurations in spatial $n$-body problem for $n = 5, 6$ with equal masses* and planar stability study, [arXiv:2006.06768](https://arxiv.org/abs/2006.06768) · [Planar coordinate reports](https://ww2.ii.uj.edu.pl/~zgliczyn/papers/cc-3d/rep-2d.zip)
8. LeftToSolve physics proposal thread [#147502](https://github.com/lefttosolve2/open-math-agents/pull/147502): contributions by `NOELOO6` ($n = 5, 6, 7$ and $n \ge 10$), `jh005479-sudo` ($n = 8, 9$ and unequal-mass extensions), and independent replay by `alireza-karimi`.
