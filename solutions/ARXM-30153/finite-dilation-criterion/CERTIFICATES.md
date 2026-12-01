# Dual certificates, resolvents and a Hilbert-space example

## Tests containing only scalar inequalities

Keep the notation and finite dimensions of README. Let $H_{ji}$ be arbitrary test matrices, $\alpha_{ix},\beta_{jy}\ge0$. Use the real Hilbert–Schmidt pairing $[H,M]=\operatorname{Re}\operatorname{tr}(H^*M)$. For every choice of such coefficients for which the scalar-row and scalar-column inequality
$$ \sum_{i\le j}[H_{ji},b_j a_i]
 \le\sum_{i,x}\alpha_{ix}|a_i x|^p+\sum_{j,y}\beta_{jy}|y^*b_j|^q $$
holds for all $1\times r$ rows $a_i$ and $r\times1$ columns $b_j$, require
$$\sum_{i\le j}[H_{ji},M_{ji}]
 \le C^{p/2}\sum_{i,x}\alpha_{ix}+C^{q/2}\sum_{j,y}\beta_{jy}.$$
This criterion is equivalent to the primal test. To see it, take the convex cone of coordinate records from README, also allowing nonnegative slack on all cost coordinates. The cone is closed. In a convergent sequence its cost coordinates are bounded. Apply conic Carathéodory to the records and slack rays. Rescale at most $D$ records as in README; since the nets span, bounded nonnegative costs give bounded entries for all rescaled rows and columns. The slack entries are bounded too. Take a convergent subsequence. Separation from this closed cone now gives the displayed dual description, with nonnegative cost coefficients forced by the slack directions. A failure at any proposed constant has a finite-dimensional separating witness. Existence of some passing uniform constant still quantifies over all compressions and all grid sizes.

## Resolvent data instead of observed trajectories

For a bounded $C_0$ semigroup with generator $-A$ put $R_h=(I+hA)^{-1}$. The same best constant results if all observed blocks are replaced by $P_F R_h^{j-i}I_F$ on the dyadic grids. The generator test can therefore use a single resolvent and its powers per grid, including when a closed form for $T(t)$ is unavailable.

If a positive isometric dilation $T(t)=QU(t)J$ has component bounds $\sqrt C$, let $S_i$ be the sum of the first $i$ independent exponential random variables of mean $h$, $S_0=0$. On $L^p$ of this probability space with values in the dilation $L^p$, factor the $i$th input as $U(-S_i)J$ pointwise and the $j$th output as the expectation of $QU(S_j)$ acting pointwise. These are bounded by $\sqrt C$. Their product for $i\le j$ is $\mathbb E T(S_j-S_i)=R_h^{j-i}$ by independence, the semigroup law and the Laplace resolvent formula. Finite compression now works as for the original arrays.

Conversely apply the cyclic construction of README to the new arrays. For fixed dyadic $t$ and $k=t/h$ integer, $R_h^k x\to T(t)x$: the gamma time with shape $k$ has mean $t$ and variance $th$, so strong continuity and the uniform semigroup bound imply convergence in the expectation representation. Also $R_h^k$ is uniformly bounded in $h,k$ by that same bound. These facts allow the finite partition projections on the input and output to tend to identity even with $h\downarrow0$, by comparing to $T(t)x$. The wrapping error and smoothing proof are unchanged. Necessity and sufficiency at the same constant prove the assertion.

## Hilbert-space computation

For $p=2$ an alternative exact test for one finite triangular array is a positive semidefinite Gram completion. Introduce $2(n+1)r$ vector indices for the columns of $A_i$ and of $B_j^*$. Prescribe every block from the latter family against the former for $i\le j$ to be $M_{ji}$. Require each within-family diagonal $r\times r$ block to be $\preceq C I_r$. Feasibility is a finite semidefinite program. Any factors give such a Gram matrix; conversely a square root of the Gram matrix supplies exact factors with both norm bounds $\sqrt C$. This replaces all sphere nets at fixed array size. Increasing finite tests recover the optimal constant.

For example, on a complex Hilbert space take any bounded idempotent $P$, $R=2P-I$, and $T(t)=P+e^{it}(I-P)$. Then the optimal constant is exactly $\|R\|$. Necessity follows already at $t=\pi$ (or by dyadic approximation). For sufficient bounds put $G=(I+R^*R)/2$. Since $R^2=I$, $R^*GR=G$. Conjugation by $G^{1/2}$ thus turns $R$ into a unitary involution and the semigroup into a unitary group. The condition number of $G^{1/2}$ is $\|R\|$, since the largest and smallest singular bounds of $R$ are $\|R\|$ and $1/\|R\|$. To see explicitly that a *positive* isometric group costs no more, let $P'$ be the resulting orthogonal projection. The isometric embedding $x\mapsto [\theta\mapsto P'x+e^{i\theta}(I-P')x]$ into $L^2(\mathbb T;X)$ intertwines the transformed group with translation, and its adjoint is contractive. Identify the Hilbert fiber $X$ with a commutative $L^2$ space to obtain a positive translation group. Compose with the similarity maps and balance their norms. Nonorthogonal projections give arbitrarily large finite constants.
