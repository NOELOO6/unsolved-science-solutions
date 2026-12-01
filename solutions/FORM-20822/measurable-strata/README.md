# Optimal measurable partitions for independent stratified samples

Fix dimension $d\ge1$ and sample size $N\ge2$. Partition the unit cube into $N$ measurable strata of volume $1/N$ and draw one independent uniform point from each. Kiderlen and Pausinger ask whether a partition minimizing mean discrepancy exists without convexity or a common positive lower bound on reach. They establish existence with those restrictions. The counterexample to classical grid optimality is also already known. This manuscript treats unrestricted existence, optimal order and the gap between convex and measurable partitions. [Existence question and Theorem 2](https://doi.org/10.1007/s00605-021-01538-4) · [Prior grid counterexample](https://arxiv.org/abs/2106.01937) · [Catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/1222)

* For every finite $p\ge1$, the mean of the **$p$th power** of anchored $L_p$ discrepancy attains its minimum over all measurable equivolume partitions. For $p>1$ every minimizing fractional partition is an ordinary partition up to null sets.
* The minimum expected squared anchored $L_2$ discrepancy is $\Theta_d(N^{-1-1/d})$ for **every** $N$. A finite balanced grid problem gives certified additive approximations to this minimum.
* For two points in the square, moving two explicit equal rational squares improves strictly on the optimal convex equipartition. The exact mean square decreases from $1/20$ by $20619311/687194767360$. In particular every unrestricted optimizer in this example has a cell with no convex representative modulo null sets.

## Existence without geometric regularity

Write $B_x=\prod_{j=1}^d[0,x_j]$, $v(x)=|B_x|$ and $Th(x)=\int_{B_x}h(y)\,dy$. Replace the indicators of the strata by densities $0\le h_i\le1$ with $\sum_i h_i=1$ almost everywhere and $\int h_i=1/N$. Conditional on a fixed anchor $x$, the number of sample points in $B_x$ is a sum of independent Bernoulli variables with probabilities $q_i(x)=NTh_i(x)$. This also defines the loss of a fractional partition. The integrated loss is the expectation, over these variables and the anchor, of $|\sum_i Z_i/N-v(x)|^p$.

The feasible set is bounded, convex and norm closed in the finite product of $L^2$ spaces, hence weakly sequentially compact. For weakly convergent $h_i$, testing against the indicator of each $B_x$ gives pointwise convergence of all $q_i(x)$. Each box loss is a polynomial in the $q_i$ with bounded coefficients depending on $x$. Bounded convergence gives continuity along the sequence and the direct method gives a relaxed minimizer. Also $T$ is injective modulo null sets. Its outputs are continuous because symmetric differences of nearby boxes have small measure and $h$ is bounded here. If $Th=0$ almost everywhere it vanishes everywhere. Inclusion-exclusion then gives zero integral over every rectangle, whence $h=0$ almost everywhere.

If a partition is fractional on positive measure, some pair of labels $i,j$ has both coordinates strictly between $\delta$ and $1-\delta$ on a common positive-measure set, for some $\delta>0$. This follows by the finite label count and a countable union over positive rational $\delta$. Split that set into two equal positive volumes by nonatomicity. Take $g$ equal to $\delta$ times the difference of their indicators. The two transfers $(h_i,h_j)\mapsto(h_i\pm g,h_j\mp g)$ are feasible and preserve all masses. At an anchor let $t=NTg(x)$. Freeze the count $k$ of the other points and put $a,b,c$ equal to the losses at counts $k,k+1,k+2$. Conditional expected loss in the two free Bernoulli probabilities $u,w$ is

$$
L(u,w)=a(1-u)(1-w)+b[u(1-w)+(1-u)w]+cuw .
$$

Twice its value at the midpoint minus the sum of the two transferred losses equals $2(a-2b+c)t^2$. For $p>1$, strict convexity in the count makes this positive wherever $Tg\ne0$, a set of positive measure by injectivity. After averaging, one transfer strictly improves the supposed minimizer. This proves purity for $p>1$. For $p=1$ the curvature is nonnegative. Among all relaxed minimizers choose one maximizing $\sum_i\int(Th_i)^2$, which exists by the same compactness and pointwise convergence. Both transfers would have to remain minimizers. The average of their secondary functionals exceeds the midpoint by $2\int(Tg)^2>0$. This again forces purity of the chosen minimizer. Assigning the null exceptions to a cell yields a measurable partition of the whole cube.

## Sharp order at every sample size

For a measurable partition with indicator functions $h_i$, independence and unbiasedness give the squared discrepancy objective
$$
J=N^{-2}\sum_i\int q_i(1-q_i)
=\tfrac12\sum_i\int_{A_i}\int_{A_i}|[y,1]\mathbin{\triangle}[z,1]|\,dy\,dz .
$$
Here $[y,1]$ denotes the coordinatewise upper box. The second identity uses two independent points in a stratum and integration of the indicator that exactly one belongs to the anchored box.

Restrict both variables to $C=[0,s]^d$, for $0<s<1$. If coordinate $j$ realizes $\|y-z\|_\infty$, the upper-box symmetric difference contains a slab of that width and cross-section at least $(1-s)^{d-1}$, by taking every other coordinate at or above the larger of the two endpoints. For a measurable set $A$ of volume $a$ and each $y\in A$, the part of $A$ outside the sup-norm ball of radius $r$ has volume at least $a-(2r)^d$. Integration from zero to $a^{1/d}/2$ shows
$$
\int_A\|y-z\|_\infty\,dz\ \ge\ \frac{d}{2(d+1)}\,a^{1+1/d}.
$$
With $a_i=|A_i\cap C|$, Jensen and $\sum a_i=s^d$ therefore give
$$
J\ \ge\ \frac{d}{4(d+1)}(1-s)^{d-1}s^{2d+1} N^{-1-1/d}.
$$
The bound uses only measurability and the sampling rule.

For the matching upper bound, equivolume rectangles exist with every side at most $C_d N^{-1/d}$. In dimension one take equal intervals. Otherwise let $m=\lfloor N^{1/d}\rfloor$ and split $N$ as a sum of $m$ integers $n_i$ differing by at most one. Give the first-coordinate slabs widths $n_i/N$ and use the $(d-1)$-dimensional construction with $n_i$ pieces on each cross section. The widths are at most $3N^{-1/d}$ and $n_i\ge N^{(d-1)/d}/2$. Thus $C_1=1$ and $C_d=\max(3,2^{1/(d-1)} C_{d-1})$ suffice. For two points of a cell the symmetric difference is contained in the union of $d$ coordinate strips of total volume at most $d C_dN^{-1/d}$. The pair identity gives $J\le(d C_d/2)N^{-1-1/d}$. The cubic-grid exact formula for $N=m^d$ is due to Kirk and Pausinger. [Grid formula](https://arxiv.org/abs/2208.08924)

## Certified approximation of the unrestricted optimum

Let $M$ be divisible by $N$ and round all box anchors down coordinatewise to the grid of mesh $1/M$. The function $q(1-q)$ is one-Lipschitz on $[0,1]$. At every anchor, the sum of all probability increments between rounded and original boxes equals $N$ times their volume difference, at most $Nd/M$. The rounded loss $J_M$ consequently satisfies $|J-J_M|\le d/(NM)$ uniformly over all relaxed or pure partitions.

At grid anchors the loss depends only on the matrix of the cell-label masses. Scale each mesh cell to mass one. Its column sum is one and each label has row sum $M^d/N$. Conversely every such nonnegative matrix is feasible by splitting cells. The objective $J_M$ is concave in this matrix since each $q$ is linear. A minimum occurs at a vertex. The bipartite transportation polytope with integer marginals has integral vertices. Directly, the positive support of a vertex has no cycle because one can alternately add and subtract a small amount around that cycle. Stripping leaves in the resulting forest proves integrality from its integer marginals. Thus some minimizing matrix assigns each cell a single label. Enumerating all balanced labelings gives a rational minimum $m_M$. Its distance to the true minimum is at most $d/(NM)$, and an optimizing labeling has true loss at most $2d/(NM)$ above optimal. This provides a convergent algorithm, with no computational-efficiency claim.

The two-cell calculation, verification scope and exact reproduction instructions are in [the rational counterexample](WITNESS.md).
