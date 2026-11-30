# One point whose projections strongly expose two compact convex sets

Andrew Eberhard asked whether two nonempty compact convex sets in a Hilbert space have a common point of observation $x$ with the following property. For each set $C_i$, its nearest point $p_i$ is strongly exposed by the normal $x-p_i$. The answer is **yes** for norm-compact sets. In fact the same $x$ works for any finite family, and each exposing functional has a quadratic lower bound on its support gap. [Bùi, Lindstrom and Roshchina, VADU 2018, §4](https://arxiv.org/pdf/1806.01163) · [Published version, §5](https://doi.org/10.1007/s10957-018-1399-x)

## Theorem

Let $C_1,\ldots,C_m$ be nonempty norm-compact subsets of a real Hilbert space, with $1\le m<\infty$. Fix any $v\in H$ and $c>1$. There are points $p_i\in C_i$ such that, for $x=v+c\sum_jp_j$ and every $y\in C_i$,
$$\langle x-p_i,p_i-y\rangle\ \ge\ \frac{c-1}{2}\|y-p_i\|^2. \tag{1}$$
Consequently $p_i$ is the unique nearest point to $x$ in $C_i$ and is strongly exposed there by $y\mapsto\langle x-p_i,y\rangle$. The vectors $x-p_i$ can all be made nonzero whenever $H$ has a nonzero vector. For convex sets the corresponding supporting hyperplanes cut out precisely the singleton faces $\{p_i\}$.

## Proof

On the finite product of the compact sets maximize the continuous functional
$$F(z_1,\ldots,z_m)=\frac c2\left\|\sum_j z_j\right\|^2-\frac12\sum_j\|z_j\|^2+\left\langle v,\sum_jz_j\right\rangle.$$
Choose one maximizer $(p_1,\ldots,p_m)$ and write $S=\sum_j p_j$. If the $i$th component is replaced with $y=p_i+d\in C_i$, the exact change is
$$F(p_1,\ldots,y,\ldots,p_m)-F(p_1,\ldots,p_m)
=\langle v+cS-p_i,d\rangle+\frac{c-1}{2}\|d\|^2.$$
The replacement stays in the product. Its change is at most zero, proving (1) simultaneously in every coordinate. The positive quadratic term is what forces a unique exposed point even when a set has flat faces.

For the distance claim, expand around $p_i$ and use (1) to obtain
$$\|x-y\|^2-\|x-p_i\|^2
=\|y-p_i\|^2+2\langle x-p_i,p_i-y\rangle
\ \ge\ c\|y-p_i\|^2.$$
For the strong-exposure claim, the value of the functional at $p_i$ is its supremum on $C_i$. If the values at $y_n\in C_i$ approach that supremum, (1) bounds $\|y_n-p_i\|^2$ above by $2/(c-1)$ times the gap, hence $y_n\to p_i$ in norm. These two implications also apply to nonconvex compact sets. For a complex Hilbert space use its underlying real inner product.

Finally choose $R$ with $\|z\|\le R$ on every set. Taking $\|v\|>(cm+1)R$ gives $\|x-p_i\|\ge\|v\|-(cm+1)R>0$ for all $i$, including singleton sets. This ensures that the exposing normals define proper hyperplanes. In the zero-dimensional ambient space, every nonempty set and projection is the sole point and the functional strong-exposure condition is immediate.

## Verification

For the two-set conjecture take $m=c=2$. The Lean theorem `CommonProjection.simultaneous` quantifies over arbitrary nonempty compact subsets of a real inner-product space and every $v$. It obtains a maximizing pair by compactness, proves (1) for both factors and constructs the same $x$ for both inequalities. The companion theorem `distance_gap` proves the squared-distance bound with factor two. The sequence argument, nonzero-normal choice and finite-family extension are given above. Only norm compactness is used for attainment of the maximum. [Lean proof](CommonProjection.lean)
