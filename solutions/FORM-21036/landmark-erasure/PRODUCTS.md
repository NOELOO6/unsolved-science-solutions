# Rectangular grids and hypercubes

## An exact size bound for rectangular grids

Let $G=P_m\square P_n$ with $m,n\ge2$. For **any** budget $0\le k\le mn$ and failure probability $q$,
$$M_{P_m\square P_n}(k,q)=M_{P_{\min(m,k+2)}\square P_{\min(n,k+2)}}(k,q).$$
In particular the optimum at fixed budget is independent of both side lengths once they reach $k+2$. The computation on the right is explicit and finite as a function of $k$ alone. The following argument preserves which subsets of each installed configuration resolve the grid, so it preserves each coefficient in its reliability polynomial. This complements deterministic characterizations of minimal resolving sets. [Rectangular-grid minimal resolving sets](https://arxiv.org/abs/2609.35896)

A surviving set fails precisely when it is contained in at least one of the following sets.

* A full interior row or column.
* Two diagonally opposite closed vertex quadrants at a cut through the center of an elementary cell. Use both choices of opposite quadrants.

The axis lines are bisectors of points two unit steps apart. Each pair of opposite quadrants is the bisector of one elementary diagonal pair. For the other direction consider two vertices. If they differ in just one coordinate their bisector is an interior coordinate line or empty. Otherwise translate and reflect to give the pair coordinates $(0,0),(a,b)$ with $a,b\ge1$. At equal distances the coordinates clipped to $[0,a]$ and $[0,b]$ satisfy $x'+y'=(a+b)/2$. For an odd sum there are no lattice points. For an even sum choose $0\le i<a$, $0\le j<b$ with $i+j+1=(a+b)/2$, possible because the left side ranges over every integer from 1 through $a+b-1$. Points with both clipped coordinates at most $i,j$ are below that level, and those with both at least $i+1,j+1$ are above. Clipping preserves the side of each cut. The entire bisector therefore lies in the two opposite quadrants. The empty landmark set is accounted for by any of the listed obstructions.

On each coordinate axis retain the occupied coordinates of the **installed** set and the two boundary coordinates. There are at most $k+2$. An order-preserving embedding of these coordinates with endpoints fixed preserves membership of every surviving subset in some interior coordinate line and all the splits induced by cuts between coordinates. A cut in a gap either induces the same split as any other cut in that gap, or meets no new occupied coordinate. Thus resolving depends only on the two orderings and boundary incidences. Compress to the stated size (leave unused coordinates as needed), or embed the smaller grid's installation into the larger one. Both directions preserve reliability. Enumerate the $k$-subsets of that bounded grid and apply inclusion–exclusion to the complements of the displayed obstructions. This is the formula implemented by `grid_best`.

For example, at $k=2,3,4$ the optimum is realized by choosing $k$ corners, with an adjacent pair for $k=2$. Two landmarks resolve precisely when they are corners on a common side. One can also read this off from the four elementary diagonal pairs near the four corners, or use the known metric-basis characterization. Thus the maximum numbers of resolving pairs are respectively 1, 2 and 4 (the four adjacent pairs form a four-cycle). Every triple of the four corners resolves. No singleton resolves, so these corner choices attain the upper bounds separately at each survivor cardinality. [Grid metric bases](https://www.researchgate.net/publication/265729891_Minimum_weight_resolving_sets_of_grid_graphs)

## Exact coordinate search on the cube

Write landmarks of $Q_d$ as the rows of a sign matrix $A\in\{-1,1\}^{k\times d}$, with entries $1-2s_j$. The distance difference between two cube vertices is, up to an overall sign, a row of $A$ dotted with their ternary difference $z\in\{-1,0,1\}^d$. Conversely every such difference is realizable. Thus a surviving row set $I$ resolves precisely when the restricted columns of $A_I$ have distinct subset sums. For each nonzero ternary vector up to sign, take the cut $\{i:(Az)_i\ne0\}$. The inclusion–exclusion formula in the main manuscript evaluates $R_A(q)$ exactly.

For $k>0$ translate the first landmark to zero, which negates entire columns as needed. Its row is now all positive. A repeated column prevents resolution even before any failures. Enumerate the $d$-subsets of the $2^{k-1}$ sign columns with first entry positive. Reject candidates having repeated rows, since only one sensor per vertex is allowed; then take the maximum reliability, with value zero when no resolving candidate exists. Reordering coordinates is a cube isometry. This gives an exact formula using at most $\binom{2^{k-1}}d$ matrices, independent of vertex labels and valid for all $d,k$. The routine `cube_best` implements it. The classical connections between deterministic cube landmarks and coin weighing are due to earlier work. [Cáceres et al.](https://users.monash.edu/~davidwo/papers/MetricDimension-SJDM07.pdf) · [Further cube constructions](https://arxiv.org/abs/2012.00396)

## Cube asymptotics at fixed confidence

Fix $p,q\in(0,1)$. Logs in this section are base two. The probabilistic metric dimension obeys
$$2\ \le\ \liminf_{d\to\infty}\frac{(1-q)\log d}{d}\dim_p(Q_d,q)
\ \le\ \limsup_{d\to\infty}\frac{(1-q)\log d}{d}\dim_p(Q_d,q)\ \le\ 2\log 3.$$
For the lower bound use the classical deterministic cube dimension $\beta(Q_d)=(2+o(1))d/\log d$ and the necessary survivor count. If the mean $(1-q)k$ is below $(2-\epsilon)d/\log d$ the binomial upper tail beyond $\beta$ tends to zero. [Deterministic asymptotic and references](https://users.monash.edu/~davidwo/papers/MetricDimension-SJDM07.pdf)

For the upper bound choose $k$ distinct uniformly random landmarks. Conditional on $Z\ge l\ge1$ survivors, for any fixed nonzero ternary vector of even weight $t$, each random sign row annihilates it with probability $b_t=2^{-t}\binom{t}{t/2}$. Sampling without replacement makes the probability that all survivors do so at most $b_t^l$. An odd weight cannot be annihilated by any row. There are $2^{t-1}\binom dt$ signed differences up to sign of weight $t$. Hence some installation has failure probability at most
$$\Pr(Z<l)+\sum_{2\le t\le d,\ t\ \mathrm{even}} 2^{t-1}\binom dt\,b_t^l.$$

Take $l=\lceil(2\log3+\epsilon)d/\log d\rceil$. For $t\le d/(\log d)^2$ the number of terms counting multiplicity is $2^{O(d\log\log d/(\log d)^2)}$, by $\binom dt\le(ed/t)^t$. Here $b_t\le1/2$, so the contribution vanishes. For larger $t$, $b_t=O(t^{-1/2})$ by the central-binomial bound, and the number of signed differences is at most $3^d$. Their contribution is at most $2^{d\log3-l(\frac12\log d-O(\log\log d))}$, which also vanishes. Taking $k$ with $(1-q)k\ge(1+\epsilon)l$ makes the first tail vanish. Letting $\epsilon$ tend to zero proves the upper bound. These bounds leave an interval for the leading constant at a positive erasure rate.
