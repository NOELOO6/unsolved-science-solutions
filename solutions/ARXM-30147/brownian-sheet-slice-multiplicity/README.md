# How many zeros or double points can one Brownian-sheet slice contain?

Let $B$ be the standard two-parameter Brownian sheet in $\mathbb R^d$, with independent coordinates of covariance $(s\wedge s')(t\wedge t')$. On the interior set
$$Z_s=\{t>0:B(s,t)=0\},\qquad
Y_s=\{(u,v):0<u<v,\ B(s,u)=B(s,v)\},\qquad s>0.$$
Khoshnevisan's Open Problems 1–3 ask about finiteness of $Z_s$ in dimensions 2 and 3, and dimension and finiteness of $Y_s$ in dimensions 4 and 5, simultaneously in $s$. We use the strict double-time convention of the paper's introduction. The merged catalogue audit identified the diagonal issue and the separate resolution of Problem 4. [Khoshnevisan, §8.1–8.2](https://arxiv.org/html/math/0510518v1#S8) · [Published paper](https://www.math.utah.edu/~davar/PPT/SLICES/SlicesFinal.pdf) · [Chen and Woessner on projections](https://doi.org/10.1007/s10959-024-01399-1).

The following assertions hold almost surely, simultaneously at all positive slice coordinates in the indicated dimension.

| Dimension | Answer |
| --- | --- |
| 2 | Some $Z_s$ contain an unbounded sequence of positive times. Such $s$ form a set of Hausdorff dimension one on every interval of positive length inside $(0,\infty)$. |
| 3 | Every $Z_s$ contains at most two times. |
| 4 | Every $Y_s$ has Hausdorff dimension at most zero. Slices with infinitely many double pairs, with their times tending to infinity, form a set of Hausdorff dimension one on every positive slice interval. |
| 5 | Every $Y_s$ contains at most two unordered double pairs, in the convention $u<v$. In particular every slice has Hausdorff dimension at most zero. |

Thus the finiteness answers change with dimension in each of the two questions. The infinite examples use successive time blocks on $(0,\infty)$, the domain in the questions. They do not determine the maximum multiplicity on a **bounded** time interval in the critical dimensions. The high-dimensional upper bounds do not assert that a slice with two hits exists. For comparison, the classical critical multiple-point theorems concern coincidences where all parameter points can vary; here the slice coordinate $s$ is shared by every time. [Dalang et al.](https://arxiv.org/abs/1009.0235) · [Dalang and Mueller](https://arxiv.org/abs/1303.0403).

## A simultaneous bound for configurations

Take $q$ distinct ordered positive times $t_1<\cdots<t_q$. Let $H$ be a fixed real matrix of row rank $a$. Impose $H(B(s,t_1),\ldots,B(s,t_q))^\top=0$ separately in each of the $d$ spatial coordinates. The set of solutions in the $(1+q)$-dimensional parameter space is almost surely empty if $1+q-da/2<0$, and otherwise has Hausdorff dimension at most $1+q-da/2$.

Indeed cover the interior domain by countably many compact boxes with times uniformly away from one another and zero, and $s$ bounded away from zero. At each parameter the vector of the $q$ sheet values in a single spatial coordinate is a scaled Brownian motion at the given times. Its covariance is uniformly positive definite, by its triangular factorization into independent time increments of variances $s(t_i-t_{i-1})$. Hence the $da$ constraints have uniformly bounded joint density on each box. The scalar field is uniformly Hölder of any order $\gamma<1/2$ on compact boxes, by Gaussian increment moments and Kolmogorov continuity. On the event that the Hölder constant of the constraints is at most $K$, any side-$\delta$ mesh cube containing a zero has a grid corner of constraint norm at most $C K\delta^\gamma$. The expected number of corners passing this test is at most $C_K\delta^{-1-q+\gamma da}$. Enlarge the separated box slightly if needed for boundary corners. For any dimension parameter $h>1+q-\gamma da$, expected dyadic $h$-contents of these covers are summable. This gives zero $h$-measure. If $1+q-\gamma da<0$, the unweighted expected counts themselves are summable and no zero is possible. Take countably many integer $K$ and $\gamma\uparrow1/2$. All patterns used below are countable in number, so their assertions share a single probability-one event.

Three distinct origin hits have $(q,a)=(3,3)$. For $d=3$ this gives $4-9/2<0$. A triple point has $(q,a)=(3,2)$, from two independent time differences. For $d=5$ its bound is $4-5<0$. Thus distinct double pairs in a five-dimensional slice have disjoint endpoints. Three such pairs have $(q,a)=(6,3)$, with bound $7-15/2<0$. These arguments prove both stated finiteness bounds.

For $d=4$, four times at the same value have $(q,a)=(4,3)$ and $5-6<0$. Therefore the two coordinate projections on $Y_s$ have fibers of cardinality at most two, simultaneously in $s$. Suppose now that some slice $Y_s$ has positive Hausdorff dimension. Take a compact piece supporting a probability measure $\mu$ with $\mu(B(x,r))\le C r^b$ for some $b>0$, by Frostman's lemma. Compact pieces suffice because the time domain is a countable union of separated compact rectangles and the equality condition is closed there. Both marginals are nonatomic by the finite fiber bound. For every $k$, almost every $k$-tuple under $\mu^{\otimes k}$ has all $2k$ endpoint times distinct, including across different coordinates of different pairs. The product mass bound on Euclidean balls gives Hausdorff dimension at least $kb$ to this full-measure set. At the single slice $s$ this set embeds isometrically by adjoining $s$ into the union of finitely many ordered configuration types with $(q,a)=(2k,k)$. Each has dimension at most $1+2k-4k/2=1$. Choosing $k>1/b$ gives a contradiction. This proves the zero-dimensional assertion of Problem 2 for $d=4$.

## Infinite multiplicity in the critical dimensions

[CRITICAL-HITS.md](CRITICAL-HITS.md) proves the opposite finiteness results using a common second-moment argument. A new time block intersects a compact set of possible slice coordinates in another positive-dimensional compact set with probability bounded below in terms of its energy. Conditioning at block endpoints allows retries. Nested nonempty compact sets give one slice with a hit in every successful block. Translating deterministic Cantor sets then gives dimension one for these exceptional slice coordinates.

The formal certificate checks the covariance determinant estimate for two white-noise rectangles and the parameter-count conclusions. The exact checker verifies the covariance lower bound and ranks of the coincidence patterns on rational grids. These finite checks support the estimates; the probability-one statements and the nested construction are proved in the two manuscripts.
