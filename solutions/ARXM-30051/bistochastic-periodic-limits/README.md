# Computing the exact limiting cycle of a bistochastic quadratic operator

For every quadratic stochastic operator $V$ satisfying $V(x)\prec x$, the periodic limit of **each input** and its phases can be computed without iterating to convergence. In the interior, form one doubly stochastic matrix from the derivative at the barycentre. The limiting cycle is exactly that of this linear matrix on the same initial vector. The convergence to that cycle is geometric with a computable factor. Boundary inputs require a finite support calculation and a product of the corresponding face matrices. This gives a quantitative answer to Problem 13 of Ganikhodzhaev–Rozikov. [Problem 13, §10](https://arxiv.org/html/0902.4207v2#S10).

The qualitative observation that limit points form a periodic orbit follows from majorization and continuity and is already in the literature. Shahidi and Ganikhodzhaev establish low-dimensional interior periodicity restrictions and study particular operators. The results below identify the actual phase vectors from the initial data, give the sharp maximal interior period in every dimension and a geometric error bound, and handle boundary cycles whose periods need not occur in the interior. [Shahidi and Ganikhodzhaev, Theorems 3.3 and 3.5 and Remark 3.7](https://doi.org/10.1515/math-2016-0045) · [Ganikhodzhaev and Shahidi, characterization of quadratic bistochastic operators](https://arxiv.org/abs/0802.1100).

## Interior formula

Write $b=(1/m,\ldots,1/m)$ and $V_k(x)=\sum_{i,j}P_{ij,k}x_ix_j$ with symmetric coefficients. The matrix in column convention is

$$M_{ki}=\frac2m\sum_j P_{ij,k}-\frac1m.$$

Take the directed graph with edges $i\to k$ when $M_{ki}>0$. Its irreducible components are closed because $M$ is doubly stochastic. Split each into its usual Markov cyclic classes. The matrix sends these classes bijectively to their successors of the same size within each component. Let $\Pi$ average the coordinates within each cyclic class, and $p$ be the least common multiple of the component periods. Then for interior $x$,

$$V^n(x)-M^n\Pi x\longrightarrow 0.$$

The vectors $M^n\Pi x$ are periodic from the start. In particular initial masses on the classes determine both the limit points and the least period. Every class-constant probability vector is actually carried to the next by $V$ with no error. Thus the interior periodic points are exactly the class-constant interior vectors. The maximal interior period for this particular operator is $p$ (choose distinct positive coordinate levels on its classes); the sharp maximum among all operators on $m$ coordinates is Landau's function $g(m)$, the maximal order of a permutation of $m$ letters. Indeed the sum of the component periods is at most $m$, and a coordinate permutation attains the extremum.

## The quadratic identity behind the reduction

The same argument works for a map $W$ from one $q$-coordinate simplex to another, with $W(x)\prec x$. Use $b$ for the uniform point on either simplex in its own coordinates. Then $W(b)=b$. For a vector $v$ of sum zero, exactly

$$W(b+sv)=b+s Mv+s^2Q(v),$$

where $Q$ is homogeneous quadratic and $M$ agrees with the derivative on the sum-zero hyperplane and sends the uniform point to itself. For every allowable nonzero $s$, the vector $Mv+sQ(v)$ belongs to the convex hull of permutations of $v$: subtract $b$ and divide the permutahedron by $s$. This is valid for both signs of $s$. Taking $s\to0$ gives the same conclusion for $Mv$. In particular $Me_i\prec e_i$ (apply the preceding statement to $e_i-b$), so the columns are nonnegative and sum to one. Since $Mb=b$, rows also sum to one. The displayed coefficient formula is the tangent derivative extended by $Mb=b$; the identical formula with $m$ replaced by $q$ applies on equally sized faces.

**Block conservation.** Suppose subsets $S,T$ of equal size are routed by $M$ with $M^\top 1_T=1_S$. Then

$$\sum_{k\in T}W_k(x)=\sum_{i\in S}x_i\quad\text{for every }x.$$

For tangent $v$ with the entries on $S$ strictly greater than all entries outside it, the maximum of $\sum_{k\in T}z_k$ on the permutahedron of $v$ is $\sum_{i\in S}v_i$. The vector $Mv$ attains this maximum. Since $Mv+sQ(v)$ belongs to that permutahedron for both signs of small $s$, necessarily $\sum_T Q_k(v)=0$. This polynomial on the tangent space vanishes on a nonempty open set and therefore everywhere. The empty and full blocks satisfy the assertion directly. This proves conservation even away from the barycentre.

**Uniform linear component.** Fix an initial interior point, and put $\delta=q\min_i x_i$. Majorization ensures the minimum coordinate never decreases, including for different maps at successive steps. At each point $y=b+v$ of the orbit one can write

$$W(y)=\big[\delta M+(1-\delta)D_y\big]y$$

for some doubly stochastic matrix $D_y$. Indeed, if $y\ne b$ choose $s>1$ maximal with $b+sv$ in the simplex. Then $1-1/s=q\min_i y_i$. The vector $Mv+Q(v)$ is the convex combination of $Mv$ and $Mv+sQ(v)$ with weights $1-1/s,1/s$. The latter vector is a convex combination of permutations of $v$. Reduce the coefficient of $M$ to $\delta$ by mixing any excess into $D_y$. For $y=b$ the identity is immediate. The case $\delta=1$ is stationary.

## Error bound

Choose a multiple $L$ of $p$ for which $M^L$ is positive on each cyclic-class block. Such a power exists by finite Perron–Frobenius theory. Its Euclidean operator norm $\sigma$ on the space of vectors with class sums zero satisfies $\sigma<1$ (use $\sigma=0$ on the zero space). Indeed Jensen's square inequality is strict on a positive block unless all coordinates there coincide, and the unit sphere is compact. At every such block of $L$ iterations the product of the state-dependent matrices above expands as $\delta^L M^L+(1-\delta^L)D$, with $D$ doubly stochastic. By block conservation both the actual output and $M^L y$ have the same class sums as $y$, so $Dy$ also has those sums for $\delta<1$. Since $\|Dy\|_2\le\|y\|_2$, orthogonality of block averaging gives

$$\|(I-\Pi)Dy\|_2\le\|(I-\Pi)y\|_2.$$

The block of $L$ steps therefore contracts the residual by at most $\rho=1-\delta^L(1-\sigma)<1$. At intermediate times the residual cannot increase, because the total Euclidean norm cannot increase and the norm of the vector of block averages is unchanged by cyclic permutation. In particular

$$\|V^n x-M^n\Pi x\|_2\le \rho^{\lfloor n/L\rfloor}\|x-\Pi x\|_2.$$

This also proves the assertions about actual periodic points: a periodic residual cannot converge to zero unless it was zero throughout. Class-constant points stay class-constant by the norm and conservation argument.

## Boundary inputs

For a support $S$, the next support is **exactly** $F(S)=\{k:P_{ij,k}>0\text{ for some }i,j\in S\}$. This follows from nonnegativity and strict positivity on the support. Its size cannot decrease under majorization. Follow this finite map until a support repeats; it takes at most $2^m$ visited supports. Compute the probability vector for the finite prefix only. The eventual supports $S_0,\ldots,S_{h-1}$ are distinct and all have size $q$. Each map between these faces takes their uniform points to each other (the image has $q$ coordinates and is majorized by the uniform vector on $q$ coordinates). Hence the face version of the argument applies. The least positive coordinate on these moving supports is bounded below by the least coordinate at entry.

On one circuit let $M_i$ be the face matrices and $C=M_{h-1}\cdots M_0$. Compute the cyclic classes of $C$ and average the entry vector on those classes. This gives the phase at entry. Return phases after $k$ circuits are $C^k\Pi x$; the intermediate phases are obtained by applying the prefix products of the $M_i$. To justify the conservation used here, take a cyclic class $A$ for $C$. Its support under the successive $M_i$ cannot shrink (each is doubly stochastic), and its final support is the successor class of the same size. Thus every intermediate support has size $|A|$. Rows in each target are completely filled by the columns from the source, so no other source contributes. In particular the routed classes remain a partition, and the block-conservation lemma applies step by step. For a power $C^L$ positive inside each cyclic block, the error factor per $hL$ steps is $1-\delta^{hL}(1-\sigma)$ with $\delta=q\min_{S_0}x_i$ and $\sigma=\|C^L|_{\ker\Pi}\|_2$. This gives the predicted cycle on every face, including singleton faces. For example $V(x,y,z)=(y^2+2xz,z^2+2xy,x^2+2yz)$ has all interior orbits tending to the barycentre whereas its vertices cycle with period three, as in the cited paper.

An elementary family showing the positive-dimensional periodic limits uses two positions in each of three blocks. At each step mix two coordinate permutations with weights equal to sums of current coordinates. Both permutations send every block to its successor; one preserves internal positions and the other interchanges them. The barycentric matrix has two positive entries per column and mixes each cyclic block. All interior inputs converge to the three rotating original block averages, with least period three when those averages differ.

`limits.py` computes the limiting phase exactly from rational coefficients and an initial probability vector. Its `limiting_phase(P, x, n)` returns the actual transient vector when the requested time precedes entry into the support cycle. `check.py` verifies 288 linear permutation phases and 41 nonlinear interior, boundary and support-growth phases. `RadialRigidity.lean` verifies the two-sided support-functional identity, the radial interpolation and the residual contraction arithmetic. The Markov decomposition and nonlinear classification are proved above.
