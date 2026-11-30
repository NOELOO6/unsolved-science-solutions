# The leading coefficients for pure O-sequences of socle degrees four, five and six

Let $N_e(t)$ be the number of **distinct Hilbert vectors** $(1,h_1,\ldots,h_{e-1},t)$ of finite monomial divisibility ideals whose maximal monomials all have degree $e$. Thus $t$ is their number and the number of variables can vary. For fixed $e$, Question 5 asks for the asymptotics as $t\to\infty$. The survey gives $N_3(t)\sim(9/2)t^2$. The prior registry contribution established the order $\Theta_e(t^{e-1})$. [Migliore, Nagel and Zanello, §4 and Question 5](https://arxiv.org/abs/1204.5247) · [Earlier order bounds and codimension-19 example](https://github.com/Okidoki9903/unsolved-science/pull/483)

**Theorem.** The leading coefficients in the next three degrees are
$$N_4(t)\sim \frac{56}{3}t^3,\qquad N_5(t)\sim \frac{775}{6}t^4,\qquad N_6(t)\sim \frac{19159}{10}t^5.$$
The [degree-six proof](DEGREE6.md) uses additional pure-power constraints. In every fixed degree $e$ there is a positive leading coefficient. For the squarefree subclass its explicit value is
$$\frac{1}{(e-1)!}\prod_{i=1}^{e-1}\binom ei.$$
Consequently the limiting fractions of pure O-sequences realizable by a pure simplicial complex are $6/7$ and $25/31$ in degrees four and five. The limiting fractions of nonunimodal pure O-sequences in those degrees are $1/112$ and $1/620$, respectively. These proportions assign equal weight to distinct vectors of the specified type.

## Why the number of vectors is a volume

In coordinates $(t,h_1,\ldots,h_{e-1})$, disjoint variable sets give addition: the two ideals have just their degree-zero monomial in common. Include the zero vector to form an additive semigroup $S$. The same applies to its squarefree subclass. Every $h_i\le\binom ei t$ because each degree-$e$ monomial has at most $\binom ei$ degree-$i$ divisors (choose $i$ occurrences among its $e$ variable occurrences). Let $K$ be the closed convex hull of all normalized profiles $(h_1,\ldots,h_{e-1})/t$. It is compact.

Both semigroups generate the full lattice $\mathbb Z^e$. Take two squarefree $e$-sets meeting in exactly $j$ vertices, and compare with two disjoint $e$-sets. The type stays two. The coordinate differences up to sign are $\binom ji$ for $1\le i<e$. For $j=1,\ldots,e-1$ these vectors form a triangular integer matrix with diagonal one. A single facet then gives the missing type direction.

Here are the lattice details that turn feasible profiles into asymptotic counts. Take any finite family of generators containing these lattice witnesses, let $C$ be its real nonnegative cone and $S_0$ its integer semigroup. There is $b\in S_0$ with $b+(C\cap\mathbb Z^e)\subseteq S_0$. To see this, represent a lattice point by nonnegative real generator coefficients, subtract their floors, and observe that the finitely many possible integer remainders lie in the bounded sum of the half-open generator segments. Write every such remainder as $u-v$ with $u,v\in S_0$, and take $b$ equal to the sum of all the $v$'s. This proves the claimed inclusion.

The slice of $C$ at type one is the convex hull of the normalized finite family. Counting lattice points in its dilates gives its ordinary Euclidean volume times $t^{e-1}$, up to $o(t^{e-1})$. Translating by the fixed $b$ and reducing the type by its first coordinate preserves the limit. Taking finite hulls of volumes tending to $\mathrm{vol}(K)$ gives the lower bound. The upper bound counts all lattice points in $tK$. The lattice estimate follows from unit-cube Riemann sums, since bounded full-dimensional convex bodies have boundary of measure zero. In particular the feasible profiles omit only $o(t^{e-1})$ of the lattice points of $tK$. The same volume rule holds after intersecting with any fixed polyhedral region. This proves existence of a genuine leading coefficient, including $e=1$ with the usual zero-dimensional convention.

## Squarefree profiles in every degree

Write $b_i=\binom ei$ and put $h_e=t$. Every $i$-face of a pure squarefree complex extends within some facet to at least $e-i$ faces of size $i+1$. Each latter face has $i+1$ predecessors. Thus
$$0\le h_1/b_1\le h_2/b_2\le\cdots\le h_e/b_e=t.$$
The resulting normalized simplex has vertices $T_j$ ($1\le j\le e$), whose $i$th coordinate is zero for $i<j$ and $b_i$ for $i\ge j$, with the top coordinate suppressed.

Every $T_j$ is a limit of squarefree profiles. For primes $q\ge e$, fix $e$ distinct evaluation positions in $\mathbb F_q$. Use as facets the graphs, on these positions, of all polynomials over $\mathbb F_q$ of degree less than $j$. Their number is $q^j$. On any chosen $i$ positions there are $q^{\min(i,j)}$ restrictions, by interpolation for $i\le j$ and injectivity for $i\ge j$. Dividing the degree counts by $q^j$ gives $T_j$ in the limit. Therefore the simplex is the exact body, with volume $\prod b_i/(e-1)!$.

## Upper bounds from divisor filters

Order the maximal monomials and expose them successively. Within the divisor lattice of a newly exposed generator, its divisors not seen earlier form an upward-closed set: a previously seen multiple would already have supplied every divisor below it. The generator is new. Its exponent partition $\lambda=(\lambda_1,\ldots,\lambda_s)$ describes the finite box $\prod_j[0,\lambda_j]$ of divisor vectors. The increment of $(h_1,\ldots,h_{e-1})$ is the list of rank sizes of an upward-closed set in that box. The normalized profile is the average of these increments.

The following tables specify the resulting sharp polytopes. The ordinary nonnegative coordinates are $a,b,c$ or $a,b,c,d$, in increasing degree. In the bounds below it suffices to impose $a\ge0$, with the other lower bounds following from the displayed inequalities.

| Degree | Further inequalities | Vertices in addition to the squarefree thresholds |
| --- | --- | --- |
| 4 | $c\le4$, $2b\le3c$, $a\le b$, $a\le c$, $3a-2b+c\le4$ | $(2,2,2)$ |
| 5 | $d\le5$, $c\le2d$, $b\le c$, $a\le b$, $2a-b+d\le5$, $2a-b+c\le2d$, $8a-5b+2d\le10$ | $(2,2,2,2)$, $(3,4,4,3)$ |

Here is the finite proof procedure, fully implemented in `check.py`. For each partition start the filter list with the empty set. For every divisor $x$, adjoin to the list the unions $F\cup\uparrow x$ for all filters $F$ already on the list, identifying duplicate sets. This exhausts every upward-closed set since each is the union of its principal filters. Tabulate the rank counts of each and substitute in the displayed inequalities. This checks 259 filters across the five degree-four boxes and 8,811 across the seven degree-five boxes, including empty filters. For each table row intersect every independent set of $e-1$ bounding hyperplanes by Cramer's rule, retaining the points satisfying every inequality. This gives exactly the listed vertices. The polyhedra are bounded: in degree four $b\le3c/2$, and in degree five $a\le b\le c\le2d$.

All extra vertices are attained by single-monomial ideals. Use $x^3y$ in degree four, and $x^4y$, $x^3yz$ in degree five. Their divisor polynomials are products of $1+z+\cdots+z^{\lambda_i}$, with the formal indeterminate independent of the monomial variables. Together with the squarefree threshold limits, convexity gives the reverse inclusion. Thus the tables give the exact bodies.

The normalized simplex determinants (ordinary volume multiplied by $(e-1)!$) give $96+16=112$ in degree four and $2500+500+100=3100$ in degree five. In the latter calculation order the threshold vertices $T_1,\ldots,T_5$, with $T_5$ the origin, and denote the extra vertices by $U,V$ in table order. Cone from the origin to the four-vertex simplices $(T_1,T_2,T_3,T_4)$, $(T_1,T_3,T_4,V)$, and $(T_3,T_4,U,V)$. Equivalently, start with the threshold simplex and insert the extras by coning over each visible boundary facet. The code performs the second triangulation with rational arithmetic and checks both volumes.

## Nonunimodal vectors

In degree four the only possible valley is $b>c<1$ in the normalized coordinates since $a\le b$. At $0<c<1$ and $c<b\le3c/2$ the allowed range is $0\le a\le c$. The remaining inequality is automatic. This region has volume $\int_0^1 c(c/2)\,dc=1/6$.

In degree five $a\le b\le c$. The valley is $c>d<1$. After fixing $0<d<1$ and scaling the first three coordinates by $d$, their ranges become $1<c'\le2$, $0\le b'\le c'$ and $0\le a'\le\min(b',(2+b'-c')/2)$. The two inhomogeneous upper bounds are automatic here. Integrating over $b'$ gives $2c'-(c')^2/2-1$, with the split at $b'=2-c'$. Its integral over $1<c'<2$ is $5/6$. Integrating the scale factor $d^3$ from zero to one gives volume $5/24$. Hyperplanes of ties contribute zero limiting volume. Dividing by the respective whole volumes gives the asserted probabilities.

## Reproduction and scope

Run `python3 check.py` and `python3 degree6.py`. It enumerates divisor filters, obtains all rational vertices from the halfspaces, and triangulates by exact determinants. `Shadow.lean` checks the quartic filter inequalities, their additivity and the two quartic simplex determinants. The quintic and sextic calculations are reproducible in Python. The written argument supplies the saturation and the limiting constructions.

The squarefree overlap construction also supplies an elementary finite lower bound of $\binom{\lfloor t/2\rfloor+e-1}{e-1}$: use $\lfloor t/2\rfloor$ disjoint two-facet blocks with overlap choices $0,\ldots,e-1$, plus one isolated facet for odd $t$. Distinct multiplicities give distinct vectors by the triangular matrix above. This recovers the earlier growth exponent. The explicit constants and limiting bodies address the refinement left open by the prior contribution. The separate accepted result on shifted sums concerns another question in the same survey. [Earlier Question 5 solution](https://github.com/Okidoki9903/unsolved-science/pull/483) · [Shifted-sum result](https://github.com/Okidoki9903/unsolved-science/pull/717)
