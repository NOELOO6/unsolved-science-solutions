# A short-cycle lower bound for cubic-lattice dimer entropy

The close-packed cubic-lattice dimer entropy per site satisfies **$0.445062 \leq \ell_3 \leq 0.452130$**. The lower endpoint is the contribution here. It improves Yair Lavi’s $0.444775842629\ldots$ by more than $0.00028615$. The upper endpoint is Qidong He’s theorem. Épi reports a separate upper bound of $0.452010$. The exact entropy remains open. [LeftToSolve physics problem](https://github.com/lefttosolve2/open-math-agents/pull/145875) · [Lavi, Theorem 1.1](https://hexagonmath.org/pdf/2611.00227v1) · [He, upper bound](https://arxiv.org/abs/2607.28810) · [Épi, Appendix A.4](https://arxiv.org/html/2610.24944v1#A1.SS4)

A dimer covers two neighboring lattice sites. If an even box admits $M$ ways to cover every site exactly once, its entropy per site is the natural logarithm of $M$ divided by the number of sites. The limit as all sides grow is $\ell_3$. The proof below works on even periodic cubes of side at least 16, where all the short paths we count are distinct. Friedland and Peled identify the periodic limit with the ordinary box limit. [Friedland and Peled, §4](https://arxiv.org/abs/math/0402009)

## Entropy from paths around an edge

Fix a periodic cube $F$ with $N$ vertices and activity $t>0$. Each matching with $k$ edges has weight $t^k$. Write $Z_H$ for the sum of these weights on a graph $H$, $p$ for the probability that a vertex is covered, $q=p/6$ for the probability that a fixed edge is present, and $Q=q(1-q)$. For any even vertex set $V$ that admits a perfect matching, write

$$D(V)=t^{|V|/2} Z_{F-V}/Z_F.$$

This is the probability of seeing any one prescribed perfect matching on $V$. It has the same value for every such prescription.

For adjacent $s_0,s_1$, set $r=Q-t(1-p)^2$. The finite bipartite Heilmann–Lieb identity sums over simple paths $P$ from $s_0$ to $s_1$. After the direct edge has been removed, it gives $r=\sum_P D(V(P))^2$. Every term is nonnegative. Let $g_F$ be the entropy per site at density $p$ minus the six-regular tree entropy at the same density. Csikvári’s entropy identity and its endpoint values give

$$g'_F(p)=-\tfrac12\log(1-r/Q),\qquad
g_F(0)=0,\qquad g_F(1)=N^{-1}\log\mathrm{PM}(F)-\tfrac12\log(3125/1296).$$

Here $0\le r<Q$ and $p$ ranges over $(0,1)$ as the activity increases. Thus a lower bound on the path sum, integrated in $p$, gives a lower bound on the perfect-matching entropy. [Csikvári, *Matchings in vertex-transitive bipartite graphs*](https://doi.org/10.1007/s11856-016-1375-9) · [Lavi, equations (8), (12), (13)](https://hexagonmath.org/pdf/2611.00227v1)

## From a square to eight sites

Write $a=D(C)$ for the four sites of a unit square. Lavi’s reflection inequality is $a(1-2q+a)\geq q^2$. Let $A=q^2 h(q)$ be the positive root of the equality, where

$$h(q)=\frac{2}{1-2q+\sqrt{(1-2q)^2+4q^2}}.$$

Then $a\geq A$. Consider either a $2\times2\times2$ cube or a flat $2\times4$ rectangle of sites, denoted by $B$. Each splits into two reflected squares. Choose a fixed internal tiling of one square, and its reflection as the tiling of the other.

Bisect the even torus at the midplane of $B$ and the parallel midplane half a period away. Condition on which edges cross the two cuts. Each such edge is fixed by the reflection. Deleting its incident vertices leaves two reflected graphs with independent matching configurations. If $f$ is the conditional probability of the chosen tiling on the first square, then $\mathbb E f=a$ and $\mathbb E f^2=D(B)$. Two neighboring sites of that square touch the middle cut. The two crossing edges there are each present with probability $q$ and jointly with probability $a$, since they form opposite edges of a unit square. The event $f>0$ requires both crossing edges to be absent. Cauchy–Schwarz yields

$$D(B)\geq \frac{a^2}{1-2q+a}\geq\frac{A^2}{1-2q+A}=q^4 h(q)^3=:b.$$

The middle inequality holds because $s^2/(1-2q+s)$ is increasing in $s\geq0$. The final equality uses $A(1-2q+A)=q^2$. This reflection applies to either shape of $B$ for every activity.

## Six sites and their two unused vertices

Suppose a path occupies six vertices $V$ of $B$. Let $v,w$ be the other two, $e$ indicate whether they are adjacent, and $d_1,d_2$ count their respective neighbors outside $B$. In the geometries used below the outside neighbor sets are disjoint. Set $u=1/t$ and

$$m(e,d_1,d_2;u)=e+u+(d_1+d_2)\frac{u}{u+5}+d_1d_2\frac{u}{(u+5)^2}.$$

Then $D(V)\geq b\,m(e,d_1,d_2;u)$. To see this, let $H=F-B$. The ratio $D(V)/D(B)$ equals $t^{-1}Z_{F-V}/Z_H$. Extend matchings on $H$ in four disjoint ways, distinguished by the edges incident to $v,w$.

| Extension | Lower contribution to the ratio |
|---|---:|
| Leave both vertices uncovered | $1/t$ |
| Use their common edge, if present | $e$ |
| Match exactly one vertex to an outside neighbor and leave the other uncovered | $(d_1+d_2)/(1+5t)$ |
| Match both to outside neighbors | $d_1d_2\,t/(1+5t)^2$ |

Indeed, for a neighbor $s$ outside $B$, its degree in $H$ is at most five. Splitting according to the edge at $s$ gives $Z_H\le (1+5t)Z_{H-s}$. After any further vertex deletion the same degree bound holds. This proves the last two rows, including pairs of distinct outside neighbors.

## Which paths contribute

The reference edge together with each alternative simple path forms a cycle. Paths are counted from one fixed end of the edge to the other.

| Cycle and supporting box | Number | Lower bound on each $D(V)$ |
|---|---:|---|
| Four sites, unit square | 4 | $A$ |
| Six sites, unit cube, adjacent vertices omitted | 24 | $b\,m(1,3,3;u)$ |
| Six sites, unit cube, opposite vertices omitted | 8 | $b\,m(0,3,3;u)$ |
| Six sites, flat $2\times3$ rectangle extended to $2\times4$ | 12 | $b\,m(1,4,4;u)$ |
| Eight sites filling a unit cube or a flat $2\times4$ rectangle | 32 | $b$ |

The program enumerates simple paths of lengths 3, 5 and 7. It checks the supporting boxes, the unused vertices and all their outside neighbors. As a second count, a cube has 12 choices of an adjacent omitted pair and four choices of an opposite pair. In either case the remainder has one undirected six-cycle. Each cube edge occurs in six cycles of the first kind and two of the second, by edge symmetry. Four cubes contain the reference edge. A cube has six Hamiltonian cycles, four through each edge, giving 16 of the 32 eight-cycles. In a coordinate plane a $2\times k$ perimeter contains $2k$ edges. Its two orientations and translations give $2k$ occurrences through a fixed edge of that plane, hence $4k$ across the two planes containing the reference edge, for $k=3,4$.

## Rational integration and reproduction

Partition $p\in[0,1]$ into 65,536 equal cells. On a cell write $x\le q\le y$ and let $h_0\le h(x)$ be obtained by rounding the square root upward with integer square root arithmetic. The function $h$ is increasing here because its denominator decreases on $[0,1/6]$. For $x>0$ use

$$u_- = \frac{(1-6y)^2}{y(1-y)-4x^4h_0^2}\ \leq u\leq\ \frac{1-6x}{x}=u_+.$$

The left inequality follows from $u=(1-p)^2/(Q-r)$ and the four square terms. The denominator is checked positive. The right follows from $q=t(1-p) Z_{F-s_0-s_1}/Z_{F-s_0}\le t(1-p)$. In $m$, replace $u$ and $u/(u+5)$ by their values at $u_-$. The minimum of $u/(u+5)^2$ is attained at one of the two endpoints since its only interior critical point is a maximum.

Let $M$ be 32 plus the sum of the three six-site multiplicities times their respective squared lower bounds on $m$. A lower bound for $r/Q$ throughout the cell is

$$z=\frac{4x^3 h_0^2+M x^7 h_0^6}{1-x}.$$

The checker rounds $z$ downward, verifies $0\le z<1$, and uses the first six positive terms of $-\log(1-z)$ as a lower bound. It assigns the first cell a zero contribution. For the baseline $\tfrac12\log(3125/1296)$ it sums the first 20 positive terms of the inverse hyperbolic tangent series at $(3125-1296)/(3125+1296)$. Rounding downward at each indicated stage gives the claimed lower endpoint, uniformly in the side length. Passing to the limit proves the bound on $\ell_3$.

Run `python3 -I run.py` with the Python standard library. The last line supplies the exact rational endpoints. [Certificate program](run.py) · [Machine-readable claim](claim.json)
