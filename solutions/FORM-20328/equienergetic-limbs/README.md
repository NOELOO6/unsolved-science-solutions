# Subcubic equienergetic trees on arbitrary hosts

For every $n\ge107$ there are two trees on $n$ vertices of maximum degree three with equal adjacency energy and different spectra. Two explicit rooted trees of order 107 give a stronger replacement rule. Whichever tree is attached to any fixed vertex of any host, the characteristic polynomials have the same nonconstant ratio. Switching a limb preserves energy while changing the spectrum. In a uniformly random labelled tree on $n$ vertices, with probability tending to one the energy is shared by a family of at least $cn$ distinct spectra for some absolute $c>0$.

Gutman's first problem asks for a systematic construction. Brankov, Stevanović and Gutman previously exhibited finite chemical-tree pairs. Tang, Liu and Qin gave an infinite family of diameter four. Further short-diameter families were published in Applied Mathematics and Computation. Here the two templates can be inserted independently in arbitrary surroundings, including trees of unbounded diameter and bounded degree. The second problem asks for a general exact proof when numerical energies appear equal. [The certificate algorithm](CERTIFICATION.md) applies to any two finite simple graphs and gives an exact seven-vertex census. [Original problem](https://doi.org/10.22052/ijmc.2015.10844) · [Early chemical-tree examples](https://draganstevanovic.wordpress.com/wp-content/uploads/2012/09/v69-no7-05.pdf) · [2024 construction](https://match.pmf.kg.ac.rs/electronic_versions/Match91/n2/match91n2_485-488.pdf) · [Short-diameter families](https://doi.org/10.1016/j.amc.2024.129104)

## A local replacement

Write $P_T=\det(xI-A_T)$, $M_T=P_{T-r}$ at the distinguished root, and $g_T=M_T/P_T$. Joining the roots of $H,T$ by an edge gives $P_HP_T-M_HM_T$ by expansion at the bridge. Thus if $g_T=g_S$, the ratio $P_T/P_S$ persists under every attachment. In particular it persists under several replacements, with the ratios multiplied. The diagonal resolvent at a marked host root also remains the same. Apply the same determinant ratio to the root-deleted host, or, if the attachment vertex itself was deleted, use the product of the disconnected determinants.

Let $f_j=x^2-j$ and $F=x^4-3x^2+1$. The four elementary pairs in the table have equal root resolvents. Each string is a tree encoded by a pair of parentheses around its ordered list of children. The empty list is a leaf. The table gives both sides in the order used in the characteristic ratio.

| Switch | Left tree | Right tree | Ratio |
| --- | --- | --- | --- |
| U | `(((())(()))((((())))))` | `(((()()))(()((()))))` | $f_1/x$ |
| V | `(((()(()())))((()(()()))))` | `(()(()((())(()))))` | $x^2f_4$ |
| C | `(((()()))((((())))))` | `(()(()((()))))` | $xf_3$ |
| W | `(((()(()())))(((()()))((((()()))))))` | `(((((((()))))))((()(()))(((())))))` | $x^3 f_4/F$ |

Each row can be checked directly. For children $t_i$, the minor is $M=\prod_i P_i$, and the full polynomial is $P=xM-\sum_i M_i\prod_{j\ne i}P_j$. Check $M_LP_R=M_RP_L$ and $P_L\,\mathrm{den}=P_R\,\mathrm{num}$. Both sides have degree at most 35. The Lean certificate checks each equality at 40 integers. The accompanying Python program computes the polynomials themselves and independently recomputes all eight characteristic polynomials from adjacency-matrix traces.

A fifth pair comes from a degree-preserving transformation of $V$. At each vertex subdivide each child edge once and fill each vacant child position with one pendant leaf, using two child positions per old vertex. Call the tree $D(T)$. If $T$ has $m$ vertices, the $m-1$ subdivision vertices and $m+1$ new leaves give $3m$ vertices in total. The old root now has degree two and every other old vertex has degree three. With old and new vertices as the two parts, let $B$ be the adjacency block. Then $BB^t=3I+A_T-e_re_r^t$. Each old vertex contributes its degree on the diagonal, and two different old vertices share a new neighbor precisely when they were adjacent. With $y=x^2-3$, block elimination gives
$$P_{D(T)}(x)=x^m(P_T(y)+M_T(y)),\qquad
g_{D(T)}(x)=x\,\frac{M_T(y)}{P_T(y)+M_T(y)}.$$
These rational identities also follow by adding one to the root diagonal of $yI-A_T$. Consequently the transformed pair still has equal root resolvents and its ratio is $x^{13-9}(y^2(y^2-4))=x^4 f_3^2 f_5 f_1$.

## The two templates

Start with a path on seven vertices, rooted at its first endpoint. In order along the path attach by a single edge one tree from each of $D(V),W,U,C,C,V,V$. For the first template take the left sides in the first three positions and the right sides in the last four. For the other template reverse all choices. The two orders are
$$7+39+18+11+7+7+9+9=7+27+17+10+10+10+13+13=107.$$
Both have maximum degree three with room for an external edge at the root. Eliminating the branches gives identical root resolvents and characteristic ratio
$$\frac{x^4f_3^2f_5f_1\cdot(x^3 f_4/F)\cdot(f_1/x)}
{(xf_3)^2(x^2 f_4)^2}
=\frac{f_5 f_1^2}{F f_4}.$$
After cancellation the positive roots in the numerator have sum $\sqrt5+1+1$. Those in the denominator have sum $2+(1+\sqrt5)/2+(\sqrt5-1)/2=2+\sqrt5$, since $F=(x^2-x-1)(x^2+x-1)$. Both residual spectra are symmetric about zero. The nonconstant ratio therefore preserves the sum of absolute eigenvalues and changes the characteristic polynomial. This recovers the small spectral identity underlying the nine-vertex chemical-tree example while making it persist under arbitrary attachment.

For any $n>107$ use a host path of $n-107$ vertices and attach the chosen limb at an endpoint. More generally, attach $m$ limbs at distinct vertices of a path on at least $m$ vertices. Switching $j=0,\ldots,m$ of them gives $m+1$ distinct characteristic polynomials at identical energy. Distinct powers of the nonconstant ratio are unequal. This gives at least $1+\lfloor n/108\rfloor$ spectra at one energy for $n\ge108$, still with maximum degree three.

## A typical labelled tree

Fix the right template $S$, write $r=107$, and let $b$ be the number of its root-preserving automorphisms. Let $X$ count its pendant copies in a uniform Cayley tree on $[n]$, attached by one edge at the prescribed root. For $n>2r+1$, choosing ordered labels up to root automorphism, the external tree and the external endpoint gives
$$\mathbb E X=\frac{(n)_r}{b}\frac{(n-r)^{n-r-1}}{n^{n-2}}.$$
Distinct copies of fixed size $r<n/2$ are disjoint. The smaller sides of two edge splits in a tree are nested or disjoint unless their union is the entire vertex set, and equal-size nested sides are equal. A pendant copy determines its root from its unique external edge. On deleting two disjoint copies the remaining tree is connected. Each of the two external endpoints can be chosen independently there. Hence
$$\mathbb E[X(X-1)]=\frac{(n)_{2r}}{b^2}\frac{(n-2r)^{n-2r}}{n^{n-2}}.$$
The first moment is asymptotic to $\gamma n$ for $\gamma=e^{-r}/b$, and the second factorial moment to $\gamma^2n^2$. Thus $X/n\to\gamma$ in probability. Replacing zero through $X$ of the disjoint copies proves the claimed linear lower bound, for example with $c=\gamma/2$. This asymptotic statement gives a very small explicit constant.

For uniform **unlabelled** trees one can also obtain arbitrarily large fixed multiplicities with probability tending to one. For each fixed $m$ take the path with $m$ attached right limbs and adjoin an extra leaf at the path endpoint as its external attachment root. Schwenk's fixed-limb theorem implies this whole rooted pattern occurs as a limb of almost every tree. All $m$ switches take place strictly inside the pattern. This gives at least $m+1$ distinct spectra of equal energy. [Fixed-limb theorem and its history](https://arxiv.org/abs/1811.12344)

## Reproduction

Run `python3 -B check.py` for the two explicit trees and the exact graft tests. Run `python3 -B check.py --graphs` to print the two ordinary edge lists. The standalone `energy.py` reads a JSON array of two simple graphs with integer `n` and zero-based `edges` on standard input. It returns an exact comparison and a rational separating cut. The Lean file covers the switch identities, quartic factorization and attachment algebra. The probabilistic argument and general algorithm are proved in writing.
