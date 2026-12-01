# The sharp fraction for every sufficiently large even edge count

Fix petal size $d$ and core size $q\ge1$ with $q\mid d$. For **every sufficiently large even** $\ell$, among all binary edge labelings at the spanning order $n=d\ell+q$, the smallest fraction of zero-sum sunflowers is exactly $q/n$. In particular both residue classes omitted by the elementary cyclic constructions are included for all sufficiently large sizes. The threshold may depend on $d/q$.

Call an order $v$ admissible for a petal size $h$ if for each of its $v$ points there is a spanning sunflower with that point as its one-element core, and every $(h+1)$-edge occurs evenly often across all these sunflowers. We use orders $v\equiv1\pmod {2h}$ so the edge count per sunflower is even. By the odd-family argument of the main manuscript such a certificate gives the exact $1/v$ fraction, attained by marking one vertex.

**Composition.** Suppose a pairwise balanced design on $v$ points has blocks of admissible sizes for $h$, with each pair of distinct points lying in exactly one block. Put an independent copy of the certificate on each block. For each point $x$, take the union of the local sunflowers centered at $x$ on all blocks containing $x$. These blocks partition all points other than $x$ after $x$ is removed. Hence their petals give one spanning sunflower centered at $x$. For each edge, the total number of occurrences is a sum of the even local counts. This proves admissibility of $v$.

Set $K=\{2h+1,8h+1,10h+1\}$. All three orders are admissible by the elementary construction with $m=1,4,5$. Wilson's existence theorem for index-one pairwise balanced designs asserts that for fixed $K$ every sufficiently large $v$ has such a design provided $\alpha=\gcd_{k\in K}(k-1)$ divides $v-1$ and $\beta=\gcd_{k\in K} k(k-1)$ divides $v(v-1)$. Here $\alpha=2h$, and in fact $\beta=2h$. Dividing the three block products by $2h$ gives $u=2h+1$, $b=4(8h+1)$, $c=5(10h+1)$. The identity $7u-2b+c=4$ and oddness of $u$ imply their gcd is one. Equivalently $(1-2h+7h^2)u-2h^2 b+h^2 c=1$. Both divisibility tests thus hold for every $v\equiv1\pmod {2h}$. Apply composition and lift every point to a $q$-set with $h=d/q$, $v=1+h\ell$. After a uniform relabeling this gives the lower fraction $1/v=q/n$; marking a single original vertex gives equality. [Wilson, existence theorem](https://www.sciencedirect.com/science/article/pii/0097316575900679) · [Wilson, PBD closure and congruences](https://ir.cwi.nl/pub/13078/13078D.pdf)

**Explicit small and infinite families.** When $p=2h+1$ is a prime power, take all affine lines of $\mathbb F_p^r$. Their $p$ points support the $m=1$ certificate, and every two points determine one line. Thus every $v=p^r$, $r\ge1$, works, with $m=(1+p+\cdots+p^{r-1})$. For even $h$, $p\equiv1\pmod4$, so the exponents $r\equiv2,3\pmod4$ supply explicit examples in each previously missing congruence class. The same reasoning applies to any admissible prime-power line size. The checker constructs and audits every global sunflower in concrete affine planes and a three-dimensional affine space, including every individual edge's multiplicity. For $q\nmid d$ the fixed-core lower bound in the main manuscript likewise extends to every sufficiently large even $\ell$, using any $g\mid\gcd(q,d)$ and the preceding proof at $h=d/g$. Sharpness is asserted for $q\mid d$.

## No exceptions when each petal has twice the core size

For $d=2q$ the fraction is exactly $q/n$ for **every** even $\ell\ge2$. It suffices to obtain the one-core certificate at every $v=4m+1$, $m\ge1$. The PBD existence result in Theorem 4.1 of the linked paper supplies a design with block sizes from $\{5,9,13,17,29,49\}$ for all such $v$ except possibly $33,57,93,133$. Thus only ten explicit orders need be considered, independently of $v$. [Theorem 4.1, §4](https://cs.uwaterloo.ca/~dstinson/papers/J101.pdf) · [Earlier PBD closure result](https://www.sciencedirect.com/science/article/pii/0012365X81901424)

The orders $5,17,49,33,133$ respectively have $m=1,4,12,8,33$ and follow by the Skolem construction in the main manuscript. Order $13$ is the $m=3,d=2$ certificate already in the original checker. For each of $29,57,93$, set $m=(v-1)/4$ and take center graph distances $1,\ldots,m-1,m+1$. The file [exceptional_orders.py](exceptional_orders.py) supplies one perfect matching of the remaining $2m$ nonneighbors of zero with one pair of each chosen distance. Translating this matching exactly as in the main construction gives the required certificate. The file verifies both the difference property and every edge and centered star in the resulting design.

Order nine uses a noncyclic certificate. In the following row indexed by $w$, each pair $ij$ denotes the triangle $\{i,j,w\}$ rooted at **both** $i$ and $j$. Add these two triangles for every row, counting each triangle at its indicated two roots.

| $w$ | Pairs |
| --- | --- |
| 0 | 45, 67 |
| 1 | 25, 46 |
| 2 | 17, 34 |
| 3 | 26, 57 |
| 4 | 01, 28 |
| 5 | 03, 18 |
| 6 | 08, 13 |
| 7 | 02, 38 |
| 8 | 47, 56 |

At each point its four rooted triangles partition the eight other points into four pairs. Every triangle entry occurs twice overall. This proves admissibility of order nine and completes the ten orders. PBD composition proves the assertion for one-core stars, and the group lift of the main manuscript gives it for arbitrary $q$ with $d=2q$.

## Every petal-to-core ratio for four or six edges

For $q\mid d$ the fraction $q/n$ is sharp for **all** even edge counts through ten, at every ratio $h=d/q$. The cases $\ell=2,8,10$ and odd $h$ already follow from the cyclic theorem. For $\ell=4,6$ and even $h$ we extend two finite starters by a repeatable insertion of a consecutive interval.

At $m=2$, begin at $h=4$, $v=17$, with distances $S=\{1,4\}$ and the pairs $(2,15),(3,7),(5,6),(8,9),(10,14),(11,12)$. Insert $t$ intervals of length eight just before position 8, shifting old positions at least 8 up by $8t$ and increasing the modulus by $8t$. The pair $(2,15)$ still has cyclic distance four across zero. Every other pair lies wholly to one side of the insertion, so keeps its distance. In each new interval use, in coordinates starting at zero, $(0,4),(1,5),(2,3),(6,7)$. This adds two occurrences of each distance and covers each new position once. The excluded positions remain exactly $0,\pm1,\pm4$ under the new modulus. This gives a starter for $h=4+2t$, and $h=2$ was supplied by the nine-point construction.

At $m=3$, begin at $h=2$, $v=13$, with $S=\{1,2,4\}$ and $(3,5),(6,10),(7,8)$. Insert intervals of length twelve just before position 6. All old pairs are internal to one side and every neighbor $\pm s$ remains in its correct position. Pair each new interval by $(0,4),(1,5),(2,3),(6,8),(7,9),(10,11)$. This supplies two of each required distance and gives every $h=2+2t$. Translating the matchings and applying the group lift prove the claim at arbitrary $q\mid d$.
