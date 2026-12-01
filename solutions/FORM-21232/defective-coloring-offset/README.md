# Sharp defective-coloring sums reduce to a bounded graph

For a positive integer $k$ write $s=k+1$. The number $\chi_k(G)$ is the least number of colors for which every monochromatic induced graph has maximum degree at most $k$. Let $F_k(n)$ be the largest $\chi_k(G)+\chi_k(\bar G)$ over triangle-free graphs on $n\ge1$ vertices. We prove that, for each fixed $k$, **one computable integer $A_k$ determines the entire tail**,

$$F_k(n)=\left\lceil (n+A_k)/s\right\rceil \qquad(n\ge N_k).$$

We give explicit $N_k$, a finite formula valid even below it, and an exact sharp bound at every order on graphs of sufficiently large odd girth. In particular for defect two and odd girth at least 13, the star gives the exact maximum at every order. The unrestricted numerical value of $A_2$ is left to the finite extremal calculation. The published defect-one theorem and the earlier bipartite site submission are credited below.

## Packing the complement colors

Call a set $U$ profitable if $|U|>s$ and $\Delta(\bar G[U])\le k$. Define $B(G)$ to be the maximum of $\sum_U(|U|-s)$ over vertex-disjoint profitable sets, allowing the empty collection. Equivalently a set of size $s+j$ is profitable if its minimum degree in $G$ is at least $j>0$. Define $a(G)=s\chi_k(G)-B(G)$, with $a(\varnothing)=0$.

**Packing identity.** For any nonempty graph on $n$ vertices, adding $z\ge0$ isolated vertices gives

$$\chi_k(\overline{G\sqcup I_z})=\left\lceil(n+z-B(G))/s\right\rceil.$$

Any color class larger than $s$ avoids the new isolated vertices, since each such vertex is universal in the complement. These large classes give a packing, so $q$ colors cover at most $sq+B(G)$ vertices. Conversely assign one color per block in an optimal packing and partition the remaining vertices arbitrarily into sets of at most $s$. This attains the ceiling. Adding isolated vertices preserves $\chi_k(G)$, and therefore preserves $a(G)$. In particular the sum at order $n$ is $\lceil(n+a(G))/s\rceil$. For the star on any $n\ge s+1$, $a=2s-1$. Its complement consists of a clique and an isolated vertex. For $1\le n\le s$ both color numbers are one.

## Why every improvement on the star has a bounded witness

Let $t=\chi_k(G)$. In any graph of maximum degree less than $s j$, a partition into $j\ge1$ colors minimizing the number of monochromatic edges has monochromatic degrees at most $k$. A vertex with at least $s$ neighbors of its own color would have fewer neighbors in some other color and could move there. In a triangle-free graph the open neighborhood of any vertex is independent. Thus if $t\ge3$, deleting a maximum-degree vertex and its neighbors leaves a graph of defective chromatic number at least $t-1$. Otherwise color the neighbors with one new color and put the vertex into an existing color of the remainder. The empty remainder also gives a two-coloring. Since $t=2$ needs at least $s+1$ vertices, induction yields the known minimum-order bound

$$|V(G)|\ge s\binom t2+t-1 \qquad(t\ge2).$$

Take a maximal collection of $p$ vertex-disjoint stars $K_{1,s}$ in $G$. Each is profitable with bonus one, and their removal leaves maximum degree at most $s-1$. Their union of $(s+1)p$ vertices therefore needs at least $t-1$ colors. For $t\ge3$ this gives

$$(s+1)p\ge (t-2)\left(s(t-1)/2+1\right).$$

If $t\ge 2s+3$ this forces $B(G)\ge p>s(t-2)$, hence $a(G)\le2s-1$. If $t=2$, there is at least one such star; if $t=1$, $a(G)\le s$. Thus **every strict improvement** has $3\le t\le2s+2$ and $B(G)\le s(t-2)\le2s^2$. This also gives an explicit small upper bound on the offset by maximizing $st-\lceil(t-2)(s(t-1)/2+1)/(s+1)\rceil$ over those $t$, together with $2s-1$. [Achuthan, Achuthan and Simanihuruk on minimum order](https://doi.org/10.1016/j.disc.2010.08.013)

Write $h=\lfloor(s+1)/2\rfloor$. From $h$ disjoint three-vertex paths one can form a profitable set of size $s+1$. When $s+1=2h$ take an edge from each path. When $s+1=2h+1$ take one entire path and an edge from each other path. Every selected vertex has a neighbor inside the set. So a graph with $B(G)\le2s^2$ has fewer than $h(2s^2+1)$ disjoint three-vertex paths. Remove the vertices $X$ of a maximal such packing. Then $|X|\le x=3h(2s^2+1)$, and every component of $G-X$ is a vertex or an edge.

Group these components by their isomorphism type with named neighbors in $X$. There are at most $2^x+4^x$ types, since each endpoint has one subset of $X$ as its neighborhood. Keep at most $kx+1$ copies per type. Let the resulting induced graph be $H$. Every $k$-defective coloring of $H$ extends to $G$. Among the retained copies of a truncated type, at most $k|X|$ can use a monochromatic edge to $X$, since the total monochromatic degree at vertices of $X$ is at most $k|X|$. Copy the coloring of a retained component with no such edge onto each omitted copy. This creates no additional monochromatic edges at $X$, and distinct copies have no mutual edges. Hence $\chi_k(H)=t$. Every profitable packing in $H$ is still profitable in $G$, so $a(H)\ge a(G)$.

**Finite formula.** Put $N_k=x+2(kx+1)(2^x+4^x)$. For $n\ge s+1$ take the maximum of $2s-1$ and the numbers $a(H)$ for all nonempty triangle-free graphs $H$ of order at most $\min(n,N_k)$. Call this integer $A_{k,n}$. Then

$$F_k(n)=\left\lceil(n+A_{k,n})/s\right\rceil.$$

The preceding construction bounds the offset of every graph. Conversely each candidate is realized at order $n$ by padding its core with isolated vertices, or by the star itself. The enumeration is finite with a size bound depending only on the defect. For $n\ge N_k$ it gives a constant $A_k$ and the exact recurrence $F_k(n+s)=F_k(n)+1$. A single graph padded with isolates attains all those maxima. In particular any failure of the star formula at any order implies a failure by order $N_k+s$: choose an order in that range that distinguishes the two ceilings and pad a bounded witness to it. The bound is intended for a finiteness proof.

## Exact maximum when short odd cycles are excluded

**Theorem.** For $k\ge2$, if every odd cycle in $G$ has length at least $s(s+1)$, then $a(G)\le2s-1$. Among all such graphs the sharp sum is $2$ for $n\le s$ and $2+\lceil(n-1)/s\rceil$ for $n\ge s+1$. The class includes bipartite graphs and graphs of arbitrarily long odd girth. For $k=2$ the first allowed odd length is 13.

On vertex-disjoint induced parts, colors can be kept disjoint and profitable packings combined. Consequently $a(G)\le a(G[U])+a(G-U)$. If $G$ is nonbipartite, a shortest odd cycle is induced, since a chord produces a shorter odd cycle. On its $L$ vertices $\chi_k=1$ since $k\ge2$. Split off $s$ consecutive groups of $s+1$ vertices, each inducing minimum degree at least one. Its packing bonus is at least $s$, so removing the cycle does not reduce the upper bound. Repeating leaves a bipartite graph. That graph either has defective chromatic number one or contains a profitable $K_{1,s}$ and needs at most two colors. The star attains the stated bound. This extends the two-colorable slice without a restriction on the chromatic number of the input. [Earlier site submission #982](https://github.com/Okidoki9903/unsolved-science/pull/982)

For explicit non-two-colorable examples, replace every vertex of an odd cycle of length $L\ge5$ by $b$ independent vertices, with all edges between adjacent parts. If $b>k$, a two-coloring cannot have a monochromatic part: it would force the opposite color throughout both neighboring parts, and this propagates around the odd cycle. If every part contains both colors, the two counts among its $2b$ neighbors would both be at most $k$, again impossible. Properly coloring the underlying cycle shows $\chi_k=3$. If $b\le k$, two colors suffice by leaving a single monochromatic cycle edge, and one color works exactly when $2b\le k$.

For $b=ps$, $p\ge1$, the complement has exactly $\lceil Lp/2\rceil$ defective colors. Every nonempty color class of size $u$ induces in the original triangle-free graph minimum degree at least $u-s$. The endpoints of any internal edge have disjoint neighborhoods, forcing $2(u-s)\le u$; a class with no internal edge has size at most $s$. Thus $u\le2s$. For attainment, divide each part into $p$ groups of $s$. For every two groups per part, pair one group across each incident cycle edge (one from each endpoint). When $p$ is odd, use a maximum matching of the odd cycle to pair the last group in all but one part. Each paired class consists of two disjoint $s$-cliques in the complement. This supplies exact sums on an infinite nonbipartite family at each defect.

## Verification and scope

Simanihuruk posed the general sharp-bound problem and studied defect two. The unrestricted sharp defect-one theorem predates that paper. The results here concern general fixed defects and the odd-girth class. [Problem source](https://www.m-hikari.com/imf-2010/37-40-2010/simanihurukIMF37-40-2010.pdf) · [Earlier defect-one theorem, §3](https://ajc.maths.uq.edu.au/pdf/16/ocr-ajc-v16-p259.pdf)

`PackingOffset.lean` formalizes the partition capacity bound, the existence of a conflict-free attachment copy from the load bound, the shift identity, and the large-chromatic-number inequality. The graph-theoretic reductions are proved in this manuscript. `python3 -B check.py` compares independent coloring and packing recurrences on 469 triangle-free graphs at three defects, including 4,221 exact padded coloring numbers and 12 cycle-bonus checks. The computation does not enumerate the theoretical bound $N_k$.
