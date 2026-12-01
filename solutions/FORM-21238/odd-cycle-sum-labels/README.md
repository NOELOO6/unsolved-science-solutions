# Exclusive sum numbers for unions of triangles and pentagons

Given $t$ triangles and $p$ pentagons, the inequalities below give the **exact exclusive sum number** of their disjoint union. They also give its ordinary sum index. For a union of $m$ pentagons, the ratio of these two numbers tends to $2^{1/5}$. For a union of $m$ heptagons the ratio tends to $(5/3)^{1/7}$. These families answer the disjoint-union question 4.3 for arbitrarily many components. A finite construction covers every disjoint union of odd cycles, without knowing an optimal integer labeling beforehand.

An exclusive sum labeling uses distinct positive integer vertex labels and $k$ new isolated vertices as witnesses. Two original vertices are adjacent exactly when their labels sum to a witness. No original label acts as a sum, and all added vertices are isolated. For the sum index, only the number of different sums **on edges** matters; additional coincidences on nonedges are permitted. We use $k$ as a budget, so unused witnesses may be discarded.

The problem is from Arumugam, Bača, Froncek, Ryan and Sugeng, §4. Harrington et al. gave the three-subset lower bound for disjoint triangles. Haslegrave used ordered color tuples to bound short odd cycles and proved that the gap between sum index and exclusive sum number is unbounded on general graphs. The pentagon capacities, mixed packing formula and the sharp odd-cycle leading constants below refine those results on disjoint cycles. Ordinary sum number, which allows original vertices to serve as witnesses, is a different parameter. [Problem 4.3](https://doi.org/10.1080/09728600.2013.12088740) · [Harrington et al., §2](https://arxiv.org/abs/2008.09265) · [Haslegrave, Graphs and Combinatorics](https://doi.org/10.1007/s00373-023-02624-0) · [Ryan's exclusive-sum survey](https://doi.org/10.1080/09728600.2009.12088878)

## Exact thresholds

Write $b=\binom{k}{3}$, $d=\binom{k}{5}$ with the usual zero convention, and $a=k$ if $k\ge3$ and zero otherwise. Choose $h=1$ for exclusive sums or $h=2$ for the sum index. The union is realizable with budget $k$ exactly when
\[
 t\le b,\qquad
 p\le a+h d+
 \begin{cases}
 b-t,& k\ge4,\\
 0,& k<4.
 \end{cases}
\]
The desired number is the least such $k$. In particular the exclusive capacities for pentagons alone at $k=3,4,5,6$ are $3,8,16,32$; the corresponding sum-index capacities are $3,8,17,38$. Triangles alone have capacity $\binom{k}{3}$ for both parameters.

## From integer labels to a finite graph

Index the possible sums by $i=1,\ldots,k$ and use unit coordinate vectors $e_i\in\mathbb Z^k$. An odd cycle of length $\ell$ has edge indices $c_0,\ldots,c_{\ell-1}$ in cyclic order. Its first formal vertex is
\[
 v_0=e_{c_0}-e_{c_1}+e_{c_2}-\cdots+e_{c_{\ell-1}},
 \qquad v_{i+1}=2e_{c_i}-v_i .
\]
The formula closes the cycle. Every vertex has coordinate sum one and $\ell^1$ norm at most $\ell$. Given any numeric labeling with edge sums $s_i$, dotting $v_j$ with $(s_i)$ gives twice the actual vertex label. Hence distinct numeric vertices give distinct formal vectors. If two formal vectors add to $2e_i$, the numeric labels necessarily add to $s_i$. Thus a valid numeric solution yields a vertex-disjoint collection of formal cycles, induced as a union in the exclusive case. The finite graph has edges between distinct $v,w$ if $v+w=2e_i$. All vertices on a cycle have the same coordinates modulo two. Distinct parity classes cannot share vertices or form unintended edges.

Conversely, take any such formal packing. Evaluating the finitely many vectors at $(1,B,\ldots,B^{k-1})$ preserves all distinctness and all tests of $v+w=2e_i$ for sufficiently large integer $B$. For example take $B$ larger than twice the maximum absolute coefficient of any difference involved, plus two. A leading nonzero base power then dominates all smaller terms. Translate the evaluated vertex labels by a large positive $C$ and the witness labels $2B^{i-1}$ by $2C$. Vertex labels lie near $C$, witness labels near $2C$, and sums involving witnesses near $3C$ or $4C$ exceed all labels. No original vertex can be a sum. This proves an exact finite packing procedure for **any list of odd cycle lengths**: enumerate cyclic edge words on $k$ symbols, discard repeated vertex vectors (and internal chords for exclusive sums), then test collections for vertex collisions and, when needed, cross edges. Distinct components can always use fresh colors, so the search for the smallest $k$ terminates.

## The three parity classes of a pentagon

Incident edges have different colors: equal sums at one vertex would identify its neighbors. A color therefore occurs at most twice in a triangle or pentagon.

* A triangle uses three distinct colors. For its color set $\{a,b,c\}$ the three vertices are $e_a+e_b-e_c$ and its permutations. These are the only three triangle vertices for that color set.
* With five distinct pentagon colors, the five-set of odd coordinates is the entire color set. Every vertex has two negative entries, three positive entries, and all other entries zero. Identify it with its two-element negative set. Two vertices are adjacent exactly if their two-sets are disjoint. The ten possibilities form the Petersen graph $KG(5,2)$. It is connected: overlapping two-sets have a common disjoint two-set. Thus two disjoint pentagons cannot form an induced union, since together they exhaust the ten vertices. The Petersen graph contains one induced pentagon and partitions into two pentagons if cross edges are allowed. For example, on indices modulo five, the five consecutive pairs $\{i,i+1\}$ give one cycle (step two), and the five pairs $\{i,i+2\}$ give the other (step one).
* With four colors the cyclic word, up to renaming and dihedral symmetry, is $a,b,a,c,d$. The parity set is $\{b,c,d\}$. In order, the formal vertices (writing letters for unit vectors) are $2a-b-c+d,\ b+c-d,\ b-c+d,\ 2a-b+c-d,\ -2a+b+c+d$. The second and third are two distinct members of the three triangle vertices of this parity class. Any two such pentagons therefore meet, even with different choices of the repeated color. A triangle in this class meets all of them. The displayed list is an induced pentagon by testing pair sums. Every color triple supports one such pentagon when a fourth color is available.
* With three colors the word is $a,b,a,b,c$ up to the same symmetries, by deleting the unique singleton $c$. The vertices are $2a-2b+c,\ 2b-c,\ c,\ 2a-c,\ -2a+2b+c$. The singleton parity class $\{c\}$ always contains the vertex $c$ of this cycle, so it accommodates at most one pentagon. The displayed pattern realizes one induced pentagon whenever two further colors are available.

These are all cases. For sufficiency, place the triangles in arbitrary distinct triples. Place pentagons in available singleton and five-element classes, then use the remaining triples for overflow when $k\ge4$. Each parity class works independently. This gives both directions of the threshold.

## Arbitrary odd lengths and heptagons

Fix an odd $g=2r+1\ge3$ and let $M_g(k)$ be the maximum number of disjoint $g$-cycles with $k$ witnesses. Use either convention consistently. Let $b_g$ be the maximum number of $g$-cycles in $KG(g,r)$ that form an induced union for exclusive sums, or that are merely vertex-disjoint for sum index. Then
\[
 M_g(k)= b_g\binom{k}{g}+O_g(k^{g-1}),\qquad
 \epsilon(mC_g)\ \text{or}\ \operatorname{sum}(mC_g)
 \sim (g!\,m/b_g)^{1/g}
\]
with the respective $b_g$. Indeed, a rainbow word of length $g$ gives the negative $r$-subsets on a fixed $g$-set; adjacency is disjointness. Conversely any $g$-cycle in the Kneser graph uses all $g$ colors: if a coordinate never served as the missing index of two consecutive disjoint sets, its sign would reverse at every step around an odd cycle, an impossibility. Each color therefore occurs exactly once. Such cycles have no internal chord: an odd closed walk of length $<g$ is impossible by that same sign argument, and a chord would yield a shorter odd cycle. Each $g$-set supports an independent copy of the packing. All non-rainbow color words together number $O_g(k^{g-1})$, and a fixed ordered word determines all its formal vertices. This proves the matching upper estimate. Monotonicity then gives the inverse asymptotic.

For $g=7$ the constants are **3 exclusive and 5 ordinary**. The finite calculation is reproducible with verify.py. Here are details of its small exhaustion. All rainbow heptagons are equivalent by a permutation of the colors. Fix one of them. Enumerating cyclic orders up to reversal and rotation gives 360 cycles in total. Only two are disjoint from the fixed cycle with no edge back to it, and those two are mutually compatible. This gives exactly three. Without the induced constraint a disjoint packing of five covers all $\binom{7}{3}=35$ vertices, proving optimality. The checker exhibits the five cycles.

Finally, if a connected graph $H$ is bipartite, then $\epsilon(mH)=\epsilon(H)$ for every positive $m$. In one valid numeric labeling shift the two parts of each new copy by opposite amounts. Cross-part sums inside a copy stay fixed. All unwanted coincidences are excluded by finitely many proper affine hyperplanes in the independent copy shifts (same-side internal sums also vary). Choose integer shifts outside them, and apply the final positivity translation above. The same proof applies to the sum index. For nonbipartite $H$, a shortest odd cycle has length $g$, and distinct copies require distinct cyclic color words, so at most $k^g$ copies can coexist at budget $k$. Bounded cost under arbitrarily many identical copies thus characterizes bipartiteness.

## Verification

CycleLabels.lean proves recovery from an arbitrary odd edge-sum list, identities forcing shared vertices in the repeated-color patterns, and the formal witness equations. The independent Python checker reconstructs every 3- and 5-edge pattern on five colors from its integer coordinates, builds complete simultaneous numeric labelings, checks all original and auxiliary pairs, and enumerates the rainbow seven-color packings. The general packing and asymptotic arguments appear above.
