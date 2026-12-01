# Inverse Mostar fibres at fixed cycle rank

For a finite simple connected graph, let c=|E|−|V|+1. The Mostar weight of uv is the absolute difference between the numbers of vertices strictly closer to u and to v. Their sum over edges is Mo. Given c≥2 and M≥0, there is an effective semilinear description of **every** leafless realization with Mo=M, in subdivision coordinates on finitely many multigraphs. Leaf-containing realizations have order at most M+2. The set of possible orders is effectively ultimately periodic, infinitude is decidable, and the number of unlabelled realizations of order n is eventually quasipolynomial in n.

For c=4, verified witnesses together with the published cofinite theorem realize **every nonnegative integer except possibly 1, 3 and 5**. The first is impossible in every graph. The unrestricted status of 3 and 5 at rank four reduces to 16 explicitly enumerable kernels each. We also obtain the **complete spectrum by order for tetracyclic graphs of diameter at most two**, and infinite rank-four realizations of indices 8 and 12.

Alex and Das proved cofiniteness and gave explicit tails. Their constructive bounds do not decide each smaller value. The earlier merged catalog audit identified this distinction. Alizadeh et al. proved the unrestricted exception 1 and the two-connectivity restriction for 3 and 5. We use these theorems with attribution. [Alex and Das](https://doi.org/10.3390/sym17020291) · [Alizadeh et al.](https://arxiv.org/abs/2312.13083) · [Catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/941)

## Reduction and exact distances

A leaf edge has weight n−2. When there is no leaf and c≥2, suppress every maximal chain of degree-two vertices. At least one vertex has degree ≥3, and a chain returning to the same branch produces a loop. The connected core has b branch vertices and e=b+c−1 edges. Since 3b≤2e, b≤2c−2 and e≤3c−3. A simple realization is exactly a positive integer length L for each core edge, with loops of length at least three and at most one length-one member of each nonloop parallel class. All internal vertices are distinct.

The script cores.py generates the kernels from the bouquet of c loops. A split moves a subset of incident halfedges to a new vertex and joins the two vertices by an edge. At least two old halfedges stay on either side. Conversely, contracting any nonloop edge of any core preserves connectedness, rank and minimum degree three. Its inverse is an allowed split. Degree-class permutations give a canonical labelling at each size. Keeping one specified halfedge on the original vertex costs no split up to isomorphism.

On a fixed core compute branch distances by Floyd–Warshall on the lengths. An initial missing edge can use the sentinel 1+ΣL, since a shortest branch path has length at most ΣL. At position x of segment u–v, distance to branch j is min(x+D(u,j), L−x+D(v,j)). To reach position z inside segment h start from either of its endpoints, adding z or Lh−z to the respective source distance. When the source is on h, also allow the direct distance |x−z|. These walks include a shortest path: it either stays in the segment or enters via a boundary endpoint. Allowing walks that retrace part of a segment preserves the minimum. The formulas include loops and source positions at a boundary.

For two sources x,y, split the target segment at their coordinates if the source is on it. On each resulting integer interval the two distance functions have the form min(a+z,b−z) and min(c+z,d−z). Combine parallel lines by their smaller intercept. Giving the first slope priority in a tie, the first distance is strictly smaller exactly on the disjoint branches

    2z ≤ b−a,   a<c,   2z<d−a
    2z > b−a,   b<d,   2z>b−c.

Intersect with the interval, taking upper or lower integer halves as appropriate, and sum the two interval sizes. Summing over the interior positions of each target segment and adding the individual branch vertices counts all strictly nearer vertices exactly once. Swap x and y, subtract and take absolute value. Thus the weight w(v) at a unit-edge position v is a quantifier-free Presburger function with division by the constant two. Concatenate the unit-edge coordinates in core-edge order so that 0≤v<S=ΣL, and put w(S)=0.

For target M, specify M ordered coordinate slots. Each is a unit edge or the sentinel S. They strictly increase except for repeated trailing sentinels. Require every positive-weight edge to be listed and require the sum of listed weights to be M. Necessity follows since at most M weights are positive. Conversely every positive edge occurs exactly once and all padding contributes zero. M=0 uses an empty list and the same universal condition. This is a Presburger formula in the free length vector. Its projection, emptiness and semilinear representation are effective. Enumerate leaf-containing graphs only up to M+2 to finish the decision procedure. Together with the published parity-specific thresholds, finitely many such decisions compute the entire numerical exception set for each c≥3.

For a stronger statement fix only a peak weight bound K. For each h=1,…,K count the unit positions with w(v)≥h, and forbid weights above K. Summing these K cardinalities gives the variable total Mo. Unary counting preserves Presburger definability. Hence even the *joint* set of lengths and total weight with bounded peak is effectively semilinear. This step uses Schweikardt's unary counting theorem. [Arithmetic, First-Order Logic, and Counting Quantifiers](https://arxiv.org/abs/cs/0211022)

For fixed M select the lexicographically least length vector in every orbit of the finite core automorphism group acting on edges, including permutations of parallel edges. Reversing a subdivided edge preserves its length. Suppression is intrinsic, so this choice counts each graph exactly once. The order constraint is the affine equation n=b+Σ(L−1). Its projection onto n is semilinear in one dimension. The counting theorem for Presburger sets gives a piecewise quasipolynomial in n, hence an eventual quasipolynomial. Bounded orders have only finitely many graph realizations. These facts give the stated infinitude test and include the finite leaf correction. [Woods](https://arxiv.org/abs/1211.0020)

## Numerical results for four independent cycles

The 21 graph6 strings in verify.py realize all targets below 24 except 1, 3, 5. Direct BFS measures both sides of each edge and independently checks the difference of distance sums at its ends. The strings came from Brendan McKay's small-graph data. Alex and Das construct every even target ≥24 and every odd target ≥25 at c=4. Their construction is credited for that tail. Proposition 7 of Alizadeh et al. excludes 1. Their Lemma 6 requires any realization of 3 or 5 to be two-connected, which removes loop and cut-vertex cores. Of the 111 rank-four cores, exactly 17 survive. The five-parallel-edge dipole contributes only even values, since reversing every path simultaneously pairs equally weighted edges, with each fixed middle edge reversed and of weight zero. This leaves 16 finite arithmetic questions per target, with unrestricted subdivision lengths. We do not infer a negative answer from the small-graph census. [McKay's graph data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

Two indices have explicit unbounded families at this same rank. Take a cycle of length l≥6 and replace the sites 0 and floor(l/2) by pairs. Join consecutive sites completely. Give just the first pair an internal edge. There are l+2 vertices and l+5 edges. Let T be transmission, the sum of distances from a vertex. Adjacent vertices have Mostar weight |ΔT| by summing their individual distance differences. Transmissions consist of the constant transmission of the original cycle plus the two distances to the marked sites. For a vertex inside a pair add its distance to its mate, 1 or 2. For even l the two site distances sum to l/2 everywhere. The four edges incident from outside to the first pair have weight 1, those incident to the second have weight 2, and all others have zero weight. For odd l write t=floor(l/2). The sum of the two site distances is t on the short arc and t+1 in the interior of the long arc. At each doubled site two incident edges face each arc. Their total is 2h+2(h−1) for mate distance h. Thus the index is 12 at every even order n≥8 and 8 at every odd order n≥9 within these families.

## Complete diameter-two spectrum

In diameter at most two, T(v)=2(n−1)−deg(v), hence Mo is the sum of absolute degree differences across edges. If a leaf is present, its neighbor is universal. In any graph with a universal vertex let s=n−1, delete the apex and then the isolates to obtain H. The outer edges are exactly the c edges of H. Its h nonisolated vertices satisfy h≤2c. Every apex edge has degree difference s−1−deg_H(v), with degree zero for each outer isolate. The total is

    s(s−1) − 2c + Σ_{uv∈E(H)} |deg_H(u)−deg_H(v)|.

Conversely every such H with h≤s yields this graph. If the graph has no leaf and no degree-two vertex then n≤2c−2. If x has degree two with neighbors a,b, the radius-two ball about x gives n≤1+deg(a)+deg(b). The excess Σ(deg−2)=2c−2 is supported on b₀ branch vertices, at least b₀−2 of them outside {a,b} when b₀≥2. Thus n≤min(2c+3,2c+5−b₀) for b₀≥2 and n≤2c+3 always. In particular every sufficiently large graph of diameter at most two at fixed rank is a cone. This gives a finite union of explicit shifted quadratic sequences for any fixed rank.

At c=4 the available outer irregularities are 0, 2, 4, 6, 12; all occur on at most eight outer vertices. Enumerating all four-edge subsets on eight labels covers every H after adding isolates. For the residual cores, distribute n−b₀ internal vertices over their segments up to the preceding upper bound (the case of no internal vertex is tested too). Filter simplicity and diameter exactly, then sum degree differences. The following are the complete rows.

| Order n | All Mostar indices at diameter ≤2 and rank four |
| --- | --- |
| ≤4 | none |
| 5 | 4, 8 |
| 6 | 0, 6, 8, 10, 12, 14, 16, 18, 24 |
| 7 | 2, 8, 12, 14, 16, 20, 22, 24, 26, 28, 30, 34 |
| 8 | 16, 24, 30, 34, 36, 38, 40, 46 |
| ≥9 | (n−1)(n−2)−8+r for r in {0,2,4,6,12} |

The code checks orders 9 through 11, and the cone theorem covers all larger orders.

## Verification

Run the following from this directory. The SMT compiler accepts any individual core, with lengths left symbolic. Its output uses ordinary linear integer arithmetic, so a complete Presburger procedure decides each instance. Individual SMT solver heuristics may return unknown or time out. The optional fixed-vector tests compare the **emitted** unit weights to direct BFS on every edge of eight graphs and check three complete target decisions.

    python3 verify.py
    python3 verify.py --solver /path/to/z3
    python3 cores.py 4 --two-connected
    python3 diameter_two.py
    python3 fibre.py 3 '0-1,0-1,0-1' > theta.smt2

MostarFibre.lean proves the tent comparison over all integer parameters, the leaf bound arithmetic, and the two core bounds. The graph-theoretic reduction, enumeration completeness and asymptotic counting theorem are justified above.
