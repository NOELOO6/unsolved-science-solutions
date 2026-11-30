# Counting tribone tilings and a parity obstruction for triangular stone tilings

This contribution gives the exact recurrence requested as an alternative in Propp's Problem 1 and proves the first power-of-two divisibility in Problem 20. It also determines an infinite family of flip graphs extending the earlier counterexample to Problem 19. [Propp's questions](https://arxiv.org/abs/2206.06472v4)

## Problem 1. A boundary recurrence and tile frequencies

Let a=k(3k−1)/2 and b=k(3k+1)/2, k≥2. Use integer triples with i+j+h=1, bounding the three cyclic differences i−j,j−h,h−i between 1−a and b−1. This reflects Propp's coordinate convention and preserves tribones. A bone is three successive triples along one of (1,−1,0), (1,0,−1), (0,1,−1). Label the cells 0,…,N−1 in sweep order. For a bone with sorted labels (i,j,h) form its mask m=1+2^(j−i)+2^(h−i). Store it at i. Write D_i(s) for the number of partial covers before cell i with future occupied offsets encoded by s. Start with D_0(0)=1 and use these contributions:

* If s is odd, add D_i(s) to D_(i+1)(s div 2).
* If s is even, for every mask m stored at i with disjoint bits from s, add D_i(s) to D_(i+1)((s+m) div 2).

The answer is D_N(0). Each uncovered cell must receive exactly one available bone whose earliest cell is the current one. Inductively every tiling gives one path, and every path reaching mask zero after the final cell gives a tiling. For a sweep by increasing first coordinate, each layer contains O(a+b)=O(k²) cells, and future marks extend at most two layers. There are O(k⁴) cells and at most 2^O(k²) states per cell. Thus time and storage are exp(O(k²)), including the polynomial cost of exact integer arithmetic. This supplies an exact recurrence for every k with a state exponent proportional to the side length. A product formula remains open.

The backward recurrence B assigns weight one to the terminal state and sums the outgoing continuations in reverse order. For any particular bone, sum D_i(s) times B_(i+1)(s') over the transitions using that bone. Every tiling containing it contributes once at its unique placement step. This identifies the complete set of forced and impossible placements in the same asymptotic time bound. At k=2 three bones are forced. At k=3 six are forced and 102 of the 387 candidate placements occur in zero tilings. The largest proper occurrence count is 42,622 of 42,705. The independent count also reproduces the previously published frequency 42,587. [Kim and Propp, sections 7–8](https://arxiv.org/abs/2206.04223)

## Rotational quotient and counts

Cyclic permutation of coordinates acts through rotations of order three. No cell is fixed, since 3i=1 has no integer solution. No bone is fixed, since its axis rotates to another direction. A rotation-fixed tiling selects complete orbits of bones. An orbit is internally disjoint exactly when one representative bone meets three distinct cell orbits. Include one placement per such bone orbit in the quotient on cell orbits, retaining parallel placements with multiplicity. Exact covers of this smaller instance lift bijectively to rotation-fixed tilings. The same recurrence applies. Alternatively, assign one Boolean variable to each placement, and require one incidence to be true at every quotient cell. This has exactly one model per cover.

| k | Total tilings | Rotation-fixed tilings | Rotation classes |
| --- | ---: | ---: | ---: |
| 2 | 2 | 2 | 2 |
| 3 | 42,705 | 45 | 14,265 |
| 4 | 7,501,790,059,160,666,750 | 2,705,219 | 2,500,596,686,388,692,396 |

The fourth full count is the published Kim–Propp count. The rotation-fixed counts come from the quotient above. The number of classes equals (total+2 fixed)/3 by orbit counting. The projected Python transfer and compiled transfer independently give 2,705,219 at k=4. [Published total counts](https://oeis.org/A364134)

## Problem 20. A stone tiling of a triangle cannot have mirror symmetry

Use axial coordinates x,y≥0, x+y<n. Write U(i,j) for the stone with vertices (i,j),(i+1,j),(i,j+1), and D(i,j) for the stone with vertices (i+1,j),(i,j+1),(i+1,j+1). Reflection exchanges the indices in each family.

For n≥3 the corner forces U(0,0). At (0,1) this excludes U(0,1) and D(0,0). In a symmetric tiling U(1,0) is excluded too. At (1,1), D(1,0) and D(0,1) form a reflected pair containing the same cell, so neither can occur. The only remaining option is U(1,1). At (0,2) the only remaining option is U(0,2). Those two required stones intersect at (1,2). When that cell falls outside the triangle the required placements are already illegal. This contradiction takes place within the first four rows, for every n≥3. Reflection acts freely on all stone tilings, so their number is even. Side two has a unique stone tiling, giving the sharp threshold. This proves divisibility by two throughout the tail asked about in Problem 20. Divisibility by arbitrary powers of two remains open.

## Problem 19. Exponentially many isolated tilings

Use the 36-cell region W of aghilliotti's earlier official counterexample, credited in the coordinate file. The independent checker reconstructs all placements and both tilings from the cell set alone. The two covers share no tile, and each uses twelve tiles. For every m≥1 take the union of W+j(8,−3), 0≤j<m. At successive copies there is just the edge joining (3,−1) to (4,−1), translated appropriately. The extreme columns are −4 and 3, so nonconsecutive copies do not touch. The original region is a disk, and successive disks meet in a single boundary edge, so the union is again simply connected. [Original region and negative solution](https://github.com/Okidoki9903/unsolved-science/pull/724)

Cut the region at any joining edge. Every crossing tile must contain both ends of that edge because a tile is connected. Hence at most one tile crosses. Its contribution on the first side would be one or two cells, whereas that side has 36j cells and every internal tile covers three. This is impossible modulo three. Consequently the choice in each copy is independent. There are exactly 2^m tilings on 36m cells, all isolated under any move replacing at most eleven tiles. More precisely two tilings at Hamming distance h in the m binary choices differ in exactly 12h tiles. Under twelve-tile moves the graph is the m-dimensional cube. The base witness and priority for refuting two-tile connectivity belong to the earlier author.

## Reproduction

Run `python3 benzel.py`, `python3 marginals.py`, and `python3 chambers.py`. Use `python3 benzel.py 4 --fixed` for the fourth quotient. The C++ transfer uses checked unsigned 128-bit arithmetic and propagates uniquely forced placements before merging states. Each such placement is common to every continuation, so the closure preserves the count, including multiplicities of coincident quotient placements. The small reproducible checks run in GitHub Actions. Lean checks the apex contradiction, bridge divisibility, binary-choice recurrence and orbit-count arithmetic. The geometric bijections and general complexity proof are given above.
