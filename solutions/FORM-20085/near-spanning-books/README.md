# Minimum saturation for a generalized book on all or all but one vertex

Let F be the join of a clique on ℓ≥1 vertices and an independent set on m≥1 vertices (subgraph containment permits extra edges). Write n=ℓ+m+r. Pikhurko asked whether the join upper bound in his inequality (5) holds with equality at every order. We determine both r=0 and r=1 for every spine size, including all equality cases. At every fixed pair (m,r) we reduce the infinitely many spine sizes to a finite search. We also classify the critical complements of minimum possible cover size when m≥r+1.

The numerical deficits from the complete graph are m at r=0 and 2m at r=1 for m≥2. At r=1,m=1 the deficit is 3. Thus (5) is exact in these slices: every value is achieved by padding an extremizer for ℓ=1 with ℓ−1 universal vertices. The classification below also gives extremizers outside that construction.

## Deletions in the complement

Put H equal to the complement of G and call the positive-degree vertices of a graph its support. A spanning subgraph on ℓ+m vertices contains F in G precisely when the complement on those vertices has at least ℓ isolated vertices. Consequently G is F-free precisely when deleting any r vertices in H leaves support of size at least m+1. Equivalently this holds for every deletion of at most r vertices, by monotonicity. Saturation says that H is edge-minimal with this property. Maximizing its size gives the deficit. Adding isolated vertices to H preserves both the property and minimality: only deleted vertices in the support affect the test. The same applies to discarding isolates when using the at-most-r convention.

For every edge xy, minimality gives a deletion S of at most r vertices after which removing xy reduces the support to size at most m. Neither endpoint belongs to S. In particular every vertex has degree at most m+r: otherwise a vertex of degree at least m+r+1 retains at least m neighbors after its witness deletion for any incident edge and removal of that edge, leaving support at least m+1. Outside S and its neighborhood every originally supported vertex is still supported after deleting S and xy, except possibly x and y. Hence the support size is bounded by

    B(m,r) = r(m+r+1)+m+2.

Enumerate the isolate-free graphs of order at most min(n,B), retain those satisfying the at-most-r deletion and edge-minimality tests, then maximize the edge count. Adding n minus the core order isolates realizes every output considered. This is an exact algorithm for all spine sizes for each (m,r). The maximum is nondecreasing in ℓ and stabilizes once n≥B. In particular testing (5) for every ℓ at fixed (m,r) requires finitely many checks because its predicted deficit is independent of ℓ (adding universal vertices preserves a deficit).

## Graphs with a smallest possible vertex cover

Every robust H has cover number at least q=r+1, since deleting a cover kills every edge. Suppose q≤m and Z is a q-cover. For each v in Z delete all other centers. Then v must have at least m neighbors off Z. Retain m such edges at every center and discard all remaining edges. After deleting r vertices, let s centers survive. At most s−1 outside vertices were deleted. Every survivor retains at least m−s+1≥1 neighbors, and the union of their remaining neighborhoods has size at least m−s+1. The support thus still has size at least m+1. Minimality forces the retained graph to be the entire graph. Conversely every such system, with arbitrary overlaps among the m-neighbor sets, is critical: delete an edge and the other q−1 centers. Its size is exactly qm. This includes the complete bipartite graph with sides q,m, padded by ℓ−1 isolates. Any improvement over qm must have a larger cover. The unrestricted problem at r≥2 is left open.

## No spare vertex

Write i for the number of isolates. We need i≤ℓ−1 and each single edge removal must raise i to at least ℓ. Thus every edge has a leaf endpoint and the support is a star forest. If there is a star with at least two edges, i=ℓ−1, and its forest on m+1 vertices has at most m edges, with equality only for one star. If all components are single edges, i≥ℓ−2 and the edge count is at most (m+2)/2. The maximum is m, realized by one m-edge star with ℓ−1 isolates. The only other equality case is two independent edges when m=2 and ℓ≥2, with ℓ−2 isolates. For m=1 one edge is the unique core.

## One spare vertex

First suppose m≥2. Strip the i isolated vertices from H to obtain a core on p=m+h+2 vertices, with h=ℓ−1−i≥0. Indeed H has an edge and deleting one of its endpoints leaves all i isolates, so i≤ℓ−1. For a core vertex v, deleting v creates exactly as many new isolates as it has neighbors of degree one. The deletion property is equivalent to each vertex having at most h leaf neighbors. After removing any core edge it must be possible by deleting one vertex to leave at least i+h+1 isolates. Whenever the edge removal creates no isolate, this means some vertex in the modified core must have at least h+1 leaf neighbors.

Here is the complete list at equality, up to isomorphism, with ℓ−1−h isolates appended.

* For 0≤h≤min(m,ℓ−1), two independent centers have m−h common neighbors and h private leaves each.
* For (m,h)=(2,1) there is also a disjoint edge and triangle. For (3,0) there is also a pair of triangles meeting in one vertex. For (3,1) there are also two disjoint triangles.

The two-center systems are critical by the cover theorem. The small extra cases are checked below. To prove maximality and exhaustiveness let a count the vertices of degree at least three, L the leaves and E the edges between two vertices of degree at most two. The high-degree vertices are independent: deleting an edge between them creates neither an isolate nor a new leaf. Summing degrees on the low-degree side gives the identity

    e(H)+E+L+2a=2p.

**Suppose h≥2.** If the core is not a star forest, it contains an edge with no leaf endpoint. Its removal creates no isolate and must create a new leaf adjacent to a vertex z which now has at least h+1 leaves, hence degree at least three. In the original core z is therefore adjacent to a vertex x of degree two. Deleting zx makes only x a new leaf, so its other neighbor y already had h leaves. Since x was additional to them, y also has degree at least three. Deleting yx likewise forces z to have h leaves. Consequently a≥2 and L≥2h. The identity gives e≤2m. Equality forces a=2,L=2h,E=0, exactly the listed common and private neighbors.

If the core is a star forest containing a nontrivial star, delete one of its edges. This creates one isolate, and deleting another vertex must produce at least h further isolates. Inside this star its center has lost a leaf. In a two-edge star the remaining edge has just one leaf at each end, also below h. A different star must therefore have h leaves. Apply the same argument to that full star to find a second full star. Thus p≥2(h+1), h≤m and e≤p−2=m+h≤2m. Equality requires h=m and exactly the two full stars. If the whole forest is a matching, deleting one edge yields two isolates and a vertex deletion yields at most one more, so h≤2. In this case e=p/2≤(m+4)/2<2m for m≥2.

**Suppose h=0 or 1 and m≥4.** We need consider only e≥2m. At h=0 there are no leaves and E+2a≤4. With a=0 we have e=p=m+2<2m. With a=1 each of the m+1 degree-two vertices needs a low neighbor, requiring m+1≤2E≤4. Therefore a=2,E=0, giving the listed complete bipartite graph.

At h=1 the identity gives E+L+2a≤6. If a=3 then E=L=0; deleting a high-to-low edge makes the low endpoint a leaf, while its other high neighbor had no leaf, contradicting minimality. If a=2 and no degree-two vertex is common to the high pair, every one of the m+1−L degree-two vertices meets a low edge. This requires m+1−L≤2E≤4−2L, impossible. A common degree-two vertex forces both high vertices to have a leaf by the two individual edge-deletion tests. Then L=2,E=0, yielding the list. If a=1, its high vertex has at most one directly attached leaf, so has at least two degree-two neighbors x. Deleting the edge to x only makes x a new leaf. Its other neighbor must have had a leaf, hence is a degree-two vertex attached to that leaf. Distinct x give disjoint arms of length three outside the center. This requires L+E≥6, while the identity requires L+E≤4. Finally a=0 gives e≤p=m+3<2m.

For the remaining h≤1,m∈{2,3}, the core has at most six vertices. The accompanying exhaustive proof checks every labeled simple graph on these orders. For each edge mask it takes the minimum support after one deletion. A core qualifies iff this minimum exceeds m for the mask and is at most m for each single-edge submask. Submasks precede masks in integer order. Among candidates with at least 2m edges the resulting sets are compared in both directions with all label permutations of the displayed list. This includes all three exceptional cores. The exhaustive routine scans 33,866 graphs of orders two through six; 393 labeled core/parameter instances attain the bound. Together these cases prove e≤2m for all m≥2 and all equality claims.

When m=1 the forbidden graph is the clique on ℓ+1 vertices. The classical Erdős–Hajnal–Moon clique saturation theorem gives the unique minimum as a clique on ℓ−1 vertices joined to three independent vertices. The complement is a triangle and ℓ−1 isolates.

## Scope and reproducibility

Pikhurko's large-order theorem holds for each fixed forbidden graph. The earlier merged contribution proves his proposed formula for all orders at ℓ=2. Here the number r of spare vertices is fixed while the spine varies. The structural kernel and arbitrary-neighborhood cover theorem apply at every r. The edge-count proof and equality classification at one spare vertex are given above. BookCore.lean verifies the surviving-page counting theorem and the three counting bounds. Run python3 verify.py for the independent finite cases.

Sources: [Pikhurko, Section 4](https://opikhurko.warwick.ac.uk/E/Pikhurko04ac.pdf), [Chen, Faudree and Gould on books](https://doi.org/10.37236/842), [join saturation](https://doi.org/10.1016/j.dam.2024.06.024), [earlier two-spine submission](https://github.com/Okidoki9903/unsolved-science/pull/2908).
