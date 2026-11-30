# Landmark size, genus recovery and stability on finite weighted graphs

This note treats §1 of *Seven open problems in applied combinatorics*. Distances are shortest-path distances **on the finite vertex set**, and the Dowker complex uses Definition 1.4. Its simplex test is the existence of a common vertex witness within radius $a$. We take connected finite simple graphs with positive edge lengths, and persistence over a field. The original §2 circuit-counting result for this same catalog entry is in the companion folder. [Source, Problems 1.1–1.4](https://arxiv.org/abs/2303.11464) · [Landmark selection background](https://arxiv.org/abs/2009.13071) · [Circuit counting](https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/ARXP-30015/parity-collisions)

## Exact bounds on the number of landmarks

For fixed $G,\epsilon$, build $H$ on $V$ by joining distinct vertices at distance at most $\epsilon$. The possible nets are exactly the maximal independent sets of $H$. Separation gives independence, and failure to cover is exactly the ability to add an uncovered vertex. Hence the sharp lower endpoint is the independent domination number $i(H)$, and the upper endpoint is the independence number $\alpha(H)$. Both are attained. An explicit exact optimization uses binary variables $x_v$ with $x_u+x_v\le1$ on the edges of $H$ and $\sum_{u\in N_H[v]}x_u\ge1$ for every $v$. Minimize or maximize $\sum_vx_v$. Intermediate sizes can be missing, as on a star, where the only sizes are one and the number of leaves.

Here are also the best possible bounds based solely on the vertex count $n$, diameter $D$ and $\epsilon>0$. If $D\le\epsilon$, both endpoints are one. Otherwise the largest possible size is $n$, attained by the equilateral metric of diameter $D$. The smallest possible size is one when $n\ge3$ and $D\le2\epsilon$, and two otherwise. A one-point cover requires $D\le2\epsilon$. For two vertices it requires $D\le\epsilon$. For $n\ge3$ and $\epsilon<D\le2\epsilon$, place the endpoints and midpoint of $[0,D]$ on a weighted path, putting any remaining vertices at distinct interior positions. The midpoint covers them. For $D>2\epsilon$ place any additional vertices within $\epsilon$ of an endpoint, so the endpoint pair is a net. These examples use positive edge lengths. In particular, Problem 1.2 cannot demand a **strict** improvement in landmark count on every graph. On an equilateral input with $\epsilon<D$ every correct algorithm must return the whole vertex set. Average-case speedups require a specified input and cost model.

## Genus obstruction and a cycle-length bound

Problem 1.3(i) fails for the unit triangle, and the obstruction has unbounded genus. On the unit complete graph $K_n$, all off-diagonal vertex distances are one. For $W=V$ and any landmark set, the Dowker complex is discrete below one and is a simplex at or above one. Its first persistence diagram is empty at every choice of landmarks, whereas the graph has genus $(n-1)(n-2)/2$. More generally, adding an edge of length equal to an existing shortest path preserves all vertex distances and can increase the graph genus. Results using the full geometric realization of a metric graph have different sampling assumptions. [Intrinsic metric-graph persistence](https://arxiv.org/abs/1702.07379)

There is nevertheless a bound for 1.3(ii), even without its genus hypothesis. For any spanning tree $T$ retaining the edge weights, let

$$B_T=\sum_{e=uv\notin T}[d_T(u,v)-w(e)]_+
=\sum_{e\notin T}[\ell(C_e)-2w(e)]_+,$$

where $C_e$ is the fundamental cycle of the omitted edge. Replacing omitted edges in a simple shortest path by their tree paths proves $d_G\le d_T\le d_G+B_T$. At every radius $a$, each of the two graph filtrations of interest factors its inclusion over the interval $[a,a+B_T]$ through its own tree complex at $a+B_T$. In the Rips case use the full vertex set; in the Dowker case use $W=V$ and the same landmarks $L$ in the two metrics.

Every such tree complex has zero first homology. For Dowker it is the nerve of the induced subtrees on the vertex balls about the landmarks. Each intersection is a subtree or empty, and nonempty intersections contain a vertex witness. The finite nerve lemma identifies this nerve with a subforest. For Rips, the radius-$a/2$ balls around the given vertices in the *realized tree* are subtrees. Pairwise intersection is equivalent to the Rips edge test; the Helly property of subtrees makes each clique a face of their nerve. This nerve again has no first homology. Thus every first-homology bar of either graph filtration has length at most $B_T$. Matching every point from both diagrams to a separate diagonal copy yields $d_B\le B_T/2$.

There is a second bound using the net radius. Set

$$J=\max_{u,v\in V}\left(d_G(u,v)-\min_{w\in V}\max(d_G(u,w),d_G(v,w))\right),\qquad e=\max(J,\epsilon).$$

A nearest-landmark projection fixing $L$ sends a Rips simplex at $a$ to a Dowker simplex at $a+\epsilon$, witnessed by any original vertex of the simplex. Inclusion sends a Dowker simplex at $a$ to a Rips simplex at $a+J$ by the definition of $J$. The composite on $L$ is identity. On $V$, each simplex and its projected image together have diameter at most $a+2e$ by the triangle inequality. This contiguity gives the other interleaving identity on homology. Algebraic stability now yields

$$d_B\big(\mathrm{PD}_1(\mathrm{VR}(G)),\mathrm{PD}_1(\mathrm{Dow}(V,L))\big)
\le \min\left(\max(J,\epsilon),\ \frac12\min_T B_T\right).$$

In particular replacing $B_T$ by the sum of the fundamental cycle lengths gives a bound involving only cycle lengths, and the bound vanishes on a tree.

## Exact answer for regularly sampled cycles

On the unit $n$-cycle choose every $q$th vertex as landmark, with $n=mq$ and $m\ge3$. This is an $\epsilon$-net whenever $\lfloor q/2\rfloor\le\epsilon<q$. The graph genus is one. At integral radius $k$, each witness ball on the cycle is consecutive, and a consecutive block of $r+1$ landmarks can be witnessed whenever $rq\le2k$ by using an integer midpoint of their arc. Consequently the Dowker complex consists of subsets of blocks of at most $1+\min(m-1,\lfloor 2k/q\rfloor)$ consecutive landmarks. Once the witness ball is the whole graph this formula also gives the full simplex.

For cyclic blocks of at most $1+j$ vertices the first homology is one-dimensional exactly for $1\le j<m/2$. Every edge is homologous to the consecutive unit-edge path in one such block by its triangles. When $j<m/2$ the arc is unique and the winding number of each triangular boundary is zero, so the perimeter generates a nonzero class. Equivalently the edge-to-short-arc map takes triangular boundaries to zero in the cycle's integer chain group and fixes the perimeter; this also proves the assertion over any field. At $j\ge\lceil m/2\rceil$, a pair of vertices can be joined along both complementary arcs of length at most $j$, so their difference kills the perimeter. These descriptions respect inclusion until death. For the Rips complex on all $n$ vertices, the same edge-shortening argument works up to $3k<n$, since a sum of three signed short displacements cannot wrap once. At $3k\ge n$, three positive gaps summing to $n$ and each at most $k$ span a triangle filling the perimeter (for $k\ge n/2$ the complex is full). These calculations specialize known circular-arc and cyclic-graph results to the source's discrete witness filtration. [Adamaszek et al.](https://arxiv.org/abs/1410.4336) · [Adamaszek and Adams](https://arxiv.org/abs/1503.03669)

The two first barcodes therefore have at most one interval each,

$$\mathrm{Dow}:\ [b,d)=\left[\left\lceil q/2\right\rceil,\left\lceil q\lceil m/2\rceil/2\right\rceil\right),
\qquad \mathrm{VR}:\ [1,r)=\left[1,\lceil n/3\rceil\right).$$

Empty intervals are omitted. Positive-length Dowker intervals recover the genus exactly. When both intervals are nonempty the exact bottleneck distance is $\min\{\max(|b-1|,|d-r|),\max(d-b,r-1)/2\}$. If just one interval survives, its half-length is the distance. For example, on $C_{12}$ with every second vertex selected, the Dowker interval is $[1,3)$, the Rips interval is $[1,4)$, and the distance is one.

## Sharp edge-weight stability and landmark exchange

For the fixed underlying graph in Problem 1.4(i), let $h(G)$ be the largest edge count of a simple path. If each edge weight changes by at most $\delta$, a shortest path in each direction of comparison shows $\|d_G-d_{G'}\|_\infty\le h(G)\delta\le(n-1)\delta$. Keeping the same witness gives both face inclusions with this shift, so every homological degree satisfies the same bottleneck bound. One can instead use the largest minimum hop count among shortest paths joining the specified witnesses and landmarks under the two actual weightings. This is a specialization of Dowker stability. [Chowdhury and Mémoli](https://arxiv.org/abs/1608.05432) · [Sparse Dowker nerves](https://doi.org/10.1007/s41468-019-00028-9)

The topology-only constant $h(G)$ is optimal even for degree zero. Choose endpoints of a longest simple path for both $W$ and $L$. Give that path uniform edge weight $B>\delta>0$ and all other edges weight greater than $h(G)(B+\delta)$. Increase the path edges by $\delta$. The single finite component bar changes from $[0,h(G)B)$ to $[0,h(G)(B+\delta))$. Matching to the diagonal costs at least half the larger death value, so matching the two bars is optimal and costs $h(G)\delta$. This also proves sharpness of the uniform $n-1$ constant on paths.

For 1.4(ii), define $S_l=\{w\in W:d_G(w,l)\le a\}$. It suffices that every $S_l$ for $l\in L$ be contained in some $S_{l'}$ for $l'\in L'$, and conversely. The two dual witness complexes then coincide: a face is exactly a set of witnesses contained in one of these sets. Dowker duality gives homotopy equivalence of the two landmark complexes. Equivalently test equality of the inclusion-maximal nonempty witness neighborhoods, a finite certificate. A metric sufficient condition for two $\epsilon$-nets is that no witness-to-landmark distance for the union of the two nets lies in $(a,a+\epsilon]$. Mapping each landmark to a nearest point of the other net transfers its whole witness neighborhood, in both directions. Being nets alone is insufficient: on the three-vertex unit path, the center and the pair of endpoints are both 1-nets, but with all witnesses at radius zero their complexes have one and two components.

Run `python3 check.py` for independent binary boundary-matrix reductions on 48 cycle landmark grids, all 38 connected labeled four-vertex supports with a fixed nonuniform weighting, and the sharp path and equilateral examples. `Dowker.lean` proves the net characterization, the simplex perturbation implication, the witness-neighborhood transfer, and the entire equilateral simplex classification. The homology arguments are supplied in the text.
