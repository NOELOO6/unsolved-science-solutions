# Digon-free polytopes with every prescribed number of flag orbits

**Theorem.** For every $k\ge1$ and every rank $n\ge3$, there is a finite abstract $n$-polytope with exactly $k$ automorphism orbits on flags and with all rank-two sections having at least three vertices. In rank three it can be chosen convex, with all combinatorial automorphisms realized by Euclidean isometries. This answers Problem 10 and gives every positive $k$ in dimension three for Problems 26 and 27. The separate [realization classification](GEOMETRY.md) treats the simplex, cube and cross-polytope families in Problem 24. [Cunningham and Pellicer, §§4.1 and 5](https://arxiv.org/abs/1608.07993)

## The rank-three construction

For $k=1$ take a regular tetrahedron. For $k=2$ take the regular cuboctahedron. It has 24 edges and 96 flags. Its octahedral isometry group has order 48, and an automorphism preserves the triangular and square face types, so it has at least two flag orbits.

Fix $m\ge7$. Start with a right regular $m$-gonal prism ($t=0$) or a regular $m$-gonal antiprism ($t=1$). The latter has a half-step angular offset between its two boundary polygons. Both have two horizontal regular $m$-gon faces. Perform $j\ge0$ rounds of the following operation simultaneously at those two faces.

1. Add a low pyramidal apex beyond the center of each horizontal face.
2. Truncate each new apex between it and its base, keeping the smaller horizontal section as an $m$-gon face.

Each operation is possible with strict convex incidence: a point just beyond the relative interior of one facet remains strictly beneath the supporting planes of all other facets. After the small stacking operation the cutting plane can be chosen close to the new apex. Use parameters exchanged by the symmetry taking one end to the other. The new ring has $m$ horizontal edges and $m$ edges joining the preceding ring. At the end, optionally stack a final pyramid on each horizontal face without truncating ($p=1$), or keep the two horizontal faces ($p=0$).

The initial edge count is $m(3+t)$. Each paired round adds $4m$ edges and the optional two pyramids add $2m$. Thus $E=m(3+t+4j+2p)$. The axial rotations, a vertical reflection, and a symmetry exchanging the ends generate a group of order $4m$. In the antiprism case the end exchange can be taken as horizontal reflection followed by a half-step rotation.

Here is the upper bound on the **full combinatorial** automorphism group. For $p=0$ the two ends are the only $m$-gonal faces, all others being triangles or quadrilaterals. There are at most two choices for the image of one end and at most $2m$ choices for its polygon symmetry. An automorphism fixing the end pointwise fixes a full flag, hence every flag by propagation along colored flag adjacencies. For $p=1$ the two apices are the only vertices of degree $m$. Every ring vertex has two horizontal neighbors, at most two neighbors across the central belt on one side and at most one ordinary ring neighbor or apex on the other. Apply the same argument to the polygonal vertex figure at an apex. In both cases the full group has exactly $4m$ elements and consists of isometries of this realization.

Each edge lies in four flags, and each orbit has size equal to the full group order. Consequently the number of flag orbits is $4E/(4m)=3+t+4j+2p$. For $k\ge3$ write $k-3=4j+r$ with $0\le r<4$ and take $t=r\bmod2$, $p=\lfloor r/2\rfloor$. This covers all positive counts. The authors' Proposition 4.1 already constructs odd counts by stacking cubes. The central antiprism belt supplies the other residue classes. All rank-two sections are polygonal faces or polygonal vertex figures of convex three-polytopes.

## Lifting to every rank

Use Danzer's binary power construction. For a finite vertex-describable polytope $P$ with vertex set $V$, the vertices of $2^P$ are the binary vectors indexed by $V$. For each face of $P$ with vertex set $S$, take the subsets of binary vectors obtained by fixing all coordinates outside $S$ and freeing all coordinates in $S$. Include the empty face. This is a finite vertex-describable abstract polytope of rank one higher. The faces containing a given binary vertex have the incidence structure of $P$ as its vertex figure. [Duke and Schulte, power complexes](https://arxiv.org/abs/1211.4046) · [Cunningham and Pellicer, §4.1](https://arxiv.org/abs/1608.07993)

Translations by all $2^{|V|}$ binary vectors act transitively on the vertices. At the zero vertex, every automorphism of $P$ acts by coordinate permutation. Conversely a stabilizer element induces a symmetry of the vertex figure and its kernel fixes a flag, hence is trivial. Thus both the number of flags and the automorphism group order are multiplied by $2^{|V|}$. Their quotient stays $k$.

Every ordinary two-face comes from an edge of $P$. It frees exactly its two vertex coordinates and is a square. Any other rank-two section has a nonempty bottom face. Choose a vertex of that bottom face. The section lies in the interval above the vertex and identifies with a rank-two section of the vertex figure $P$. The only new rank-two polygon size is four. The constructed rank-three polytopes are vertex-describable, as is every binary power, so induction gives the theorem in every rank.

## Checks and existing claims

Run `python3 check.py`. It builds the faces and three-colored flag graphs of 24 examples, then recursively forces every possible automorphism from the image of a single flag. It independently obtains the full group orders for $m=7,8$ and every $k=3,\ldots,14$. The proof above establishes the unbounded parameter ranges. `FlagOrbits.lean` checks the arithmetic coverage, uniqueness of a flag-graph automorphism from its action at one flag, preservation of the orbit quotient, and the induction on allowable polygon sizes. The geometric construction and the identification of higher sections are proved in the text.

The existing solution by unbowedgod answers Problem 15 with the join of two squares. Its face lattice consists of the 100 ordered pairs of square faces. A facet is a square joined to an edge. At a square-side vertex its vertex figure has $4\cdot4=16$ faces, while at an edge-side vertex it has $10\cdot2=20$. Factor interchange and dihedral symmetry make all facets and all vertex figures of the entire join mutually isomorphic within each type. The checker reproduces these distinct facet vertex-figure counts. [Accepted Problem 15 proof](https://github.com/Okidoki9903/unsolved-science/pull/664)
