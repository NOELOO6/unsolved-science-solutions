# Squared Hamiltonian tours and perfect matchings in a disk

Musin's first question in Problem 7 of Edelsbrunner–Ivanov–Karasev has a negative answer. Three points in the closed unit disk already force tour cost 9. There are also strictly interior examples, of every cardinality $n\ge3$, with cost arbitrarily close to 9. For sets in convex position the sharp tour constant is exactly 9. For even sets in convex position the sharp matching constant is 4. We prove the matching bound for **all four-point sets** in the disk and give precisely the nondegenerate equality cases suggested by the authors. The matching bound for arbitrary interior configurations of six or more points remains open here.

The formulation is the 2012 collection's Problem 7, also recorded in the Oberwolfach report. The regular triangle for the boundary polygon extremum has appeared independently in elementary geometry discussions. Our additional results concern arbitrary convex position, optimal four-point matching, and the sharp ellipse formula. [Published problem](https://doi.org/10.18255/1818-1015-2012-5-5-17) · [Authors' text](https://pub.ista.ac.at/~edels/Papers/2012-07-CurrentOpenProblems.pdf) · [Oberwolfach report, Musin's question](https://publications.mfo.de/bitstream/handle/mfo/3312/OWR_2012_40.pdf) · [Earlier inscribed-polygon calculation](https://math.stackexchange.com/questions/2919921/) · [Registry specification audit](https://github.com/Okidoki9903/unsolved-science/pull/1974)

## The negative answer and the sharp convex-position tour constant

A unit circumcircle equilateral triangle has three edges of squared length 3. A rational example is $(1,0),(-3/5,4/5),(-3/5,-4/5)$ with tour cost $224/25>8$. To obtain any prescribed $n\ge3$, take distinct points on three arbitrarily short circle arcs about the equilateral vertices, with all three arcs occupied. A closed tour visiting all three clusters has at least three intercluster edges, each of squared length tending uniformly to 3 as the arcs shrink. A common shrinkage towards the center puts the whole configuration in the open disk with arbitrarily small loss.

In any convex polygon with at least four vertices, some interior angle is at least $\pi/2$. Replacing its two incident edges by the chord increases or preserves their sum of squares by the cosine rule. Repetition bounds the boundary tour by the squared perimeter of some triangle of its vertices. For a triangle with position vectors $p,q,r$ in the unit disk,
\[
 \|p-q\|^2+\|q-r\|^2+\|r-p\|^2
 =3(\|p\|^2+\|q\|^2+\|r\|^2)-\|p+q+r\|^2\le9 .
\]
This particular tour therefore achieves the bound requested with the corrected constant 9 for all convex-position sets. If four points have triangular hull, the fourth point sees one of the hull edges under an angle of at least $120^\circ$ (the three angles about it sum to $360^\circ$). Insertion on this edge does not increase cost. Boundary coincidences follow by continuity and collinear sets by a limiting perturbation. Thus 9 is also the sharp supremum for arbitrary four points. We do not assert the upper bound 9 for arbitrary larger sets with interior points.

## Matching in convex position

For a convex polygon in the radius-$R$ disk, let $\alpha_i=\arcsin(\ell_i/(2R))$, where $\ell_i$ is its $i$th side length. Then
\[
 \sum_i\alpha_i\le\pi .
\]
Here is a compactness proof including polygons away from the boundary circle. Maximize the sum over the closure of convex polygons with at most a given number of vertices, in cyclic order. Repeated vertices can be deleted. A redundant vertex along a straight side can also be deleted without decreasing the sum, because $\arcsin u+\arcsin v\le\arcsin(u+v)$ for $u,v\ge0$, $u+v\le1$ (integrate the increasing derivative). A completely flattened convex polygon traverses a segment in its two directions and contributes at most $\pi$ by the same inequality. For a strictly convex maximizer a vertex strictly inside the disk can be moved a little in both directions while preserving strict convexity. The function $x\mapsto\arcsin(\|x-a\|/(2R))+\arcsin(\|x-b\|/(2R))$, with its two neighbors fixed, is strictly convex along such a line: the Euclidean norm gives strictness in nonradial directions and $\arcsin$ gives strictness for different positive lengths. Hence it has no interior local maximum. All remaining vertices are on the circle. Their $\alpha_i$ are at most half their successive oriented circle arcs, giving the bound.

For an even polygon use whichever of its two alternating boundary matchings has smaller sum of $\alpha_i$. That sum is at most $\pi/2$. For $u,v\ge0$ with $u+v\le\pi/2$,
\[
 \sin^2(u+v)-\sin^2u-\sin^2v=2\sin u\sin v\cos(u+v)\ge0 .
\]
Thus the matching has cost $4R^2\sum\sin^2\alpha_i\le4R^2$. For every fixed even cardinality the constant is sharp as a supremum: put one point near one end of a diameter and all other points on a short arc near the opposite end. Every matching has a diametral-length edge in the limit. The result applies by approximation when boundary points are collinear along a hull side.

## Four points with arbitrary interior placement

Maximize the lesser of the three matching costs on the compact fourfold product of the closed unit disk. The square realizes 4. The convex-position bound handles four hull vertices, collinear configurations, and points lying on the boundary of the hull by limits. A tuple with a repeated point also has a matching of cost at most 4 by pairing the repeated points. The only other case is a triangle $a,b,c$ and one point $x$ strictly inside it. In particular $x$ is inside the disk. Its three candidate costs as it moves are
\[
 C_a(x)=\|x-a\|^2+\|b-c\|^2,\quad C_b(x),\quad C_c(x).
\]
At an interior local maximum of their minimum the convex hull of the vectors $x-i$ for active partners $i$ must have zero in its interior. Otherwise a nonzero vector $v$ has $(x-i)\cdot v\ge0$ for every active $i$. A small step in that direction strictly increases every active cost through the positive quadratic term; the initially inactive costs remain larger. Thus all three costs tie. Subtracting gives $C_a-C_b=2(x-c)\cdot(b-a)$, and cyclically. Hence $x$ is the orthocenter. Since it is strictly inside, $abc$ is acute. Its circumcenter $o$ lies in its interior. Its circumradius $\rho$ is at most 1: take positive barycentric weights of $o$ and average $\|i\|^2=\rho^2+2o\cdot(i-o)+\|o\|^2$ to obtain $\rho^2+\|o\|^2\le1$. In coordinates about $o$, the orthocenter is $a+b+c$. The parallelogram identity gives $C_a=\|b+c\|^2+\|b-c\|^2=4\rho^2\le4$. This proves the unrestricted four-point matching bound.

For distinct noncollinear points the interior equality case requires $\rho=1$, hence $o=0$ and all three hull vertices are on the unit circle. Conversely every acute unit-circumcircle triangle together with its orthocenter gives equality. In strictly convex position equality forces $\sum\alpha_i=\pi$ and both alternating sums equal $\pi/2$. Strict convexity in the polygon maximization argument forces all vertices onto the circle. Each actual successive arc then has length $2\alpha_i$, and the two alternating arcs total $\pi$. By the intersecting-chords angle formula these are exactly cyclic quadrilaterals with perpendicular diagonals. The crossing matching cannot improve the answer: place the origin at the crossing of the diagonals and write the vertices $au,bv,-cu,-dv$ with positive scalars and unit vectors. When the diagonals are perpendicular the side matchings both cost $a^2+b^2+c^2+d^2$ while the crossing matching costs $(a+c)^2+(b+d)^2$. A noncollinear degenerate hull with a point strictly between two distinct hull vertices has strict angular-perimeter inequality (strict superadditivity on its split side), hence cannot add an equality case.

## Other convex figures and an explicit ellipse formula

For a compact planar convex body $K$ with interior, the sharp supremum over convex-position tours of any fixed cardinality $n\ge3$ is
\[
 T(K)=\max_{p,q,r\in K}\big(\|p-q\|^2+\|q-r\|^2+\|r-p\|^2\big).
\]
The obtuse-angle deletion proves the upper bound. For the reverse bound approximate any maximizing triple by a nondegenerate triangle in the interior, allowing repeated limiting vertices. To increase cardinality, replace one vertex by several very near points on a small strictly convex arc facing away from the other two. Such an arc is available, for example on the boundary of the small parallel body of the interior triangle. Use points on the exposed arcs near all three vertices. A tour visiting all three clusters either uses all three intercluster types or uses two of the types at least twice each. In the first case its limiting cost is at least the triangle cost. In the second case the limiting cost is at least $2(s_1+s_2)$, where $s_1,s_2$ are the squared lengths of the two used types. For a placement with just one enlarged cluster at vertex $p$, the only possible omitted type is $qr$, because $q$ and $r$ each have just one point. Choose $p$ opposite a shortest side of the approximating triangle. Then $\|q-r\|^2\le\|p-q\|^2+\|p-r\|^2$, which proves the desired bound also in the second case. For centrally symmetric bodies the disk of radius one half the diameter contains the body, so the sharp convex-position matching constant (and unrestricted four-point constant) is the diameter squared, by the same two-cluster lower bound. Near a flat boundary, choose the clusters in the interior on a thin strictly convex ellipse approaching the diameter.

For the ellipse of semiaxes $a\ge b>0$ put $A=a^2,\ B=b^2$. Its sharp convex-position tour constant is
\[
 T=\begin{cases}
 18 B^2/(3B-A),&B\le A\le 3B/2,\\
 8A,& A\ge 3B/2 .
 \end{cases}
\]
To see this it suffices to maximize over three boundary points by convexity in each argument. Write them as $(a\Re z_i,b\Im z_i)$ with $|z_i|=1$, and put $S=\sum z_i$, $P=z_1z_2z_3$, $r=|S|$. Expanding the quadratic forms, using $\sum z_i^2=S^2-2P\bar S$, gives the objective
\[
 (A+B)(9-r^2)/2+(A-B)\Re(S^2-3P\bar S).
\]
For $r\ge1$ it is at most $A(9-r^2)\le8A$ by contraction from the radius-$a$ circle. For $0\le r\le1$ it is at most $(A+B)(9-r^2)/2+(A-B)r(r+3)$, with equality for $z_1=-1,\ z_{2,3}=\exp(\pm i\theta),\ 2\cos\theta=1+r$. Maximizing this quadratic on $[0,1]$ gives the stated values. Its maximizer is $r=3(A-B)/(3B-A)$ in the first regime and $r=1$ in the second. The latter is a limiting repeated vertex, consistent with the use of a supremum.

## Verification

DiskEnergy.lean proves the rational disk counterexample, the universal triangle energy identity and bound, the orthocenter matching and tie identities, and the algebra giving both ellipse regimes. The exact Python check exhausts small point sets, all four-point matchings and capped Hamiltonian tours using integer coordinates. The convex-polygon, compactness and sharpness arguments are in the manuscript above.
