# Maximum concurrence in a circumscribed polygon

For an ordinary convex circumscribed $n$-gon, $n\ge4$, take all its diagonal lines and all lines through the contact points of two nonadjacent sides. Count distinct lines through a finite point. The sharp maximum in Smarandache's Problem 2.2 is **$n$ for even $n$ and $n-2$ for odd $n$**. Equality occurs precisely when all contacts (even $n$), or all but one (odd $n$), are paired by chords through that point. The point necessarily lies strictly inside the incircle. This also gives the sharp answer for any nondegenerate inscribed ellipse in Problem 2.3. We assume distinct sides with genuine contacts and vertices, as in the source polygon construction. [Source, Problems 2.1–2.3](https://arxiv.org/abs/1003.2153) · [Earlier site reduction from ellipse to circle](https://github.com/Okidoki9903/unsolved-science/pull/715)

## Points on the boundary and outside

Write $A_i$ for the contacts, $V_i$ for the intersections of the tangents at $A_i,A_{i+1}$, and $P$ for the concurrence point. Apart from a point belonging to one of these two finite sets, each family contributes at most $\lfloor n/2\rfloor$ lines. No three of its defining points are collinear. Each pair on an eligible line consumes two distinct endpoints.

A line through two contacts meets the polygon exactly in the closed segment between them. To see this on the unit circle, extend the segment beyond its endpoint $u$ away from $v$. The dot product with $u$ becomes strictly greater than 1, violating the supporting inequality at $u$. Thus a point inside the polygon and outside the closed disk supports no contact chords. A polygon vertex supports just its $n-3$ diagonals. At a contact, there are $n-3$ contact chords and no diagonals. At any other point on the incircle, there are no contact chords. A point in the relative interior of a polygon edge lies on no diagonal, since any transverse line through that point has at most one other boundary point.

For $P$ strictly outside the polygon, apply the following observation separately to its vertices and to its contacts. Suppose $2m$ selected points in convex position are partitioned into $m\ge2$ pairs on distinct lines through $P$, and $P$ lies outside their convex hull. The directions from $P$ lie strictly in an open semicircle, by strict separation. The two extreme directions give two different supporting edges of the selected hull, each containing a matched pair. These endpoints are consecutive in its cyclic ordering. For $n=2m$, both pairs are ineligible. For $n=2m+1$, inserting the omitted endpoint between two selected endpoints can split at most one of the two edges. In either parity the full count of $m$ eligible lines in that family is impossible. In particular for odd $n$ the combined count outside is at most $2m-2$. These bounds put all equality cases strictly inside the disk. For $n=4$, the incircle-interior construction below attains four and the exterior cases have at most two.

## The pencil at an interior point

Use a real projective transformation preserving the conic to send $P$ to the center of the unit disk. An explicit transformation after a rotation taking $P$ to $(u,0)$ is

$$[x:y:z]\longmapsto[x-u z:\sqrt{1-u^2}\,y:z-u x].$$

It preserves the disk and the cyclic ordering of the contacts. Tangents, vertices, incidence and equality of projective lines are preserved. A transformed vertex can be at infinity, which the following homogeneous calculation includes. Every finite original line through $P$ remains a line through the normalized origin.

Lift the angles of the normalized contacts to $a_0<\cdots<a_{n-1}<a_n=a_0+2\pi$. Put $h_i=(a_i+a_{i+1})/2$. Intersecting the two tangent equations gives the vertex

$$[\cos h_i:\sin h_i:\cos((a_{i+1}-a_i)/2)].$$

Thus an origin-line from the contact family is an antipodal pair among the $a_i$, and an origin-line from the vertex family is an antipodal pair among the $h_i$, in each case omitting cyclic neighbors. The $h_i$ strictly interlace the $a_i$. A line from a paired pair of contacts cannot coincide with a vertex line because neither of its two directed angles is in the open gap containing any $h_i$. This gives an explicit test for more than three lines at any specified interior point, as asked in Problem 2.1. For a finite polygon-wide test, form the eligible lines in homogeneous coordinates, group identical lines, intersect distinct pairs and collect incident line indices at each finite intersection. A group of size four or more is exactly such a concurrence.

When $n=2m$, at most $m$ pairs from each family can contribute. Equality forces all contacts to be paired. Conversely such a contact set is centrally symmetric in the normalized chart, with $m\ge2$ different antipodal pairs. Its consecutive gaps are all shorter than $\pi$. Its gap midpoints form $m$ antipodal pairs themselves. Both kinds of pairs are nonadjacent and give distinct lines. This proves the even case.

## The obstruction for odd $n$

Let $n=2m+1$ with $m\ge2$. If all but one contact are paired, delete the exceptional contact. The remaining centrally symmetric set has $m$ pairs of opposite gaps. Restoring the exceptional contact splits one gap. Its old midpoint is removed, its opposite midpoint survives, and the two new midpoints lie strictly on either side of the removed midpoint inside its original gap. Their antipodes are in the opposite gap, where neither equals its unique midpoint. All other midpoint pairs survive. There are exactly $m$ contact lines and $m-1$ vertex lines. The gaps are shorter than $\pi$, and adjacent midpoint directions differ by less than $\pi$. Hence these $2m-1$ lines are eligible and distinct.

It remains to show that $m$ vertex pairs cannot produce another maximizer with fewer contact pairs. The following stronger obstruction also applies to a normalized polygon with a vertex at infinity. Suppose the midpoint directions furnish $m$ distinct antipodal pairs. Reindex so that the only unmatched midpoint is $h_{2m}$. The other $2m$ midpoints constitute a centrally symmetric set in cyclic order, so $h_{i+m}=h_i+\pi$ for $0\le i<m$. Set $x_i=a_{i+m}-a_i-\pi$ for $0\le i\le m$. The midpoint equations say $x_{i+1}=-x_i$. Therefore

$$a_{2m}-a_0-2\pi=x_0+x_m=(1+(-1)^m)x_0<0.$$

If $m$ is odd this is impossible. If $m$ is even put $b=(a_0+2\pi-a_{2m})/2>0$. Then $x_i=-(-1)^i b$. For even $i<m$, $a_i+\pi=a_{i+m}+b$ lies strictly inside the next gap, whose length is $(a_{i+1}-a_i)+2b$. For odd $i<m$, the antipode is $a_{i+m}-b$, strictly inside the preceding gap of length $(a_i-a_{i-1})+2b$. The point $a_m+\pi=a_{2m}+b$ is inside the final gap. None of the first $m+1$ contacts has an antipodal contact. The remaining contacts lie on an arc shorter than $\pi$, since $a_{2m}-a_m=\pi-b$. There are **no** contact pairs when $m$ vertex pairs occur.

If the contacts do not furnish $m$ pairs and the vertices do not furnish $m$ pairs, there are at most $2m-2$ lines. If the vertices furnish $m$ pairs alone there are only $m<2m-1$. This proves the sharp odd bound and the stated necessity. Regular even polygons give all even sharpness examples needed. For odd sharpness, start with any centrally symmetric contact set of $2m$ distinct points and add one contact anywhere in an open gap. Tangents to the resulting circle points bound a finite convex polygon.

## Recognizing all maximizing points

For even $n$, pair each contact with the contact halfway around its cyclic list. The intersection of the first two chords is the unique candidate. It attains the maximum precisely when the remaining paired chords pass through it. For odd $n$, repeat the test after each of the $n$ possible single deletions. The first two chords cross in the open disk because their endpoints alternate, so the candidate is finite. Each successful deletion yields a different point: the chord involution there has exactly one unmatched contact in the original set. In particular **every circumscribed pentagon has exactly five triple points** of this arrangement. These tests use $O(n^2)$ determinant evaluations for all candidates. For ellipses, apply the invertible affine equivalence and use the same test directly on the ordered contacts. [Ellipse equivalence](https://github.com/Okidoki9903/unsolved-science/pull/715)

`MidpointPairing.lean` proves the alternating error identity for arbitrary cycle length, the odd-half impossibility, the even-half offset formula, and the strict gap inequality. The projective, convexity and counting arguments are proved in this manuscript. `python3 -B verify.py` independently constructs actual tangent intersections and all eligible lines with integer homogeneous coordinates. It checks all maximizing points against the deletion criterion on 199 rational arrangements with 280,485 finite intersections, including 73 sharp arrangements and non-affine changes of conic coordinates. It also checks 7,800 odd cyclic patterns against the midpoint obstruction.
