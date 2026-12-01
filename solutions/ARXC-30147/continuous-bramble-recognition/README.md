# Recognition of bounded continuous bramble number

**Result.** In the unit-edge metric graph of Grigoriev and Faulkner, an edge contains finite brambles of every order at every radius $r>0$. Thus the answer to the recognition question in §3.4 is immediate from the edge list. For finite $k\ge 0$, reject if there is an edge. Otherwise the bramble number is 1 if there is an isolated point and 0 if the space is empty. This also covers inputs with infinitely many allowable bramble members through the equivalent predicate “every bramble has a hitting set of size at most $k$.”

## Proof

Definition 7 permits paths with endpoints at arbitrary points of an edge. In particular every nondegenerate closed subinterval of an edge is a cycle-free connected subgraph, hence a subtree. In Definition 12, two subtrees satisfy the distance condition if **some** two of their points have distance at most $r$. A point hits a subtree by belonging to it. Definition 13 sets the radius to 1. [Grigoriev and Faulkner, §§2 and 3.4](https://arxiv.org/html/2501.14554v2#S3.SS4).

Choose one edge with coordinates $[0,1]$ and a desired order $m\ge1$. Put $s=\min(1,r)/(3m+3)$ and take the $m$ closed intervals

$$I_i=[(3i+1)s,(3i+2)s],\qquad 0\le i<m.$$

They are nondegenerate, mutually disjoint, and lie strictly between 0 and $\min(1,r)$. All their left endpoints are pairwise less than $r$ apart along the edge, so the intervals form an $r$-bramble. Any hitting point can belong to at most one interval, including when points elsewhere in the graph are permitted. Their left endpoints attain order $m$. In particular the single-edge graph already violates every proposed finite bound. If there are no edges, distinct isolated points have infinite distance, so any nonempty bramble consists of just one singleton subtree. Recognition takes $O(|V|+|E|)$ time from an explicit graph encoding or constant time with vertex and edge counts.

## Cardinality and the discrete interpretation

* If arbitrary families are admitted, geometrically shrinking nondegenerate disjoint intervals within a subarc of length less than $r$ attain countably infinite order. For example, with $c=\min(1,r)/2$, take $[c4^{-j},2c4^{-j}]$ for $j=1,2,\ldots$. Conversely edgewise rational coordinates hit every nondegenerate subtree in a finite graph, since such a subtree contains a nondegenerate edge interval. The simultaneous cardinal bound for families of nondegenerate subtrees is exactly countable.
* If singleton paths are admitted, take all singleton points in an arc of positive length less than $r$. Its order is the continuum, which also bounds the cardinality of the entire metric graph. For the finite-threshold decision problem neither singletons on edges nor infinite families are necessary.
* If one changes the definition to require subtrees made of original vertices and **whole original edges**, at radius 1 two such subtrees are close precisely when their vertex sets touch in the classical bramble sense (meet or have an edge between them). A hitting point interior to a whole edge can be replaced by either endpoint, preserving every hit. Conversely one can choose a spanning tree on each connected vertex set of a classical bramble, preserving touching and vertex hitting. Thus the whole-edge convention on nonempty graphs gives the classical maximum bramble order, namely treewidth **plus one** by Seymour–Thomas. It is the permission in Definition 7 to choose path endpoints inside edges that produces the unbounded value. [Seymour and Thomas, 1993](https://doi.org/10.1006/jctb.1993.1027).

## A sharp finite-scale version on an interval

Suppose each member on $[0,1]$ must instead be a closed interval of length at least $L$, where $0<L\le1$, and only finite families are considered. For $r>0$ the largest possible order is exactly

$$\min\{\max(1,\lceil1/L\rceil-1),\ \lceil r/L\rceil+1\}.$$

For finite closed intervals the hitting number equals the maximum number of pairwise disjoint members. Repeatedly take the smallest right endpoint remaining and discard all intervals containing it. The intervals furnishing successive points are pairwise disjoint and the selected points hit all members. For $m\ge2$ disjoint intervals from a bramble, the sum of their lengths and the positive gaps gives $mL<1$. The distance from the right end of the first to the left end of the last is strictly greater than $(m-2)L$, giving $(m-2)L<r$. These are exactly the two integer upper bounds displayed above. Conversely whenever $m\ge2$ satisfies both strict bounds, place $m$ consecutive length-$L$ intervals with equal positive gaps $\epsilon$. Choose $(m-1)\epsilon$ smaller than both $1-mL$ and $r-(m-2)L$. They fit, are pairwise close, and require $m$ hits. One interval always realizes order 1. This explains quantitatively why finite length resolution can mask the obstruction.

## Verification and scope

`IntervalBramble.lean` proves the existence of the separating intervals for every real positive radius and every finite order, gives the transversal, and proves the matching lower bound against every list of real hitting points. `check.py` independently computes transversal sizes on rational interval families and compares the finite-scale formula with exact grid optima. The transfer to metric graphs, the infinite-cardinal refinements and the finite-scale formula are proved above. Catalogue submissions [#949](https://github.com/Okidoki9903/unsolved-science/pull/949) and [#1451](https://github.com/Okidoki9903/unsolved-science/pull/1451) address packing, covering and colouring in other sections of the same survey.
