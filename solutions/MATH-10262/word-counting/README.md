# Counting cliques and independent sets directly from representing words

A finite word represents the simple graph on its letters in which two
distinct letters are adjacent if their two-letter projection alternates.
MATH-10262 asks which computationally hard graph problems admit efficient
algorithms on representing words. The representation is part of the input.
The results here give positive algorithms, and a sharp change in exact
counting complexity when the allowed number of occurrences grows from two
to three. [Word-representable graphs and their algorithmic questions](https://arxiv.org/abs/1501.07108)

| Task | Result with a supplied word |
|---|---|
| Count cliques of each size, including maximum cliques | Polynomial time, arbitrary multiplicities |
| Count inclusion-maximal cliques of each size | Polynomial time, arbitrary multiplicities |
| Evaluate either multivariate clique polynomial | One subtraction-free polynomial-size circuit for each, over any commutative semiring |
| Count independent sets by size, or count maximum independent sets | Polynomial time for double-occurrence words |
| Count all independent sets | #P-complete for every fixed multiplicity $k\ge3$, even for a concatenation of $k$ permutations representing a planar bipartite graph |
| Count maximal or maximum independent sets | #P-hard for every fixed $k\ge3$, even with a supplied word for a planar bipartite graph whose maximal independent sets all have the same known size |

The clique-number algorithm based on comparable neighborhoods, the poset
chain recurrences and the maximum-independent-set algorithm for chord
diagrams are established results. Below the neighborhood orders are read
from the word, global maximality is enforced exactly, and a single counting
query separates two occurrences from three.
[Halldórsson, Kitaev and Pyatkin](https://arxiv.org/abs/1501.07108) ·
[Counting independent sets in cocomparability graphs](https://www.sciencedirect.com/science/article/pii/S0020019018302370) ·
[Gavril's circle-graph algorithms](https://doi.org/10.1002/net.3230030305)

## From a word to weighted clique counts

Let $n$ be the alphabet size and $k$ the greatest letter multiplicity.
Uniformize the word by prepending the first-occurrence order of the letters
whose current counts are below $k$, repeating until all counts equal $k$.
An existing nonalternation remains in the suffix. On an alternating pair,
prepending both in first-occurrence order preserves alternation. If only one
is prepended, it has fewer occurrences and the old projection starts and
ends in the other letter. This proves correctness for arbitrary input words.
The length afterward is $kn$.

Fix a total order on labels. For each pivot $v$ rotate the uniform word
to start with $v$. Rotation preserves alternation: two letters have equal
counts, so an alternating projection alternates also across its last-first
boundary, and any rotation of a circularly alternating pair is alternating.
A neighbor of $v$ has one occurrence in each of the $k$ cyclic gaps between
successive copies of $v$. The converse follows by reading the same gaps.
Their restrictions to the neighbors are therefore $k$ permutations.

Define $x\prec_v y$ when $x$ precedes $y$ in every gap. This is a strict
partial order, an intersection of total orders. Two neighbors alternate
exactly when their order is the same in every gap. A change creates equal
successive symbols at the boundary, and constant order produces an alternating
projection. Consequently cliques through $v$ correspond bijectively to
chains in this poset, with the empty chain giving $\{v\}$.

Assign each nonempty clique to its least label $v$ and give a vertex $u$
activity $z_u$. Let $F(u)=0$ for $u\le v$ in the label order. For the other
neighbors compute in first-gap order
$$
 F(u)=z_u\left(1+\sum_{x\prec_v u} F(x)\right).
$$
A nonempty chain has a unique last member, and removing it gives either
the empty chain or a chain whose last member is below it. The contribution
of pivot $v$ is $z_v(1+\sum F(u))$. Summing over pivots and adding the empty
clique gives the full multivariate clique polynomial.

For inclusion-maximal cliques compute the Hasse diagram of the **entire**
neighbor poset before imposing the least-label condition. A chain is
maximal exactly when it starts at a true minimum, ends at a true maximum,
and every step is a cover. Thus set $J(u)=0$ at disallowed labels, and
otherwise compute
$$
 J(u)=z_u\left([u\text{ is minimal}]+\sum_{x\lessdot_v u}J(x)\right).
$$
Multiply the sum over true maxima by $z_v$. For an isolated pivot, add
$z_v$ directly. Any extension of a clique through $v$ must lie in its
neighborhood, so this tests global maximality, including extensions by
labels smaller than $v$. The least-label convention counts each result
once and avoids division. For an empty word the empty clique is maximal.

A direct implementation uses $O(kn^3+n^4)$ order/comparability operations
after uniformization and $O(n^3)$ additions and multiplications for the two
weighted evaluations. The uniformization itself is polynomial (at most $k$
scans of length at most $kn$). An arithmetic circuit for the multivariate
polynomial has polynomial size even when its expansion has exponentially
many terms. Assign $z_v=z$ to obtain every coefficient by shift-and-add;
the degree is at most $n$ and integer counts use $O(n)$ bits. A tropical
evaluation finds a maximum-weight clique, while an additional count at each
optimum counts all optimal choices. For positive rational activities the
same recurrences permit sampling proportional to the product weights by
choosing each predecessor according to its contribution.

## Independent sets for double-occurrence words

Connect equal letters by chords of a circle. Alternation means crossing.
For endpoint interval $[i,j)$ let $D(i,j)$ sum independent chord subsets
whose two endpoints lie inside. Set $D(i,i)=1$. Skip endpoint $i$ to obtain
$D(i+1,j)$. If $i$ is the first endpoint of a chord $u$ with mate $b<j$,
one may instead include it. Its contribution is
$$
 z_u D(i+1,b)D(b+1,j).
$$
Every chord crossing $u$ is excluded, and the two intervals can be chosen
independently. This disjoint recursion gives $O(n^2)$ semiring operations,
including all sizes with polynomial overhead. One occurrence per letter
represents a complete graph and is immediate.

## Three permutations suffice for hardness

Counting independent sets of planar graphs is #P-complete. Given a simple
planar graph $H=(V,E)$ on $N\ge1$ vertices, let $d=N+1$, $B=2^d$.
Use its height-two vertex-edge incidence poset, then replace each upper
edge element by $d$ incomparable twins, with the same lower neighbors.
Schnyder's constructive planarity theorem gives three linear orders realizing
the original incidence poset in polynomial time. For completeness, from three
Schnyder vertex orders, put an edge immediately after its later endpoint
in each order. Every nonincident vertex occurs above both endpoints in some
order. Conversely a nonincident vertex $v$ is below at least one endpoint
in another order by vertex incomparability. For two distinct edges choose
an endpoint unique to each; the nonincidence condition gives opposite orders
of these edges. Ties within a gap can be broken arbitrarily. This constructs
the full realizer. Replace each edge in its orders by a contiguous block of
twins, ordered forward in one order and backward in another. No comparison
with an outside element changes. [Schnyder's incidence theorem and a constructive proof](https://arxiv.org/abs/1606.08943) ·
[Vadhan's counting-hardness theorem](https://doi.org/10.1137/S0097539797321602)

Concatenate the three resulting permutations. Two letters alternate exactly
when their relative order agrees in every permutation, so the resulting
graph is the comparability graph of the expanded poset. It is bipartite
and planar: each original edge is replaced by $d$ parallel two-edge paths,
drawn in a narrow neighborhood of the original edge. This also covers
isolated original vertices. For any fixed $k>3$ repeat a permutation to
obtain exactly $k$ occurrences of every letter.

After deciding which original vertices to include in an independent set,
write $T$ for the remaining original vertices. Precisely those edge clones
whose two endpoints belong to $T$ can now be chosen freely. Thus the oracle
answer is
$$
 A=\sum_{T\subseteq V}B^{|E(H[T])|},\qquad
 A\bmod B=\#\{T:E(H[T])=\varnothing\}.
$$
The second equality holds because at most $2^N<B$ subsets contribute to
the constant term. The word length and output bit length are polynomial in
the original input. One oracle answer and one remainder recover the planar
independent-set count. Verifying a proposed independent set from the word
is polynomial. This proves #P-completeness under polynomial-time counting
reductions, with a single-query reduction from the planar source problem.

## Counting maximum and maximal independent sets

Attach a private leaf $y_x$ to every letter $x$ of a $k$-uniform word with
$k\ge2$. Replace its first occurrence by $y_x x y_x$, append $y_x$ after
occurrences numbered $2,\ldots,k-1$, and leave the last alone. There is one
$y_x$ in every cyclic gap of $x$. The two copies flanking its first $x$
are consecutive in projection with any other letter, including other leaves.
Deletion of all new letters restores the old word. This realizes the corona
while preserving uniformity, planarity and bipartiteness in the construction.

An independent set of the old graph extends uniquely to a maximal independent
set of the corona by adding precisely the leaves of omitted vertices.
Every maximal independent set chooses exactly one from each vertex-leaf
pair, so these are also **all** maximum independent sets, each of known size.
The preceding hard instance therefore transfers to both counts. On these
specific inputs membership of a proposed maximum is checkable by its size.
At two occurrences the independence polynomial already counts maximum
sets; this statement concerns maximum cardinality and does not assert an
algorithm for every maximal independent set of a circle graph.

## Verification

Run `python3 check.py`. The library also exposes the weighted recurrences
in `word_counts.py`. Independent vertex-subset enumeration tests 1,273
words, including nonuniform and signed-weight inputs, 172 chord recurrences,
240 private-leaf words, 1,099 graph residue identities and three explicit
incidence realizers with different twin counts. The Lean file establishes
the block alternation criterion and exact residue decoding for arbitrary
lists of induced edge counts. The algorithmic and complexity proofs are
in this manuscript.
