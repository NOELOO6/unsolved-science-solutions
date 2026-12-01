# The least coordinate support for a prescribed code intersection

For subspaces $C,D$ of $F^n$, write $K=C\cap D$, $H=(C+D)^\perp$, and $d=\dim K$. We permute the coordinates of $D$. Given an integer $r\ge 0$, which coordinates must move to get intersection dimension $d-r$? The answer is a simultaneous affine-rank test. It gives the minimum number of moved coordinates, their minimum total cost, and an algorithm attaining either optimum with exactly $r$ swaps. The field is arbitrary. The dot product defining $\perp$ is the ordinary nondegenerate coordinate pairing, in every characteristic.

## A prescribed set of movable coordinates

Let $S\subseteq E=\{1,\ldots,n\}$. For a subspace $U$ set $a_U(S)=\dim U-\dim\{u\in U:u_i=u_j\text{ for all }i,j\in S\}$. Thus $a_U(S)=0$ for an empty or singleton set. In a generator matrix of $U$, it is the affine dimension of the columns indexed by $S$ when $S$ is nonempty.

**Theorem 1.** A permutation fixing $E\setminus S$ can lower $d$ by exactly $r$ if and only if $r\le\min(a_K(S),a_H(S))$. Each attainable loss takes exactly $r$ transpositions in an optimal sequence, all supported on $S$.

**Proof.** Write $L_S$ for vectors constant on $S$. Since the allowed permutations fix $L_S$ pointwise, $K\cap L_S=C\cap \pi D\cap L_S$ for every allowed $\pi$. The same identity holds for the two dual codes. For any position of $D$, the dimensions of the primal and dual intersections differ by $\dim C+\dim D-n$. Consequently both intersections must lose $r$ dimensions and their fixed parts survive. This proves necessity.

Suppose both intersections have vectors nonconstant on $S$. Label each coordinate by its column in a generator matrix of the current primal intersection, and independently by its dual-intersection column. There exist $i,j\in S$ whose labels differ in both systems. Indeed, take two points separated by the first label. If their second labels coincide, choose a point with a different second label. It differs from one of the first two in the first label as well.

For this pair put $z=e_i-e_j$ and let $\tau$ exchange the coordinates. Some $h\in H$ pairs nontrivially with $z$, so $z\notin C+D$. For $x\in D$, $\tau x-x=(x_j-x_i)z$. If $\tau x\in C$ then the difference belongs to $C+D$, forcing $x_i=x_j$ and $x\in K$. Conversely each such $x$ survives. Hence $C\cap\tau D=\{x\in K:x_i=x_j\}$, of codimension one in $K$ by the choice of primal labels. Iterate. At each step the two fixed parts stay constant and both dimensions drop together. The iteration can stop only at the claimed bound. A single transposition fixes a hyperplane pointwise, so no transposition can lower an intersection by more than one. This proves optimality. ∎

Taking $S=E$ gives the unrestricted orbit minimum for $n\ge1$,

$$\max\big(\mathbf1_{\mathbf1\in C\cap D},\ \dim C+\dim D-n+\mathbf1_{\mathbf1\in C^\perp\cap D^\perp}\big).$$

Here the indicators refer to membership of the nonzero all-ones vector. In particular with $C=D$, every integer from this minimum to $\dim C$ occurs. This decides the endpoint left open in §3.3, Case 1.3, of Bar-Yahalom and Etzion for half-rate MDS codes. At half rate, zero occurs precisely when neither the code nor its dual contains the all-ones vector. For a pair of complementary dimensions, the same test decides whether a prescribed set of positions suffices to attain a linear complementary pair. Coordinate permutations preserve both codes' weight distributions. [Bar-Yahalom and Etzion, 1997](https://etzion.net.technion.ac.il/files/2016/02/P46.pdf)

## Minimum support and minimum cost

Assume $r>0$ is attainable and set $t=r+1$. Make two linear matroids on $E$ by adjoining a top row of ones to generator matrices of $K$ and $H$. Truncate each matroid to rank $t$. Call them $M_1,M_2$. The rank of a nonempty column set before truncation is $1+a_U(S)$, by subtracting one of the columns from the others. Let $\nu$ be the maximum size of a common independent set of the truncated matroids.

**Theorem 2.** The minimum number of moved coordinates is $2t-\nu$. With nonnegative coordinate weights $w$, the minimum cost of the moved coordinates is

$$w(E)-\max\{w(T):T\text{ independent in both }M_1^*,M_2^*\}.$$

For $r=0$ the identity attains zero cost and zero support. Forbidden coordinates can be removed from the ground set before truncation, after checking Theorem 1 there.

**Proof.** By Theorem 1 a set permits the loss precisely when it contains a basis of each truncated matroid. For any two such bases, their intersection is common independent, giving union size at least $2t-\nu$. Extend a maximum common independent set independently to one basis of each matroid. Their union attains the bound. Spanning a matroid is equivalent to the complement being independent in its dual, giving the cost formula. A sequence from Theorem 1 moves only a subset of the chosen set. A strictly smaller support size, or strictly lower cost, would contradict optimality by using the actual moved set as the allowed set. Both matroid problems have polynomial algorithms with Gaussian elimination as the rank oracle. [Lawler, matroid intersection algorithms](https://www2.eecs.berkeley.edu/Pubs/TechRpts/1971/Archive/ERL-m-333.pdf)

For instance, take $C=D=\langle e_1,\ldots,e_r\rangle$ in $F^{2r}$. To lose all $r$ dimensions a permutation must move all $2r$ coordinates. At the other extreme, a common independent set of $r+1$ lifted columns permits the same loss on just $r+1$ coordinates. The next result identifies the cycle structures attaining that lower bound.

## Which swap sequences attain their length bound?

For a permutation $\pi$ let $L$ be its fixed space and $s=n-\#\operatorname{cycles}(\pi)$, including singleton cycles. This is both $\operatorname{rank}(\pi-I)$ and its minimum transposition length. Set $b_U=\dim U-\dim(U\cap L)$.

**Theorem 3.** The loss under this particular permutation equals $s$ if and only if $b_K=b_H=s$. Thus on a common independent set of lifted columns, every permutation supported there loses exactly its transposition length.

**Proof.** The pointwise fixed parts give loss at most $b_K,b_H$, each at most $s$. Conversely $b_H=s$ means that the pairing of $H$ with $L^\perp$ has rank $s$. Indeed its kernel on $H$ is $H\cap L$. Thus $L^\perp\cap H^\perp=0$. Since $\pi$ is orthogonal, $\operatorname{im}(\pi-I)=L^\perp$ by orthogonality and dimension. For $x\in D$ with $\pi x\in C$ the difference lies in both $L^\perp$ and $C+D=H^\perp$. It vanishes. The surviving intersection is exactly $K\cap L$, giving loss $s$ from $b_K=s$. On a common independent lifted set the restrictions of each code together with constants span all coordinate values on that set. They therefore surject onto the quotient by vectors constant on each cycle, proving the last assertion. ∎

Suppose only edges of a permitted swap graph may be used, with edge costs. There is also a polynomial optimum among sequences of **exactly $r$ swaps** causing loss $r$. For edge $ij$, use the two difference columns $p_i-p_j$ and $q_i-q_j$ from generators of $K$ and $H$. The answer is the cheapest common independent $r$-edge set in these two linear matroids. Every ordering of its swaps works.

To see this, common independence makes the edges a forest since every cycle has a signed telescoping relation. For any ordering of forest edges the permutation has one cycle per tree. Inductively each added edge joins two different components and merges their permutation cycles. On a tree, adjacent differences span all differences within it. Hence the dimensions $b_K,b_H$ are exactly the ranks of the two edge sets. Apply Theorem 3. Conversely any sequence of $r$ swaps with loss $r$ must have permutation length $r$. At every step the next swap merges two cycles, so the edges form a forest with those final cycle components. The same rank test proves necessity. Weighted matroid intersection under rank-$r$ truncation gives the minimum cost among such forests, with cardinality enforced before minimizing cost.

## Increasing an intersection by one dimension

The corresponding decision problem for an upward move is NP-complete, already over $\mathbb F_2$ with $\dim C=1$ and $C\cap D=0$. Given a binary code $D_0$ and positive target weight $w$ in its length range, append a zero coordinate to every word to form $D$. Generate $C$ by a word $x$ of weight $w$ with a one in the appended coordinate. The starting intersection is zero. A permutation makes it one-dimensional exactly when $D_0$ contains a word of weight $w$, since binary words of equal weight form one permutation orbit. This is a polynomial reduction from the exact codeword weight problem of Berlekamp, McEliece and van Tilborg. A permutation and row reduction give a polynomial verifier. [Berlekamp, McEliece and van Tilborg](https://authors.library.caltech.edu/records/aw9vs-ann16)

For this line case the least possible support is exactly the least Hamming distance from $x$ to an equal-weight word in $D$. Every unequal position must move and the two types of unequal positions have equal cardinality, so disjoint swaps attain equality. The same argument gives the minimum weighted support cost by replacing Hamming distance by weighted Hamming distance. Thus the support optimization in Theorem 2 has a computationally sharp distinction between the two directions of change.

## Relation to the catalog and verification

Li, Shi and Ling settle the binary complementary-pair existence problem in their paper. Official submission #591 formalizes that result. The theorems here determine support and cost for a specific pair, arbitrary target loss, and frozen positions. They also characterize optimal swap sequences when only specified pairs may be exchanged. The reduction uses relative intersections directly, and works in characteristic two without coordinate rescaling. [Li, Shi and Ling](https://arxiv.org/abs/2312.09482) · [Earlier site proof](https://github.com/Okidoki9903/unsolved-science/pull/591) · [Anderson et al., relative hulls](https://doi.org/10.1109/TIT.2024.3373550)

`CoordinateSwap.lean` proves the common-pair lemma, the exact kernel equation for a transverse rank-one update, and the decomposition of the old kernel along a pivot. The proofs of the matroid and cycle theorems are given above. `construct.py` implements the unweighted optimal-support construction over prime fields. It accepts a frozen-coordinate constraint. Run `python3 -B verify.py` for comparisons with actual permutations on every ordered pair of linear codes in $\mathbb F_2^4$, $\mathbb F_3^3$ and $\mathbb F_5^3$. The checker compares 110,864 frozen-set optima, 1,737 positive target budgets, 137,016 permutation length tests and 312 constructed minimum-support plans.
