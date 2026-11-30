# Homogeneous colorings of generalized Petersen graphs

For every n≥5 the exact minimum palette for a 2-homogeneous coloring of GP(n,2) is

| Circumference n | Minimum colors |
| --- | --- |
| 3 divides n | 3 |
| n=7 | No coloring with any palette |
| All other n | 4 |

In a 2-homogeneous coloring adjacent vertices have different colors and every open neighborhood contains exactly two distinct colors. Section 4 also gives the exact answer for every circumference at steps 1, 3 and 4. Together these classifications settle the two alternatives of Workshop Problems 5.1 and 5.2 throughout four infinite families. We also give the exact number of three-color solutions, and a terminating algorithm that decides both questions within GP(n,k) for any specified fixed k. The full conjectures across all bridgeless cubic graphs remain open here.

For the workshop's separate Problem 4.1, Section 5 independently reproduces Tanwar's published strong edge-coloring obstruction. It computes its entire counting polynomial using a general bridge formula and finds exactly 92,177,326,080 labeled seven-colorings of his 18-vertex example. The earlier finite site census already identified the GP(7,2) exception. [Workshop questions](https://arxiv.org/abs/2511.02892) · [Earlier site census](https://github.com/Okidoki9903/unsolved-science/pull/96) · [Tanwar](https://arxiv.org/abs/2607.23462)

## 1. Reading a coloring as a closed walk

GP(n,k) has outer cycle edges u_i u_(i+1), spokes u_i v_i, and inner edges v_i v_(i+k), with indices modulo n and n>2k. Set k=2 first. Read the ordered columns (u_i,v_i) as pairs of colors. In addition to the three edge inequalities the two tests are

    |{u_(i−1),u_(i+1),v_i}| = 2,
    |{v_(i−2),v_(i+2),u_i}| = 2.

A state is an ordered window of four columns satisfying all tests whose vertices are visible. A new column forms a directed transition if the five-column window satisfies all tests, after which the first column is discarded. Every closed walk of length n gives a coloring by reading its new columns around the ring. Conversely a labeled coloring determines the unique initial state at a fixed origin and the ensuing walk. Thus the trace of the n-th adjacency power counts labeled colorings without quotienting by rotations or by color permutations. These graphs are connected and bridgeless: the outer and inner edges lie on their corresponding cycles and a spoke lies on a cycle using a second spoke in the same inner component and an outer path.

## 2. Three colors and the exact enumeration

With three labeled colors the transition matrix A has 108 states. Strongly connected components give the following block determinants. The exact enumeration uses only four-column windows and is independent of n.

| Order of component | Number | det(I−tA_component) |
| --- | ---: | --- |
| 1 | 12 | 1 |
| 3 | 4 | 1−t³ |
| 6 | 6 | 1−t⁶ |
| 24 | 2 | 1−4t⁶−t¹² |

Here is a reproducible finite proof of the table. Enumerate the six ordered pairs of distinct colors, and keep each length-four word passing Section 1. Generate its at most six successors by appending one pair and testing the resulting word. For each vertex perform a directed reachability search. The equivalence classes of mutual reachability are exactly the diagonal blocks. For each block B start with D₀=1. Compute its integer traces by successive sparse matrix multiplication and set

    D_j = −(1/j) ∑_{i=1}^j D_(j−i) tr(B^i),    1≤j≤dim B.

Newton's identities identify these as the coefficients of det(I−tB). The included checker verifies every division and every row of the table. Since −t(d/dt) log det(I−tA)=∑_{n≥1}tr(A^n)t^n, three colors are available exactly at multiples of three. More precisely, start the count at 12 if 3 divides n and zero otherwise. If n=6m add

    36 + 12 [(2+√5)^m + (2−√5)^m].

These extra terms follow by factoring the last block determinant in the variable t⁶. The bracket is an integer with initial values 2,4 and recurrence L_m=4L_(m−1)+L_(m−2). Two colors cannot suffice, as a proper coloring on two colors makes each nonempty neighborhood monochromatic.

## 3. Four constructive colors and the unique exception

At the common starting state (01,12,20,01), the following sequences of appended columns form closed walks. Each two-digit entry gives outer then inner color.

| Length | Columns |
| ---: | --- |
| 3 | 12 20 01 |
| 8 | 21 10 02 23 01 12 20 01 |
| 10 | 21 12 32 23 13 30 01 12 20 01 |

Any concatenation closes, since all walks have the same four-column interface. For n≥8 use only 3's when n≡0 mod 3, prepend one 10 when n≡1, and prepend one 8 when n≡2. The smallest admissible n=5 uses the cyclic word 01 10 20 02 31 directly. The length-3 walk repeated twice covers n=6. Lean kernel-checks all three walks at the stated start, their lengths, and the coverage of all n≥8.

For n=7, an unrestricted-palette impossibility certificate works without choosing a color bound. At each cubic vertex the unique equal pair in its neighborhood has one of three choices. Identify this pair and require its common color to differ from the third neighbor. All original edges impose inequalities too. If a pair required to differ lies in one equality class, prune. If the search finishes without a conflict, assigning one fresh color per class constructs the required coloring. The independent enumeration for GP(7,2) terminates after 9,478 recursive calls, with every branch contradictory. The same procedure finds a coloring of GP(5,2) as a positive control.

## 4. A finite decision procedure for each fixed step k

For any cubic graph G, choose an equal pair at each neighborhood as in Section 3, contract the chosen equalities, and retain every edge inequality and all imposed third-neighbor inequalities. Call the resulting graph H. A loop makes this choice impossible. Otherwise proper q-colorings of H are precisely the q-colorings of G with this fixed pattern of equal pairs. Thus the number of labeled 2-homogeneous colorings is the sum of the ordinary chromatic polynomials of all such H, with looped terms equal to zero. A coloring singles out its unique pattern, so there is no multiplicity correction.

Every loopless H is a minor of G², because all pairs in its description have graph distance at most two. In GP(n,k) every edge of G² spans circular column distance at most 2k. Retain the first 2k columns in every bag, then slide a window of 2k+1 consecutive columns along the linear order. This path decomposition covers ordinary and wraparound edges and uses at most 8k+2 vertices per bag. Each vertex occurs in a contiguous interval of bags. Short rings can simply use a single bag. Contractions preserve the width bound: replace both contracted endpoints in every bag by their common label, whose occurrence intervals intersect in a bag containing their edge. Deletions preserve it as well. A graph with bags of size at most b is b-colorable, by eliminating a vertex at its final bag in nondecreasing order of final occurrence; remaining neighbors then share that bag. Therefore any unrestricted homogeneous coloring on this family can be compressed to at most 8k+2 colors, after its equalities are chosen.

For each of q=4 and q=8k+2, use states of 2k consecutive columns. Generate transitions by testing all visible spoke, outer and inner edge inequalities and both neighborhood cardinalities in the 2k+1-column window. Existence for each n>2k is exactly positivity of a diagonal entry of its n-th Boolean adjacency power. For a finite s-state matrix these powers repeat after at most 2^(s²)+1 terms by the pigeonhole principle; continue multiplication until the first repeat. Each resulting unary set of circumferences is ultimately periodic, with finite prefix and period both computable. Comparing the two sets decides whether Problem 5.1 holds for every circumference at this fixed k. Checking the period of the larger-palette set determines whether the noncolorable circumferences in Problem 5.2 are finite. The algorithm is finite, with a large dependence on k. The k=2 proof uses the smaller certificates in Sections 2–3.

### Exact classifications for steps 1, 3 and 4

The same method gives three more complete infinite families, over all n>2k.

| k | Minimum 3 | Minimum 4 | Impossible for every palette |
| --- | --- | --- | --- |
| 1 | 3 divides n | all other n | none |
| 3 | all n≥9 | n=8 | n=7 |
| 4 | all except 14,16,17,28 | 14,16,17,28 | none |

The independent checker `other_steps.py` grows valid windows one column at a time in lexicographic order. For a state s, repeatedly taking all successors computes the set of endpoints after exactly j transitions. The start reappears precisely at lengths of closed walks based there. When testing every start, renaming colors allows the first column to be fixed to 01.

For k=1, on three colors the 18-state graph has maximum outdegree one and every state with an outgoing transition first returns in three steps. Four colors give length 3, 4 and 5 loops at (01,12), covering every n≥3 by adding 3. For k=3 the 522-state three-color graph admits a return at every length from 9 to 14 and none at length 8. At (01,10,20,02,12,01) there are returns of length 10 and of every length from 15 through 24; these cover all n≥15 by adding 10. The checker supplies a four-color word at length 8. GP(7,3) is isomorphic to GP(7,2): interchange the layers and multiply indices by 2 modulo 7. A step 3 maps to −1 and a step 1 maps to 2.

For k=4 the 3,408-state three-color graph permits every circumference from 9 through 38 except 14, 16, 17 and 28. State 38, starting the enumeration at zero, has closed walks of lengths 10, 11 and 13. Their nonnegative sums include 39 through 48, hence every larger integer by adding 10. Four explicit cyclic words in the verifier cover the four three-color exceptions. All of these tests inspect a bounded transition graph and prove the assertions for every circumference.

## 5. A bridge formula and the strong coloring obstruction

Write P(G,q) for the number of strong edge-colorings with q named colors, so edges joined by a third edge must also differ. Cut a bridge uv and put a private pendant edge in its place in each of the two components, producing G₁⁺,G₂⁺. Let d₁,d₂ be the numbers of remaining ordinary edges incident with u,v. Write (x)_d for a falling factorial. For q≥1+max(d₁,d₂),

    P(G,q) = P(G₁⁺,q) P(G₂⁺,q) (q−1−d₁)_(d₂) / [q(q−1)_(d₂)].

Color the two sides independently. Their pendant colors must match, a fraction 1/q by color symmetry. Given their common color, the d₂ distinct colors at the second endpoint are an ordered uniform sample from the q−1 alternatives. They must avoid all d₁ colors at the first endpoint. These are exactly the cross-bridge restrictions, since all other conflicts are already seen within one augmented component. The probability ratio gives the formula whenever both local coloring sets are nonempty; an empty set makes both sides zero. The bridge and the d₁+d₂ adjacent edges form a clique of conflicts, so the exact strong chromatic index is the maximum of the two augmented indices and 1+d₁+d₂.

Use Tanwar's graph Q on triangles (0,1,2), (3,4,5), (6,7,8), with additional edges 03,16,47,58. Vertex 2 is the attachment point. The cubic graph H joins two copies at their attachment points by one bridge. Every vertex belongs to exactly one triangle, and no edge has two common neighbors, proving claw- and diamond-freeness. Contracting the triangles yields a core with a double edge. This distinguishes the stated diamond-free problem from the narrower simple-base question.

The coefficients of P in the basis (q)_j, starting at j=7, are as follows. All preceding coefficients vanish.

| Graph | Coefficients in increasing j |
| --- | --- |
| Q | 126, 836, 1285, 766, 204, 24, 1 |
| Q with a pendant edge at 2 | 252, 2634, 5976, 5115, 1990, 372, 32, 1 |

The verifier builds the conflict graph directly from edge endpoint sets and partitions its vertices into independent classes. Introducing a new class only at first use enumerates each unlabeled partition exactly once. Choosing which unassigned vertex to process is deterministic on the current partitions. A j-class partition has (q)_j labeled realizations. Thus Q has 635,040 seven-colorings and the pendant extension has 1,270,080. The bridge formula with d₁=d₂=2 gives 92,177,326,080 for H, and zero with six colors. This independently verifies the published negative answer to the unrestricted diamond-free question in Problem 4.1 and extends it with the polynomial and exact multiplicity. The source's simple-base variant remains open in general. [Tanwar’s construction](https://arxiv.org/abs/2607.23462) · [Arevalo’s independent obstruction](https://fabianarevalo.com/strong-truncations) · [Labbate–Romaniello positive classes](https://arxiv.org/abs/2610.41950)

## Verification and scope

Run `python3 check.py`, `python3 other_steps.py`, and `python3 strong_counts.py` separately. The former checks the entire finite determinant certificate and unrestricted obstruction, and the latter checks the strong coloring polynomials. The Lean file covers the constructive closed walks and coverage theorem. The transfer correspondence, contraction argument, and bridge gluing are proved above. The earlier #96 search checked general cubic graphs only through a finite order. Our all-n classification uses no assumption extrapolated from that search. [Earlier homogeneous census](https://github.com/Okidoki9903/unsolved-science/pull/96) · [Earlier strong-color search](https://github.com/Okidoki9903/unsolved-science/pull/97)
