# Which covers make inner and outer definability equivalent?

He, Ge and Qian's Questions 1.2 and 4.1 concern three different tests on a subset X. Write E for the existential operator and A for the universal operator of Definition 2.5. The predicates are E(X)=X, A(X)=X and E(X)=A(X). The third compares the outputs and can hold even when their common value differs from X.

For a finite cover, both fixed-point implications in Question 4.1 hold for every X exactly when each point can reach just one maximal neighborhood class. The stronger implication from equal outputs to either fixed point holds for every X exactly for Gr-coverings. We give all three predicates and their precise counts for every finite cover. Arbitrary cover size is also allowed in the structural characterization below. The previous catalog audit supplied a three-point counterexample to both unconditional implications; the classification here includes both positive and negative cases.

## Reading the operators from the maximal classes

Write x≤y when y belongs to N(x), the intersection of the cover blocks containing x. The relation is reflexive and transitive since any block containing x also contains y. Conversely every preorder is realized by the cover consisting of its principal up-sets. Identify equivalent points for which x≤y and y≤x. A terminal class is a maximal class in the resulting partial order. Denote by T(x) the nonempty set of terminal classes above x. Throughout this section the universe is finite. For any X let F be the set of terminal classes wholly contained in X, and H those that meet X. Then, exactly,

    x∈E(X)  iff  T(x) intersects F;
    x∈A(X)  iff  T(x) is a subset of H.

Indeed E asks whether some y≥x has its principal up-set entirely in X. Above that y lies a terminal class wholly in X, and conversely one may pick y in such a class. A asks whether for each y≥x some z≥y belongs to X. Testing this at terminal y is necessary, and any y has a terminal successor to give sufficiency.

These formulas determine all attainable ordered pairs of outputs. Each terminal class may be full or empty; one of size s≥2 may also be partial. Distinct choices give distinct ordered pairs, since the outputs on a terminal class detect each of these three possibilities. If q elements lie outside terminal classes, the number of inputs realizing a given ordered pair is

    2^q times the product of (2^s−2) over its partial terminal classes.

In particular, nonterminal memberships can change whether an input is a fixed point even though they never change its two outputs.

## The exact census

For a terminal-class selection S write Eₛ={x:T(x) meets S} and Aₛ={x:T(x)⊆S}. Each has exactly S as its full and hit terminal classes. The two formulas show that these are precisely the E-fixed and A-fixed inputs respectively, and for either family its index S is unique. Form the hypergraph on the m terminal classes with one hyperedge T(x) per x. Singletons count as vertices. Let c be its number of connected components.

| Input predicate | Number of subsets |
| --- | ---: |
| E(X)=X | 2^m |
| A(X)=X | 2^m |
| E(X)=A(X) | 2^(c+q) |
| All three equal | 2^c |
| Exactly the E-fixed predicate | 2^m−2^c |
| Exactly the A-fixed predicate | 2^m−2^c |
| Exactly equal outputs | 2^c(2^q−1) |

To see the equal-output condition, partial terminal classes are impossible since their two outputs differ on the terminal elements themselves. With pure terminal classes, equality holds precisely when no T(x) contains both colors. This means S is a union of components, with arbitrary nonterminal memberships. For a common fixed point the nonterminal memberships must match the common value too. Any two of the three predicates imply the third, accounting for the remaining rows. For example, a two-point strict chain has both fixed-point implications universally but has inputs with two empty outputs and a nonempty input.

It follows that each fixed-point implication universally holds if and only if m=c, equivalently every T(x) is a singleton. The same condition governs either fixed-point predicate implying equal outputs. Equal outputs universally imply either fixed-point predicate if and only if q=0, equivalently the preorder is symmetric and the neighborhoods partition the space. This is precisely the source's Gr condition. Thus Gr is necessary for the stronger three-predicate theorem and directed cones suffice for the two fixed-point implications.

## Arbitrary universes

The unrestricted condition for the two fixed-point implications is that for every x and y,z≥x there exists t≥y,z. The E operator is closure of interior in the topology of up-sets, and A is interior of closure. The directed-cone condition is the classical extremal disconnectedness condition for these Alexandrov spaces. Here is a direct proof in the cover notation.

If X=E(X), it is downward closed. Suppose x∈X and y≥x. Some z≥x has its whole up-set in X. A common upper bound t of y,z belongs to X. Hence x∈A(X). Conversely for x∈A(X) choose y≥x in X and use downward closure. This proves E-fixed implies A-fixed. Complementation interchanges the operators and gives the reverse implication. If directedness fails, let y,z≥x lack a common upper bound and take X to consist of all points compatible with y (having a common upper bound with y). This is E-fixed: a common upper bound witnesses an entire up-set contained in X, while downward closure gives the reverse inclusion. Although x∈X, no successor of z lies in X, so x∉A(X). Its complement witnesses failure in the opposite direction.

If x≤y but y is not below x, the singleton {x} has both outputs empty. No principal up-set fits in {x}; and any w either has x outside its up-set, or can extend through x to y, above which x cannot be found. This proves necessity of symmetry for equal outputs to imply either fixed-point property, even without finite terminal classes. If the relation is symmetric, each neighborhood is a class, and equality of the two tests says exactly that each class is full or empty. The terminal formulas themselves apply whenever terminal classes are cofinal.

## Distance and complexity of correcting a subset

Given the terminal incidences, finding a closest common fixed point in Hamming distance takes independent majority decisions on components: assign a point to the component containing T(x) and choose its majority input label. Finding a closest subset with equal outputs uses the majority over terminal elements alone and retains all nonterminal labels. Ties in either rule permit both assignments.

Finding a closest E-fixed subset is NP-hard even for height-two covers with singleton terminal classes. In a Set Cover instance with m sets covering its universe, create a terminal for each set and m+1 incomparable copies of each element underneath exactly the terminals of sets containing it. Take X to contain all element copies and no terminal. An E-fixed choice of terminals S has Hamming loss |S|+(m+1) times the number of uncovered elements. The all-sets choice costs at most m, so a minimum loss is exactly the minimum cover size. Build the actual input cover from principal up-sets. The threshold decision problem is in NP by the operator test. Complementation gives NP-completeness for closest A-fixed subsets as well.

For an E-fixed input with index S its distance to its paired A-fixed input is the number of hyperedges T(x) cut by S, counting multiplicities. Every graph cut is realizable by taking singleton terminals for the vertices and one nonterminal with its two endpoints above it per edge. Hence maximizing the discrepancy of these paired fixed points is NP-hard already at height two. The difference between the two correction problems and the component majority rule follows from the same formulas.

## Verification and prior work

The Lean certificate proves the directed-cone equivalence for E-fixed implying A-fixed, complementation, the two terminal tests and the nonterminal singleton obstruction. The manuscript derives the counts and complexity results. The independent enumeration checks 389 labeled preorders through four points, all 5,930 subset inputs on them, and 115 separately reconstructed genuine covers through three points.

[He, Ge and Qian, definitions and questions](https://publications.waset.org/7038.pdf) · [Ge and Li, preceding definitions](https://publications.waset.org/7856.pdf) · [Earlier unconditional counterexamples](https://github.com/Okidoki9903/unsolved-science/pull/668) · [Topological interpretation of directed frames](https://pmc.ncbi.nlm.nih.gov/articles/PMC6423016/) · [Karp, reducibility and the covering and cut problems](https://doi.org/10.1007/978-1-4684-2001-2_9).
