# An arithmetic criterion for absorption and domination in generalized de Bruijn digraphs

In GB(n,d), 2≤d≤n, vertex x has arcs to dx,dx+1,…,dx+d−1 modulo n. An absorbant contains each vertex or one of its out-neighbors. A dominating set contains each vertex or one of its in-neighbors. Write a(n,d) and γ(n,d) for their respective minimum sizes.

Shan–Cheng–Kang's Problem 3, restated by Marimuthu and Johnson in §1, asks for a necessary and sufficient condition for a=γ. We give an arithmetic criterion for all parameters, with a number of tests bounded by the order-to-degree ratio alone, independent of graph size at fixed ratio. It yields closed formulas on the next two high-degree bands beyond Kuo–Fu's n≤4d and an obstruction in every sufficiently large near-multiple family. The proof also gives γ≤a whenever gcd(n,d)=1.

## The exact test

Put k₀=⌈n/(d+1)⌉, H=gcd(n,d−1). Dong–Shan–Kang's consecutive minimum dominating-set theorem gives

    K = γ(n,d) = k₀ + 1[(d+1)k₀−n < k₀ mod H].

Indeed the out-neighbors of k consecutive vertices form an interval of length dk. When n>dk, covering its complement by the selected interval is equivalent to (d−1)x ≡ k−i mod n for some 0≤i≤(d+1)k−n. If n≤dk, containment already holds. Their theorem supplies consecutiveness and the two possible sizes.

Define A(n,d,k) by the gap and residue rules below. **The requested criterion is A(n,d,K) and failure of A(n,d,K−1).** Each predicate requires at most (2k+1)^k times a polynomial in k integer operations, on integers of O(log n+log k) bits. No graph on n vertices is needed. The test also determines a alone by finding the first successful k between k₀ and ⌈n/d⌉.

1. Return true for n≤kd. A selection with gaps ≤d meets every d-long out-interval. Return false for n>(d+1)k since one selected vertex covers at most d in-neighbors plus itself. Otherwise write n=kd+h, 1≤h≤k. Put g=gcd(n,d), N=n/g and D=d/g, so gcd(N,D)=1 and g divides h.
2. Enumerate j=1,…,k with n−jd≤k. Enumerate integer deviations e₀,…,eⱼ₋₁ with sum N−jD, positive-part sum E≤⌊k/g⌋ and all D+eᵢ>0. Set b₀=0, bᵢ₊₁=bᵢ+D+eᵢ. Keep the j positions b₀,…,bⱼ₋₁. Form a list Q by including bᵢ+1 through bᵢ+eᵢ whenever eᵢ>0. It is nonempty since N>kD.
3. For each slot (i,u), 0≤i<j, 0≤u<g, place the index i, **with multiplicity**, in bucket (d bᵢ+D u) mod N. Choose q₀∈Q. For each nonempty bucket z try c=(q₀−z) mod N. Require gcd(N,d−1) to divide c. For every q∈Q its bucket (q−c) mod N must contain exactly g entries. Across these buckets let J be the set of distinct indices represented. Return true if gE+j−|J|≤k for any such choice. Otherwise return false.

**Proof.** Partition the n vertices into N cyclic blocks of g consecutive positions. The out-neighborhood of a source x consists of D blocks beginning at block Dx mod N. A selected vertex set occupies j blocks; after a translation t their coordinates can be written t+bᵢ. Exactly E possible starting blocks, those in t+Q, have out-intervals missing all occupied blocks. Each has g distinct sources, and the sources of different bad starts are disjoint. They must all be selected. Hence gE≤k and N−jD≤E. This proves the search bounds, including j≥1. Each deviation is bounded in absolute value by k/g since the sum is positive. Cyclic rotations give equivalent patterns.

The available source slots in these blocks are x=g(t+bᵢ)+u. The equation Dx=t+q modulo N becomes

    (d−1)t + d bᵢ + D u ≡ q (mod N).

As t varies, c=(d−1)t runs exactly through the multiples of gcd(N,d−1). For q∈Q all g sources are available iff the tested bucket has g entries. Selecting all forced slots covers |J| occupied blocks. One arbitrary extra selection in each remaining block gives exactly gE+j−|J| vertices. Every source is now either selected or has an out-neighbor in an occupied block. Conversely every absorbant of this pattern pays at least this cost. This proves the test. It permits several forced slots in the same block.

## A uniform period and a divisibility obstruction

Fix k and 1≤h≤k, set n=kd+h. For **n>9k³ and d>k**, the truth of A depends, within each g=gcd(d,h) stratum, only on the residue of D=d/g modulo

    lcm(k, h/g, k+h).

More strongly, **if h does not divide k, then a(kd+h,d)=k+1 throughout this range.** Thus merely having a positive surplus h that fails to divide k prevents attainment of the counting bound for every sufficiently large degree, including coprime and noncoprime cases.

To prove this, d>k forces j=k since otherwise n−jd>k. Put u₀=h/g. Write bᵢ=iD+Bᵢ where |Bᵢ|≤k/g. Each q has the form iD+Bᵢ+t with 1≤t≤k/g. Comparing any slot with a chosen anchor slot for q₀ asks whether N=kD+u₀ divides a quadratic P(D)=aD²+bD+c, the difference of the two slot expressions minus the difference of the two holes. Here |a|≤gk, |b|≤4k and |c|≤4k/g. The identity

    k² P(D) = (kD+u₀)(akD+bk−au₀) + R,
    R = au₀²−bku₀+ck²

implies N divides R for every match. Its absolute value is at most 9k³/g<N, so a match requires R=0. In that case the quotient is integral exactly when k² divides akD+bk−au₀; this depends only on D modulo k. The anchor test gcd(N,d−1) | c_anchor has period k+h in D, since that gcd divides gN−k(d−1)=k+h and all its arguments are integer polynomials in D. The condition gcd(D,u₀)=1 has period u₀. All positive gap constraints hold throughout the stated range since D>k/g. This proves periodicity.

Every matched pair of slots and holes has R=0, so its slot-expression difference is exactly its hole difference after setting D=−u₀/k as a rational number. Let L=k/gcd(k,u₀) and write u₀/k=v/L in lowest terms. All hole values lie in (1/L)ℤ at this substitution. A slot in block i evaluates to

    g i v²/L² − g Bᵢ v/L − u v/L.

Therefore L divides g(i−i′) for any two forced slots, as v is coprime to L. The forced block indices belong to a single residue class modulo L/gcd(L,g)=k/gcd(k,h). It has gcd(k,h) members among the k indices. There are gE≥h forced slots, and a feasible set of size k in k occupied blocks has precisely one slot per block. Hence h≤gcd(k,h), which is equivalent to h dividing k. If h fails to divide k, the upper bound ⌈n/d⌉=k+1 finishes the proof.

## Closed formulas beyond four times the degree

For k=4 or 5, d≥k and n=kd+h with 1≤h≤k, the following are exactly the cases a=k. In every other case of the table a=k+1.

| k | h | When a=k |
| --- | --- | --- |
| 4 | 1 | d is not 1 modulo 5 |
| 4 | 2 | d is not 1 modulo 3 |
| 4 | 3 | d=5 |
| 4 | 4 | d is not 1 modulo 8 |
| 5 | 1 | d is not 1 modulo 6 |
| 5 | 2 | d∈{5,6,7} |
| 5 | 3 | d∈{6,8} |
| 5 | 4 | d=6 |
| 5 | 5 | d is even |

For d≥6 this gives every value on 4d<n≤6d, since outside the listed narrow strips k₀d≥n and a=k₀. For 2≤d≤5 the exact arithmetic test applies unchanged. For example, n=5d+2 and d≥8 has absorbant number six throughout; its domination number is five except where the stated congruence for K makes it six.

The table has a finite reproducible proof. Check all d from k through 9k² with the exact predicate. Above that bound check one large representative of every eligible residue in each period proved above. The displayed table conditions themselves have these periods: for k=4 they divide 5,3 or 8, for k=5 they divide 6 or 2, and the sporadic entries are all below the cutoff. Where a divisor is lost on passing from d to D, the conditions still repeat on the tabulated D periods. The verifier performs 1,669 finite and 556 stable checks. A separate raw-subset enumeration on every pair 2≤d≤n≤17 tests both orientations, the minimum sizes and the equality condition.

## Coprime order and degree

Suppose gcd(n,d)=1. Put H=gcd(n,d−1) and write d=tH+1. For a selected y its d in-neighbors are d⁻¹(y−i) mod n, 0≤i<d. Modulo H, the inverse of d is one: each class occurs t times, and the class of y one extra time. Including y gives a second extra occurrence there, counted with multiplicity even for a loop. A k-element absorbant with kⱼ choices in a residue class j must satisfy n/H≤tk+2kⱼ for every j. Taking a least populated class gives (d+1)k−n≥2(k mod H). At k=k₀ this implies the consecutive domination criterion. Since γ≤k₀+1 and a≥k₀, we obtain γ≤a for all coprime (n,d). This treats that subfamily of the source's separate Problem 1. The equality criterion above also handles all noncoprime inputs.

## Sources and certificates

[Shan, Cheng and Kang](https://doi.org/10.1016/j.ipl.2007.07.007) posed the questions. [Marimuthu and Johnson](https://doi.org/10.12785/amisl/020102) settled Problem 4 and specific equality cases of Problem 3. [Kuo and Fu](https://combinatorialpress.com/ars-articles/volume-118-ars-articles/the-absorbant-number-of-generalized-de-bruijn-digraphs/) determined absorption for n≤4d. [Dong, Shan and Kang](https://doi.org/10.1016/j.disc.2015.03.011) determined domination. The exact-divisibility efficient-absorbant case has also been settled in [Discrete Optimization](https://doi.org/10.1016/j.disopt.2017.01.005). Those conclusions are credited here. The block criterion, period, stable divisibility obstruction and further band calculations are proved above. [Catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/1078).

Run python3 -B verify.py for the two independent finite checks. The Lean file verifies translation, quadratic elimination and the integral-quotient shift, and the final divisor implication. The graph equivalence and stable index-class argument are in the manuscript.
