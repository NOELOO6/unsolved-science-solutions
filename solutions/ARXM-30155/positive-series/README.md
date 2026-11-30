# Deciding convergence of positive series

Niculescu and Prăjitură ask for an algorithm deciding whether a positive series converges (Problem 2) and ask when weighted upper density forces divergence of a harmonic subseries (Problem 3). We answer the algorithm question for programs giving exact rational terms and for computable real terms with a specified precision. We also give a necessary and sufficient criterion for the weighted question with arbitrary positive term costs.

**Decision theorem.** On the promise of a total term algorithm, convergence is Σ⁰₂-complete and divergence Π⁰₂-complete. Hard instances can have strictly decreasing positive rational terms, regular variation of index −1 and n a_n → 0. A second family consists of strictly completely monotone Hausdorff moments with the same regular variation, including a prescribed asymptotic relation for every fixed finite difference. Every nonnegative left-computably-enumerable real α can be encoded so the sum is exactly 7/4+α in the rational family and (log 2)(7/4+α) in the moment family.

**Density theorem.** For harmonic costs, positive upper density with weight φ forces divergence for every set precisely when liminf φ(n)/n>0. Otherwise even infinite weighted upper density is compatible with a convergent subseries. Section 5 gives the criterion for arbitrary positive costs and recovers the prior simultaneous iterated-log counterexample. The ordinary bounded-partial-sums test remains an exact mathematical criterion.

## 1. Input and complexity

An input program computes a_n∈ℚ on request n, or returns rationals within 2^(−k) of a_n on request (n,k). We promise that the program is total and satisfies the term assumptions. The complexity claim concerns deciding convergence on this promised domain. It does not include checking validity or totality of arbitrary input programs.

For positive rational terms, boundedness of the partial sums reads “there exists an integer B such that for every N, S_N≤B”. Equivalently, no finite computation certifies that some partial sum exceeds B; this gives a Σ⁰₂ predicate even when program indices are used. With computable real terms, strict exceedance is still recognizable by rational lower approximations, so the same upper bound applies.

For hardness we use FIN, the set of indices of finite computably enumerable sets. To recall its completeness, for a predicate ∃k ∀t R(e,k,t) with R decidable, at stage s pick the least k≤s passing the tests t≤s, or s+1 if none passes. This nondecreasing candidate eventually stabilizes exactly if a true witness exists. Emit a fresh integer each time the candidate changes. The resulting set is finite exactly in the positive instances. FIN itself is expressed by an eventual bound on the enumeration. A single-step enumeration can always arrange at most one fresh output at each numbered stage. The following construction places one unit of mass per such output. [Computability notes, §16](https://math.berkeley.edu/~marks/notes/computability_notes_v1.pdf)

## 2. A positive decreasing weight with a prescribed sum

Number stages j=1,2,… . Choose a computable nonnegative integer L_j. At stage j concatenate L_j copies of 2^(−j) followed by the j positive terms

    2^(−j) (1−m/(2j)),     m=0,…,j−1.

Call the resulting sequence b_0,b_1,… . It is nonincreasing and tends to zero since every individual stage is finite. Adjacent ratios b_(k+1)/b_k tend to one, even across stages: every changing step in stage j and its transition to the next stage has relative decrement at most 1/(j+1). The first term of the next stage is always 2^(−j−1). Consecutive weights therefore differ by at most a factor two throughout.

The mass of a stage's ramp is (3j+1)2^(−j)/4. Its tail after stage J is (3J+7)2^(−J)/4 by telescoping. In particular the total ramp mass is 7/4 and

    ∑ b_k = 7/4 + ∑ L_j 2^(−j).                              (1)

For the reduction, set L_j=2^j upon a fresh output at stage j and zero otherwise. This is total and uniform in the enumerator, including on infinite enumerations. For the more general range theorem, take any computable nondecreasing sequence of nonnegative dyadics tending to α. Round its j-th value down on the 2^(−j) mesh, optionally first truncating it at j. The resulting q_j are still nondecreasing with the same limit. Starting q_0=0, set L_j=2^j(q_j−q_(j−1)). These are nonnegative integers and (1) gives 7/4+α. The construction also allows α=+∞.

## 3. Exact rational terms with regular variation

For n≥1, let k=floor(log₂ n), m=2^k and H_k=∑_{v=m}^{2m−1}1/v. Define

    a_n = b_k / (n H_k).

Every term is a computable positive rational. Each dyadic bin has exact sum b_k, proving the first sum formula. Inside each bin the terms decrease strictly. To check the boundary, compare 1/v with 1/(2v)+1/(2v+1). Their difference divided by the latter sum is 1/(4v+1). Thus H_k/H_(k+1) ≤ 1+1/(4m+1). Since (2m−1)(1+1/(4m+1))<2m and b_(k+1)≤b_k, the boundary step also decreases strictly.

H_k tends to log 2 by Riemann sums. For fixed λ>0 the dyadic bin indices of n and floor(λn) differ by a bounded integer. Since adjacent b ratios tend to one, a_floor(λn)/a_n → 1/λ and n a_n → 0. This is regular variation of index −1. The family therefore proves Σ⁰₂-hardness under all these restrictions. For the decision result alone the simpler formula b_k/n also works, since each bin then has mass between b_k/2 and b_k.

For example, a noncomputable finite left-c.e. α yields exact rational terms with a noncomputable finite sum by (1). Such a series admits no computable modulus of convergence, since a computable tail bound together with the exact partial sums would compute its sum.

## 4. Strict complete monotonicity and every finite difference

Set w(s)=b_floor(log₂(1/s)) for 0<s≤1. For n≥0 let

    h_n = ∫₀¹ (1−s)^n w(s) ds.

These are moments of a positive density under t=1−s. They are uniformly computable real numbers. Integrating each dyadic cell exactly uses rational powers at rational endpoints. Omitting (0,2^(−K)) has error at most 2^(−K) since 0<w≤1. This is an explicit precision algorithm. By monotone convergence,

    ∑_{n≥0} h_n = ∫₀¹ w(s)/s ds = (log 2) ∑ b_k.

For Δh_n=h_(n+1)−h_n one has (−1)^l Δ^l h_n=∫ s^l(1−s)^n w(s) ds>0 for every l≥0 and every n. For each fixed l the sharper asymptotic is

    (−1)^l Δ^l h_n ∼ l! b_floor(log₂ n) / n^(l+1).            (2)

Indeed substitute y=ns, multiply by n^(l+1)/b_floor(log₂ n), and extend the integrand by zero beyond n. For fixed y>0 the two dyadic indices differ by a bounded amount and the weight ratio tends to one. The exponential factor tends to exp(−y). For y≤1 the weight ratio is at most one. For 1≤y≤n the two dyadic indices differ by at most ceil(log₂ y), and each adjacent ratio is at most two in the increasing-weight direction. The ratio is therefore at most 2y. The integrand is dominated by (1+2y)y^l exp(−y); integrating the pointwise limit proves (2). In particular h_n is regularly varying with index −1, n h_n→0, and all fixed scaled differences have the same limiting ratios in the finite and infinite cases. The support and the moment formula establish the entire infinite collection of sign conditions without symbolically testing derivatives.

## 5. Which weighted densities force a divergent subseries?

Let u_i>0 be arbitrary costs and let φ(n)>0 tend to infinity. For c>0 let D_c(n) be the sum of the cheapest ceil(cφ(n)) costs among u_1,…,u_n. Give D_c(n) value +∞ when that many entries are unavailable. The following are equivalent.

1. Every A with ∑_{i∈A}u_i finite has |A∩[1,n]|/φ(n) → 0.
2. For every rational c>0 one has liminf_n D_c(n)>0.

If the density ratio has positive limsup, choose rational c>0 so the count exceeds 2cφ(n) infinitely often. Discarding any fixed initial segment still leaves at least ceil(cφ(n)) entries at all sufficiently large such n. The residual cost is at least D_c(n). Under condition 2 this contradicts the arbitrarily small tail of a convergent subseries. Conversely if D_c(n) has liminf zero, choose increasing n_j with D_c(n_j)<2^(−j). Select a cheapest set of that size at each n_j. Their union has cost at most one by subadditivity and upper density at least c. No monotonicity of the costs is required. This proves both directions.

For u_i=1/i and liminf φ(n)/n>0, each feasible collection of ceil(cφ(n)) entries costs at least cφ(n)/n, as required. If liminf φ(n)/n=0, choose n_j arbitrarily large with φ(n_j)/n_j≤2^(−3j), 1/n_j≤2^(−2j), for j≥2. Take the last ceil(2^j φ(n_j)) entries at n_j. Their fraction of [1,n_j] is at most 2·2^(−2j), so their harmonic cost is at most 4·2^(−2j). The union has finite cost and its weighted upper density is infinite.

For φ₁(n)=n/log n this gives infinite upper density. Every fixed iterated-log denominator in Problem 3 eventually dominates log n, so the same set works simultaneously. The published Powell–Šalát work on harmonic subseries and density predates the source question. The earlier site submission already supplies a formal simultaneous counterexample. Our additional statements are the algorithm classification and regular families, and the cheapest-cost criterion for arbitrary weights. [Prior formal solution](https://github.com/Okidoki9903/unsolved-science/pull/579) · [Prior-art record](https://github.com/Okidoki9903/unsolved-science/pull/1317)

## Verification

Run `python3 check.py` for exact finite enumeration, rational-bin, density-minimization, and complete-monotonicity checks. The supporting Lean file proves equivalence of stage boundedness, bounded comparison of dyadic sums, the ramp identities, and the tail extraction inequality. The computability reduction, representation of the term algorithms, infinite limits and measure arguments are established in the manuscript. [Original paper, Problems 2 and 3](https://arxiv.org/abs/1201.5156) · [Authors' published paper](https://www.aos.ro/wp-content/anale/MVol6Nr1Art.5.pdf)
