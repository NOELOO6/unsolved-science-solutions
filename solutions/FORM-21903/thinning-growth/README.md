# Which sequential growth laws survive uniform thinning?

For the scale-running extension in File PF-0, requiring discrete general covariance already forces the ratios of the stage weights to be constant. Consequently the antichain remains the only exactly thinning-consistent law in that generic covariant class. With birth-order covariance relaxed, explicit running weights give a nontrivial thinning-consistent law. Beyond the weight ansatz there are also intrinsic covariant laws. Finally we give a larger exactly consistent growth model with every stable intermediate link exponent 0<α<1, including a formula for the source's conditional mean over births. That last model has a calculable birth-label covariance defect.

Here “uniform thinning” means taking a uniformly chosen m-subset of N vertices and restricting the partial order. Discrete general covariance (DGC) is the distinct requirement that all naturally labeled histories of the same unlabeled final order have equal probability. In all constructions new elements are maximal at birth.

## Running weights with and without covariance

At stage n allow any row t(n,0),…,t(n,n) of nonnegative weights with t(n,0)>0. Normalize t(n,0)=1 separately in each row. Assign to each possible past ideal of size v with l maximal elements weight

    λₙ(v,l)=Σ_{k=l}^v binom(v−l,k−l)t(n,k).

The normalizer Zₙ=Σₖ binom(n,k)t(n,k) is independent of the current order: a k-subset generates a unique down-set, and those generating the designated ideal must contain its maxima. Let the first n births form an antichain, an event of positive probability. Fix k≤n of them. Compare two specific next births, one with precisely these k predecessors, the other with no predecessors. These two additions can be made in either order and yield naturally labeled histories of the same unlabeled poset. For k≥1 the respective path probabilities, conditional on the prefix, are t(n,k)/(Zₙ Zₙ₊₁) and t(n+1,k)/(Zₙ Zₙ₊₁). Thus DGC forces equality for every column at every adjacent pair of stages. Iterating gives t(n,k)=t(k,k) for all n≥k. Without row normalization it forces the corresponding ratios to t(n,0) to agree. Only these swaps on antichain prefixes were needed. The source's fixed-row thinning no-go in §2 now applies and forces all positive-index weights to vanish. This extends that result without invoking a new Bell causality axiom.

If only exact thinning of the order laws is imposed, allow just weights t(n,0)=1 and t(n,n)=p/(1−p) at stages n≥1, with 0<p<1. Each birth is an isolated addition with probability 1−p or a post above the whole past with probability p. For i<j, i precedes j precisely when j is a post. Every fixed subsequence therefore has its own original law. The redundant mark on its first vertex has no effect. This gives exact consistency even conditional on the retained indices. Conversely in this empty-or-full family suppose stage n uses a deterministic post probability pₙ. The comparability probability of two uniformly sampled vertices at size N is Σ_{j=2}^N(j−1)pⱼ₋₁/binom(N,2). Equality with p₁ for every N, followed by subtraction at consecutive sizes, forces pₙ=p₁. The preceding swap proof shows exactly why the interior examples fail DGC.

## A covariant family outside the running-weight ansatz

Consider the class of disjoint unions of chains. A naturally labeled history at stage n is in bijection with a partition of [n]: order each block by birth label. DGC means that the probability of a given partition depends only on the multiset of block sizes, i.e. exchangeability. Deletion of the last birth is restriction to [n−1]. Thus within this class, covariant sequential laws are exactly exchangeable partition processes, or, by Kingman's representation, mixtures of paintboxes including dust. All are consistent under uniform thinning.

For a concrete intrinsic transition start with a single vertex and take θ>0. At size n extend any specific chain of length j with probability j/(n+θ), and start a new singleton with probability θ/(n+θ). The probability of a partition with b blocks is proportional to θᵇ times the product of (j−1)! over its block sizes, with a normalizer depending only on n. These probabilities prove DGC directly. Both a chain and an antichain of size two have positive probability, yet a three-point fork is impossible. A positive-volume sprinkling in a causally convex neighborhood of a nondegenerate Lorentzian manifold of spacetime dimension at least two assigns positive probability to a fork: choose three small open sets with the first timelike before the other two, which are mutually spacelike. In a connected one-dimensional time interval all pairs are comparable. Thus consistency does not characterize those sprinklings. The chain law uses just the current order and the component sizes.

## Any intermediate link exponent in a sampling-consistent growth law

Fix 0<α<1, a bottom-birth probability 0<q<1, and probabilities pⱼ=c j^(−1/α), j≥1, with c the normalization constant. Choose iid marks. A bottom mark has color j with conditional probability pⱼ. A tip mark has unconditional probability 1−q. Among earlier and later vertices put a relation exactly in these two cases:

* both are bottom with the same color;
* the earlier is bottom and the later is a tip.

The relation is transitive, and the same test on any increasing subsequence gives exactly its induced order. Hence the unlabeled laws satisfy every uniform thinning equation. This is a declared marked sequential law and introduces no spatial coordinates or metric. If only a Markov rule on finite unlabeled orders is desired, use the probability of each successor shape given the current shape under this construction (finite shapes form a discrete space). Starting from the empty order these kernels reproduce the same one-size laws by induction. They need no accessible latent labels. No claim of Lorentzian reconstruction is required.

A tip born with v predecessors sees all prior bottom vertices. Its direct parents are exactly the last bottom of each represented color, so its link count is Kᵥ, the number of occupied colors in v iid draws. A bottom vertex with v>0 predecessors has one direct parent. The exact mean for tips is

    E Kᵥ = Σⱼ [1−(1−pⱼ)^v] ~ Γ(1−α)c^α v^α.

Indeed the count ν(x) of pⱼ≥x is asymptotic to (c/x)^α and bounded above by it. Integrate v(1−x)^(v−1)ν(x) on [0,1] and substitute y=vx. Dominated convergence applies using exp(−y/2)y^(−α) for v≥2. Occupancy indicators have nonpositive covariances because (1−pᵢ−pⱼ)^v≤(1−pᵢ)^v(1−pⱼ)^v, so Var(Kᵥ)≤E Kᵥ. In particular the normalized link count for a tip converges to the same constant in probability.

The law also gives the statistic without conditioning on a vertex's type. Choose one birth uniformly in the first N. For 1≤v<N put

    A_N(v)=((1−q)/q) Pr(Bin(N,q)≥v+1),
    B_N(v)=Σⱼ Pr(Bin(N,q pⱼ)≥v+1).

The exact conditional mean number of links, given past size v, is

    (A_N(v) E Kᵥ + B_N(v))/(A_N(v)+B_N(v)).

Indeed A_N is the expected number of tips in that bin: sum (1−q)Pr(Bin(t,q)=v) over 0≤t<N, and multiply and divide by q to count the (v+1)st bottom arrival. Bottom color j has exactly one birth in that bin iff its final count is ≥v+1, giving B_N. The independence of colors from bottom-arrival times proves the numerator formula.

Let v/N→s with 0<s<q and s unequal to any q pⱼ. The binomial law of large numbers gives A_N→(1−q)/q and B_N→#{j:q pⱼ>s}. In the last limit Markov's inequality bounds the tail of the series by Nq Σ_tail pⱼ/(v+1), uniformly small. The conditional mean divided by v^α therefore tends to the strictly positive constant

    Γ(1−α)c^α (1−q) / (1−q+q #{j:q pⱼ>s}).

Even at a threshold the mean is of order v^α, since B_N≤N/(v+1). This proves an intermediate bulk exponent over untyped births without inferring one from a finite-size sampler. The marked construction does not satisfy DGC. On three births, the probability of the lone edge (1,2) exceeds that of the lone edge (1,3) by q²(1−q)(1−Σpⱼ²)>0. The contribution with three bottom marks is symmetric, and the excess comes from a tip in the middle between different bottom colors. The existence of such an exponent with DGC in a further enlarged class is a separate question.

## Sources and verification

[PF-0 version 0.4, §§2 and 5](https://doi.org/10.5281/zenodo.23246320) · [Rideout and Sorkin's classical dynamics](https://arxiv.org/abs/gr-qc/9904062) · [Exchangeable posets and their limits](https://arxiv.org/abs/0902.0306) · [Exchangeable partitions and paintboxes](https://www.cambridge.org/core/books/abs/probability-and-mathematical-genetics/characterizations-of-exchangeable-partitions-and-random-discrete-distributions-by-deletion-properties/AE49563D5ECFB9F0A6287D513281FB78) · [Infinite occupancy asymptotics](https://arxiv.org/abs/math/0701718).

Lean verifies the adjacent-row cancellation and rigidity, transitivity of the marked relation and the exact pathwise restriction identity. The probabilistic bulk formula is proved above. An independent checker compares 36,450 induced orders, every positive-past bin of a six-birth rational example, and the exact unequal-history probabilities.
