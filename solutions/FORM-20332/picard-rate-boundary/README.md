# Which residual bounds force Picard convergence?

Berinde, Păcurar and Rus ask when asymptotic regularity implies convergence to a fixed point on a complete metric space, with either a unique fixed point (Problem 1) or an arbitrary nonempty fixed set (Problem 2). Here is an exact universal criterion in terms of **the prescribed fixed metric space, the allowed Lipschitz constant, and the step-size envelope**. It distinguishes compact domains from bounded complete ones. A realization theorem gives all possible cluster continua in one system, at every permitted nonsummable rate. [Original Problems 1 and 2](https://doi.org/10.37193/cjm.2014.03.16) · [Authors' later survey](https://www.pmf.ni.ac.rs/filomat-content/2020/34-3/34-3-19-13509.pdf) · [Earlier catalog audit of finite orbit sampling](https://github.com/Okidoki9903/unsolved-science/pull/3092)

Fix a nonempty compact metric space K, L≥1, and any sequence of finite nonnegative numbers a₀,a₁,… . Write bₙ=min(a₀,…,aₙ). Consider continuous L-Lipschitz selfmaps F with fixed set isometric to K, such that

    vₙ = sup over x of d(Fⁿ⁺¹x,Fⁿx) ≤ aₙ,

and assume asymptotic regularity: the successive displacement tends to zero on each orbit. Weak Picard means every orbit converges to a fixed point. With one fixed point this is Picard convergence.

| Class of ambient spaces | Exactly when the stated data force weak Picard convergence for every map |
| --- | --- |
| Compact metric | L=1, or K is totally disconnected, or Σ bₙ is finite |
| Bounded complete metric | Σ bₙ is finite |

In the compact failure case one continuous map with the required Lipschitz constant and a **uniformly** vanishing displacement bound realizes **every nonempty compact connected subset of K** as the full cluster set of an orbit, and no other cluster set occurs. One may require L to be arbitrarily close to one from above. In the complete failure case the counterexample is already nonexpansive and uniformly asymptotically regular, even with a singleton fixed set. These are classifications over all isometric extensions of K; a specific prescribed ambient space can impose additional restrictions.

## Convergence and a quantitative bound

The sets Fⁿ(X) decrease with n, so vₙ is nonincreasing and vₙ≤bₙ. If Σbₙ converges, telescoping gives a Cauchy tail uniformly in the initial point. Completeness gives a limit and continuity fixes it. The error after n steps is at most Σ_{j≥n} bⱼ. The limit map is a continuous retraction by uniform convergence.

For a relatively compact orbit with steps tending to zero, its cluster set is nonempty compact and connected. The orbit approaches its cluster set, by sequential compactness. If the latter split into disjoint nonempty compact pieces, their separated neighborhoods would both be visited arbitrarily late. Small successive steps rule out crossing between those neighborhoods once the orbit stays in their union. Every cluster point p is fixed: along a convergent subsequence the successor has the same limit and also converges to Fp. Thus a totally disconnected fixed set forces convergence. These cluster-set and convergence arguments are classical; the converse and the simultaneous rate-constrained realization below are the additional statements here. [Diaz and Metcalf](https://doi.org/10.1090/S0002-9904-1967-11725-7) · [Related abstract omega-limit and chain-transitivity results](https://www.aimsciences.org/article/doi/10.3934/dcds.2013.33.1819)

For a nonexpansive F and any fixed cluster point p, the distance of an orbit to p is nonincreasing and has a subsequence tending to zero, hence the whole orbit tends to p. On compact X the iterates are equicontinuous, so the convergence is uniform (use a finite net); the retraction is nonexpansive. On a complete noncompact space the same pointwise argument requires only one fixed cluster point per orbit.

There is an explicit uniform estimate for the totally disconnected case. In compact X set δ(t)=max{dist(x,K):d(x,Fx)≤t}. Compactness and continuity imply δ(t)→0 as t↓0. Let c_K(r) be the supremum of diameters of the equivalence classes for finite chains in K with all jumps ≤r. For an orbit tail whose every displacement is at most t, choose nearest fixed points to its terms. Consecutive choices are at distance at most 2δ(t)+t. Hence its diameter is bounded by

    2δ(t) + c_K(2δ(t)+t).

For compact totally disconnected K, c_K(r)→0. For a direct proof, suppose there are chains with jumps tending to zero and diameters ≥ε. In the compact hyperspace of nonempty closed subsets of K take a Hausdorff limit of the finite chain images. Its diameter is at least ε. If separated into two compact pieces, small-jump chains sufficiently close to it could never meet both pieces. This yields a nontrivial continuum in K, a contradiction. Consequently for these fixed sets uniform asymptotic regularity is equivalent to uniform convergence of the iterates: the forward direction follows from the estimate and the converse from the triangle inequality. If K is a singleton, the sharper direct bound is δ(t).

## One compact realization for all subcontinua

Assume L>1 and Σbₙ=∞. Choose positive nonincreasing αₙ≤bₙ with αₙ→0 and Σαₙ=∞. Use bₙ itself if it tends to zero; otherwise a positive multiple of 1/(n+1) below its positive limit suffices. Embed K isometrically in the Banach space C(K) by p↦d(p,·). Its closed convex hull H is compact: convex combinations of a finite ε-net approximate its convex hull to ε, and the finite convex hull is compact. This step permits short interpolating segments even for continua that contain no nonconstant paths.

Put εⱼ=2⁻ʲ for stages j≥1. For each nonempty subcontinuum C⊂K fix a root p in C. A maximal εⱼ-separated net of C can include p and has cardinality bounded by a cover number Nⱼ of K at radius εⱼ/3, independent of C. Its graph joining vertices at distance ≤3εⱼ is connected: otherwise the εⱼ-balls of the two parts would give a disjoint relatively open separation after enlarging radii slightly. A doubled spanning-tree tour from p in H visits every net vertex, stays within 3εⱼ of C and has length at most 6εⱼ Nⱼ. This applies to singletons also.

Partition the clock indices into successive nonempty finite blocks, choosing each end so that the sum of αₙ/2 in block j exceeds 6εⱼ Nⱼ. The divergence makes this possible with common blocks for all C. In block j walk along the tour, advancing each step by at most αₙ/2 in arc length, using the entire allowance until the tour finishes and then waiting at p. The sequence y⁽ᶜ⁾ₙ in H has jumps ≤αₙ/2, approaches C, and has exactly C as its set of limit points. Every net vertex is visited on the polygon or is skipped between two adjacent samples within one maximum step, tending to zero. The same schedule guarantees that the distance of y⁽ᶜ⁾ₙ to K tends to zero uniformly over C.

Choose 1/L≤q<1. Give H to the countable power the weighted product metric

    ρ(y,z)=(1−q) Σ_{i≥0} qⁱ ‖yᵢ−zᵢ‖.

The left shift σ is 1/q-Lipschitz by dropping its first summand. Constant sequences embed H isometrically. Define positive gaps gₙ=2⁻ⁿ⁻² min(1,αₙ) and hₙ=Σ_{j≥n}gⱼ. On the compact height space {hₙ:n≥0}∪{0}, shifting hₙ to hₙ₊₁ and fixing zero is 1-Lipschitz: the successive gaps decrease, and sum to the corresponding interval distances. Use the maximum of the height and product metrics.

Take X to be the closure of all (σⁿ y⁽ᶜ⁾,hₙ) for all n and C, together with all constant sequences at height zero from K. It is compact and forward invariant under the shift on both coordinates; its selfmap F is L-Lipschitz. Any accumulation at height zero has constant sequence coordinates because the tail jumps vanish uniformly, and its common value belongs to K by the uniform distance bound. All those points are fixed; every positive height strictly decreases. Thus Fix(F) is exactly the prescribed isometric copy of K. At height hₘ, displacement is at most max(gₘ,αₘ/2)≤αₘ/2, also on the closure by continuity. After n iterations the height is either zero or hₘ₊ₙ, so vₙ≤αₙ/2. For the orbit started at (y⁽ᶜ⁾,h₀), convergence of a subsequence of coordinate zero to p is equivalent to convergence of the shifted paths to the constant sequence p: use uniform vanishing jumps for finitely many coordinates and the geometric tail for the rest. This orbit has exactly C as its cluster set. All other orbits can have only compact connected subsets of K as cluster sets by the convergence argument above. This completes the compact classification, including sharpness of the constant one.

## Bounded complete counterexample for every nonsummable envelope

Use the αₙ above and let s₀=0, sₙ₊₁=sₙ+αₙ. On the discrete set R={sₙ:n≥0} give two points distance min(1,|s−t|). The coordinates tend to infinity, so R is closed in the real line. A Cauchy sequence for this bounded distance is eventually Cauchy for the usual distance, hence R is complete. Its forward shift sₙ↦sₙ₊₁ is nonexpansive because every finite sum of consecutive increments decreases on translation to the right. It has no fixed point and no convergent orbit. Adjoin K as a separate component, taking every cross distance equal to max(1,diam K) and fixing K pointwise. The triangle inequality holds, the resulting space is bounded complete, and the fixed set is isometric to K. At time n every displacement is at most αₙ, and all ray orbits escape every finite initial segment. This includes Problem 1 without compactness, and combining it with the tail sum proves the second row.

## Verification

PicardRates.lean proves convergence at a fixed cluster point for a nonexpansive orbit, the chain-diameter tail inequality in an arbitrary metric space, and the shift inequality for the truncated ray. The compact hyperspace and simultaneous realization arguments are given above. The exact finite checker exercises the nonsummable dyadic traversal, the shift metric, the truncated ray and a fixed ultrametric cluster model.

    python3 verify.py
