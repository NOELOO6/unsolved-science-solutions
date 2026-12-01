# Growing network capacity eliminates the proposed interior transition

Murayama and Davis ask in §V whether growing total capacity produces a first-order jump in the optimal per-sensor rate. Their constraint is LR≤CL^γ for L sensors and rate R, with 0<γ<1. They reconstruct each bit separately and take a majority vote, and their large-deviation analysis assumes conditionally independent symmetric reconstruction channels.

Under these conditions, with an unlimited number of sensors and freely chosen block length, the infimum bit error is **zero for every fixed C>0 and every sensing noise 0<p<1/2**. Every fixed positive rate permits only finitely many sensors and has strictly positive error. There is therefore no maximizing positive rate separated by a noise transition. An explicit one-transmitted-bit code attains the vanishing error; Gaussian extrapolation is unnecessary. A restricted encoder family can exhibit other regimes. Their precise small-rate criterion is given below.

## Exact tail and the proper speed

Use signs ±1. Write s=1−2p and let b(R) be the per-coordinate signed agreement with the *observed* bit after decoding. The bias relative to the original bit is a=sb(R). For independent sensors the error is the upper half of a binomial with parameters L and (1−a)/2, taking a fair tie. Ties give the same unconditional error as either fixed tie decision for an equiprobable source and a symmetric channel. Let J(a)=−log(1−a²)/2 and λ(a)=log((1+a)/(1−a)). For 0≤a<1,

    (3/8) exp(−LJ(a)−λ(a)√L) ≤ error ≤ (1/2) exp(−LJ(a)).

For k erroneous votes, divide its probability by the fair binomial mass at k. The ratio is exp(−LJ(a)−λ(a)(k−L/2)). On the error half it is bounded by exp(−LJ(a)). For the lower bound restrict to deviations of at most √L. A fair binomial has variance L/4, so Chebyshev and symmetry put at least 3/8 mass on the error half of that interval, splitting a tie evenly. This also proves the moderate-deviation equivalence −log(error)~La²/2 whenever a→0 and La²→∞, with no restriction involving log L. For fixed 0<a<1 the exact rate per sensor is J(a).

At fixed R and equality in the capacity relation (up to integer rounding) L~(C/R)^(1/(1−γ)). Thus the source's speed C in equation (1) gives **infinity at every fixed informative rate** when γ>0. At speed C^(1/(1−γ)) the finite coefficient is J(sb(R))/R^(1/(1−γ)). For the fair binary Shannon distortion curve 1−R=H₂((1−b)/2) we have b²~2(log 2)R. Consequently this coefficient diverges as R→0 at every interior noise p. The Gaussian expression has the same leading small-bias term. These facts distinguish the growing-capacity question from the extensively studied fixed-capacity case γ=0.

## A finite one-bit encoder, including independence

For each sensor and block of T bits prearrange a uniformly random sign vector M, shared only by that sensor and its decoder. Choose masks independently across sensors. Given its noisy sign vector Y, the sensor sends sign(Σⱼ MⱼYⱼ) using a fair tie. The decoder multiplies that single sign by M to recover T estimates. Conditional on the entire observed Y, the vector of products MⱼYⱼ is uniform. By symmetry, each coordinate's coding bias is

    b_T = E|S_T|/T = binom(2m,m)/4^m,    m=⌊T/2⌋,

where S_T is a simple symmetric walk. The central-binomial identity follows by summing the binomial tail with k·binom(T,k)=T·binom(T−1,k−1), or from E|S_{t+1}|=E|S_t|+P(S_t=0). Stirling gives b_T~√(2/(πT)). The coding flip distribution of each coordinate is independent of observed Y. Conditional on the entire original source word, the independent sensor noises and masks therefore produce independent binary symmetric votes with bias sb_T. Dependence between different coordinates of a *single* sensor does not affect expected bit error. A deterministic collection of codebooks with at most this average error exists by averaging; the exact exchangeable channel assertion refers to the random-mask ensemble.

The constant b_T is sharp among all one-bit block encoders for average Hamming distortion of the uniform T-cube. A deterministic decoder has two possible sign words u,v. Each Y should choose the larger of its two scalar products. Averaging over Y and −Y gives E|⟨Y,u−v⟩|/2=E|S_j|, where j is the Hamming distance between u and v. Randomization cannot beat the maximum of the deterministic-code averages. The walk recurrence above shows the maximum occurs at j=T, and also at T−1 for even T, with no other distances attaining it. Dividing by T gives b_T exactly.

Now fix C>0 and take T=⌈L^(1−γ)/C⌉. Then R=1/T satisfies the capacity inequality, LR~CL^γ, and a=sb_T→0 with La²→∞. The exact error asymptotic is

    −log(error) ~ (1−2p)² CL^γ / π.

The rate used divided by the available per-sensor rate tends to one. For any fixed R>0, L is bounded by (C/R)^(1/(1−γ)); at p>0 finite independent observations have overlapping laws under the two hypotheses. Even lossless access to those observations has positive error. This proves the claimed infimum and its nonattainment at fixed R. For p=1/2 every rate has error 1/2. For p=0 a lossless observation is already exact when an R=1 sensor is feasible. At γ=1 the equality constraint prescribes R=C and does not present the interior rate choice of Fig. 6.

## General code families and the sharp Shannon constant

If the coding bias is b(R)~κR^δ with κ,δ>0 and R~CL^(γ−1), put e=1−2δ(1−γ). For s>0 the complete trichotomy is

| Regime | Limiting majority error |
| --- | --- |
| e>0 | −log(error)~s²κ²C^(2δ)L^e/2 |
| e=0 | error→Φ(−sκC^δ) |
| e<0 | error→1/2 |

The first case is the preceding tilt estimate. In the other two, the binomial variance is asymptotic to L/4. The central limit theorem for bounded triangular arrays gives the stated Gaussian limits, with tie probability tending to zero. This supplies a test for a specified code family, including those whose distortion deteriorates faster than the Shannon scale.

For iid fair observed bits, the Shannon rate–distortion converse bounds the average bias at rate R by the positive root of 1−H₂((1−b)/2)=R. Expanding entropy gives the upper leading constant s² log 2 for −log(error)/(LR) among independent exchangeable symmetric votes with R→0 and LR→∞. This constant is attainable in the ideal asymptotic-block model. For each small rate choose a rate–distortion code with excess distortion o(√R), taking the block sufficiently long for that rate. Independently at each sensor apply a prearranged random coordinate permutation and a uniform sign mask before the encoder; undo both after decoding. For any fixed input the mask makes the code input uniform; the permutation distributes the mean distortion equally across coordinates. Hence the conditional error per coordinate is the code's average distortion and sensors are independent conditional on the source. Its bias agrees to first order with the Shannon optimum and the tilt estimate attains the constant. This argument allows growing numbers of bits per block, whereas the explicit 1/π constant above is attained with just one transmitted bit.

The source's particular finite-message-passing implementation is an example of a restricted family. Predictions about such a family use its actual low-rate bias and conditional dependence; the unrestricted answer follows already from the concrete one-bit construction.

## Verification and attribution

The exact fixed-capacity sensor model and earlier large-deviation analysis are due to [Murayama and Davis](https://arxiv.org/abs/0812.2726). The question addressed here is their later growing-capacity proposal in [§V and Figure 6](https://www.jmis.org/archive/view_article?pid=jmis-3-2-21). The fixed-capacity rate–distortion application is also discussed in [their NeurIPS paper](https://papers.neurips.cc/paper/2801-rate-distortion-codes-in-sensor-networks-a-system-level-analysis.pdf). The [earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/2044) identified the source without settling the growing-capacity question.

The Lean certificate checks the finite antipodal optimization identity and arbitrary label-selection bound, channel composition and normalized inequalities. The asymptotic proof is in this manuscript. The independent Python checker compares all decoder-distance classes through eight bits, verifies conditional mask agreement and checks 608 majority-tail bounds with exact rational arithmetic.
