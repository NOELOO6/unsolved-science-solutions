# Which two-arm exponential families admit a fixed-budget static oracle?

For **two full, nondegenerate regular natural exponential families having the same maximal open mean domain**, the best fixed sampling exponent can be matched on every instance by a single adaptive fixed-budget algorithm **if and only if both arms are Gaussian**. Variances may differ and are known family characteristics. For every other such pair the best possible worst-instance ratio of algorithmic exponent to oracle exponent is strictly below one, even allowing a sequence of algorithms approaching the optimum.

For a **common natural exponential family**, the fixed half-and-half design is Pareto-admissible for error exponents. We also give a quantitative bound on the possible gain at each instance when a specified fractional loss against uniform sampling is allowed elsewhere. This answers Qin's two-arm questions for this class. For differing mean domains, [RIGIDITY.md](RIGIDITY.md) gives a necessary condition admitting one additional possibility, oppositely oriented shifted gamma families of equal shape; we make no attainability claim for that case.

Qin discusses Gaussian and Bernoulli pairs and poses the uniform-sampling comparison. Wang, Ariu and Proutière proved admissibility for Bernoulli pairs; Degenne gave an oracle gap for Bernoulli pairs. The Gaussian optimal allocation is classical. Recent work on three or more arms establishes a distinct impossibility result. Our arguments concern the full two-arm family classification, including different families with a common maximal mean domain, and quantitative near-admissibility. [Qin](https://arxiv.org/abs/2303.00950) · [Wang–Ariu–Proutière](https://arxiv.org/abs/2308.12000) · [Degenne](https://proceedings.mlr.press/v195/degenne23a.html) · [Three or more arms](https://arxiv.org/abs/2607.11635)

## Setup

For arm $i$ let $A_i(\theta)$ be its log partition function, $\xi_i(a)$ the natural parameter at mean $a$, and $s_i(a)>0$ the standard deviation. Natural and mean parameters range over the interiors of their domains. Rewards are the canonical statistic. Let $D_i(a\Vert m)$ denote KL divergence from mean $a$ to mean $m$. In natural coordinates
$$
D_i(a\Vert m)=A_i(\xi_i(m))-A_i(\xi_i(a))-a(\xi_i(m)-\xi_i(a)).
$$
For instances $m_1\ne m_2$ in a common open mean interval write
$$
G_w(m)=\inf_a [wD_1(a\Vert m_1)+(1-w)D_2(a\Vert m_2)],\qquad G_*(m)=\max_{0\le w\le1}G_w(m).
$$
The infimum is between $m_1,m_2$ for $0<w<1$. Strict convexity in $a$ follows from $\partial_a D_i=\xi_i(a)-\xi_i(m_i)$ and $\xi_i'=1/s_i^2$. These are the fixed-allocation empirical-best exponents: Cramér's theorem on the two independent sample means gives the error exponent by minimization over the wrong half-plane. Its minimum is on the diagonal, and either strict side can approach the minimizer. Zero and unit allocations have benchmark zero. The same calculation works on any open interval containing the two means. Write $e_T(m)=-T^{-1}\log P_m(\mathrm{error})$ for a possibly randomized, horizon-dependent adaptive algorithm. Every positive pointwise lower exponent guarantee implies consistency.

## How near ties constrain sampling on all instances

Fix a tie mean $a$ and set $s_i=s_i(a)$, $S=s_1+s_2$, $w_0=s_1/S$. The local oracle benchmark for targets $m_i=a+\delta x_i$ is
$$
G_*(m)=\frac{\delta^2(x_1-x_2)^2}{2S^2}+o(\delta^2).
$$
Indeed expand each divergence around $a$ as $(a'-m_i)^2/(2s_i^2)+o(\delta^2)$ uniformly for $a'$ between the target means. Minimizing the quadratic gives denominator $s_1^2/w+s_2^2/(1-w)$, minimized at $w_0$. This proof also shows that $G_{w_0}$ has the same local expansion.

Suppose $\liminf_T e_T(m)\ge c G_*(m)$ everywhere, for $0<c\le1$. For every fixed target $m$ and any interior tie $a$,
$$
\limsup_T e_T(m)\le\max_{w\in I_c(a)}
\{wD_1(a\Vert m_1)+(1-w)D_2(a\Vert m_2)\},\tag{1}
$$
where
$$ I_c(a)=\{w\in[0,1]:(w-w_0)^2\le (c^{-1}-1)w(1-w)\}. $$
The same conclusion holds if the algorithm dominates $c$ times any benchmark having the displayed local expansion at every tie (e.g. $G_{1/2}$ for two identical families).

To prove (1), choose budgets attaining the upper limiting exponent at the target. Approach the tie $(a,a)$ by a countable sequence of strict instances $b_j$ whose best arm is opposite to the target's. By a diagonal subsequence the expected fraction of arm-1 pulls under each $b_j$ has a limit $w_j$. Take a subsequence in $j$ with $w_j\to w$. For any fixed $m'$ whose best arm agrees with the target, the chain rule for adaptive likelihoods and binary data processing give
$$
\sum_i E_{b_j}[N_i(T)/T]D_i(b_{ji}\Vert m'_i)
\ge (1-P_{b_j}(\mathrm{error}))e_T(m')-\log(2)/T.
$$
This bounds the target's chosen upper limit by the weighted costs at $a$. For *every* such $m'$ it also bounds its lower guarantee along the same subsequence. Use $m'_i=a+\delta x_i$ of the indicated sign, expand and divide by $\delta^2/2$. This gives
$$ w x_1^2/s_1^2+(1-w)x_2^2/s_2^2\ge c(x_1-x_2)^2/S^2.$$
Minimize for a fixed signed difference $x_1-x_2=\pm1$. The endpoints $w=0,1$ are impossible. The interior condition is $c[s_1^2/w+s_2^2/(1-w)]\le S^2$. Subtract $S^2$, complete the square, and obtain exactly $w\in I_c(a)$. This proves (1), without assuming convergence of sampling fractions or invoking consistency at a tied instance.

## Quantitative admissibility for identical families

For identical families $w_0=1/2$ and $I_c=[(1-\sqrt{1-c})/2,(1+\sqrt{1-c})/2]$. Suppose an algorithm guarantees $cG_{1/2}$ at every instance. Minimize the right side of (1) over $a$. Convexity in $a$, affinity in $w$ and compactness (restrict $a$ between the two means) allow interchange of min and max. Thus
$$ \limsup_T e_T(m)\le\max_{w\in I_c}G_w(m).\tag{2} $$
In natural parameters $G_w=wA(\theta_1)+(1-w)A(\theta_2)-A(w\theta_1+(1-w)\theta_2)$. In particular $c=1$ forces $e_T(m)\to G_{1/2}(m)$ on **every** instance. For families with known dispersions and proportional standard deviations as functions of the tie mean, the same argument applies to the constant benchmark $G_{w_0}$ and its corresponding interval $I_c$.

For identical families (2) also gives a short exact oracle criterion: if $G_*$ is attained everywhere, $w=1/2$ must maximize $G_w$ everywhere. Differentiating at $1/2$ shows that the secant slope of $A$ equals its midpoint derivative on every interval. Taylor expansion on a symmetric interval forces $A'''=0$. A quadratic log partition gives Gaussian laws by their moment generating functions. The general proof for heterogeneous arms, including the strict minimax gap, is in [RIGIDITY.md](RIGIDITY.md).

The [Lean certificate](AllocationRigidity.lean) checks the square completions, robust half-interval and cumulant cancellation. The [finite checker](check.py) verifies the allocation calculations exactly on rational inputs and independently minimizes the exceptional gamma costs numerically. The adaptive change-of-measure argument and analytic classification are proved in the two manuscripts.
