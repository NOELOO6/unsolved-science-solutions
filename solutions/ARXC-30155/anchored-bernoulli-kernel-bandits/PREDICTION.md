# Estimating the probability and pooling Bernoulli evidence

On a finite domain let $F$ be the exact kernel ellipsoid intersected with the probability cube as in the main proof. Its affine dimension is $d$. Take normalized $d$-dimensional volume on $F$ as a proper prior $\pi$. For $d=0$ use its single point. This prior supports the probability itself; conditioning it on independent Bernoulli trials gives the usual likelihood update on the same feasible set. Define

$$L_t(v)=\prod_{s=1}^t v_{i_s}^{Y_s}(1-v_{i_s})^{1-Y_s},\quad M_t=\int_F L_t(v)\,d\pi(v),\quad \mu_{t+1}=\int_F v L_t(v)\,d\pi(v)/M_t.$$

Every posterior prediction vector belongs to $F$ by convexity. The integrands are polynomials with degrees given by the accumulated successes and failures per arm. Posterior moments give a finite integration problem; no analytic conjugacy is assumed. The confidence set below can instead be evaluated by convex optimization alone. All claims hold along histories of positive true probability, for every fixed true $f\in F$ and predictable choices of arms.

## A simultaneous pooled likelihood region

Writing $L_t^*=\max_{v\in F}L_t(v)$ gives the deterministic inequality

$$\frac{L_t^*}{\binom{t+d}{d}}\le M_t\le L_t^*.$$

Fix a maximizer $z$. For $w\in F$ define $R(w)$ as the smallest $\lambda\in[0,1]$ for which $w\in z+\lambda(F-z)$. Under $\pi$, $\Pr(R\le\lambda)=\lambda^d$, including if $z$ is on the relative boundary. Every factor of the Bernoulli likelihood is affine and nonnegative on $F$, so $L_t(w)\ge (1-R)^t L_t^*$. Integrating gives $d\mathrm B(d,t+1)=1/\binom{t+d}{d}$. The case $d=0$ is equality. This is the volume argument underlying universal portfolios, specialized here to arbitrary finite RKHS probability ellipsoids. [Cover, Universal Portfolios](https://doi.org/10.1111/j.1467-9965.1991.tb00002.x).

The ratio $M_t/L_t(f)$ is a nonnegative supermartingale of initial value one (a martingale when all likelihoods have common support). Ville's inequality therefore covers $f$ simultaneously at all times by the convex set

$$\left\{v\in F:\log L_t^*-\log L_t(v)\le \log\binom{t+d}{d}+\log(1/\delta)\right\}.$$

Its endpoints at any new arm follow from maximizing/minimizing its coordinate under these constraints. Its midpoint minimizes worst absolute error over the returned interval. The set pools all evidence through the exact Bernoulli likelihood with the RKHS constraint and includes means on the boundaries 0 and 1. Using $L_t(v)\ge\delta M_t$ gives the tighter mixture-based region when the moments are available.

The predictor also has an anytime Bernstein-sensitive score. Put $p_s=f_{i_s}$, $q_s=(\mu_s)_{i_s}$ and $A_s=\sqrt{p_sq_s}+\sqrt{(1-p_s)(1-q_s)}$. Then, with probability at least $1-\delta$, simultaneously for all $t$,

$$\sum_{s\le t}-\log A_s\le\log(1/\delta)+\tfrac12\log\binom{t+d}{d}.$$

Indeed $M_t$ factors as the product of the one-step posterior predictive Bernoulli likelihoods. Multiplying their square-root likelihood ratios divided by $A_s$ gives a nonnegative martingale by direct conditional expectation, including deterministic true observations. Along a possible path $A_s>0$ since an open relative neighborhood of $f$ gives positive predictive mass to the supported outcome. Ville bounds this product by $1/\delta$. The volume estimate bounds $\log (L_t(f)/M_t)$ by $\log\binom{t+d}{d}$. Combining them gives the result. For $p=0$, $-\log A=-\frac12\log(1-q)\ge q/2$, exhibiting the linear endpoint penalty.

## New query points on arbitrary domains

For unboundedly many possible arms there is also a finite projection construction. Number the distinct sampled arms by order of first query. Allocate confidence error $\delta_i=6\delta/(\pi^2 i^2)$ to the $i$-th newly queried arm; its identity is predictable before its first reward. At its local sample count $m\ge1$ use the exact binary KL constraint

$$m\,d(\hat p_{i,m},v_i)\le\log\big((m+1)/\delta_i\big).$$

A uniform Beta(1,1) mixture of likelihoods has mixture likelihood $1/((m+1)\binom{m}{m\hat p})$ for each ordered path. Its ratio to the likelihood at $\hat p$ is at least $1/(m+1)$, since the binomial mass at its mean is at most one. Ville on the local subsequence (start at first selection, continue on subsequent visits) gives simultaneous coverage of all local counts, and the sum of the predictable allocations is $\delta$. At any query append that point to the Gram matrix of sampled points. Impose the corresponding finite interpolation ellipsoid, coordinate box and sampled-arm KL constraints. The true value vector is feasible for every query on the same event, so minimizing and maximizing the new coordinate gives a simultaneous Bernoulli-aware interval even for uncountably many queries. It is an outer bound if constraints at other unqueried points could narrow the projection. No universal extrapolation is possible for arbitrary kernels: with the delta kernel a previously unvisited point can have different success probabilities with identical observed histories, within the norm budget. This construction guarantees coverage; no optimal width for all infinite-dimensional designs is asserted.
