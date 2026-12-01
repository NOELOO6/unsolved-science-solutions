# Sharp two-arm regret and a kernel-aware logarithmic policy on finite Bernoulli domains

Let $f_i$ itself be the Bernoulli success probability in an RKHS ball, as in Mussi, Drago and Metelli. Write $u=\max_i f_i$, $\Delta_j=u-f_j$ and $d(p,q)$ for Bernoulli relative entropy, with its usual extended values at 0 and 1. We answer their finite-domain Question 3. A single horizon-free policy attains the classical Bernoulli KL leading bound on every finite kernel, improves it using the feasible mean vectors, and has bounded expected pulls of arms that cannot strictly challenge a sufficiently sampled best arm. For **two arms** the following classification is exact, including the boundary where a competing mean can tie but cannot win. [Source, §§2–3](https://arxiv.org/html/2407.06321v1#S3).

Let $h$ be the better arm and $j$ the other. If $s=K_{hh}>0$, put

$$U=\min\!\left(1,\frac{K_{jh}}{s}u+\sqrt{(B^2-u^2/s)(K_{jj}-K_{jh}^2/s)}\right).$$

* For $U\le u$, expected regret is **bounded uniformly in the horizon**, including exact equality.
* For $U>u$, expected regret divided by $\log T$ converges to $\Delta_j/d(f_j,u)$. Every policy with subpolynomial expected regret at every feasible instance satisfies the matching lower bound.

The case $s=0$ forces $u=0$ and all arms tie. Singular kernels, zero rewards, deterministic best arms, and an RKHS norm attained at the boundary are allowed. The concentration and estimation construction for this same Bernoulli model is in [PREDICTION.md](PREDICTION.md).

## Finite-dimensional geometry and algorithm

The exact feasible mean set is $F=\{v\in[0,1]^K:v\in\operatorname{ran}K,\ v^\top K^\dagger v\le B^2\}$, using $K$ for the Gram matrix and the number of arms where the meaning is clear. Indeed the minimum squared norm of an interpolant is $v^\top K^\dagger v$, by orthogonal projection onto the span of the evaluation representers. Thus $F$ is compact, convex and semialgebraic, even if it is lower dimensional. Completing the square, or decomposing the representer of $j$ parallel and perpendicular to that of $h$, gives precisely the displayed $U$ on the slice $v_h=u$ in the two-arm case. The true $f_j$ belongs to that interval, so clipping its upper endpoint at 1 accounts for the box.

Play each arm once. At round $t$ let $N_i,\hat p_i$ use the first $t-1$ observations. Use $b(t)=\log(et)+5\log\log(e^2t)$ and $s(t)=1/\log(e+t)$. Form the convex confidence set

$$ C_t=F\cap\{v:N_i d(\hat p_i,v_i)\le b(t)\ \text{for all }i\}. $$

An optional intersection with the pooled confidence set of PREDICTION.md at error $t^{-2}$ preserves every conclusion. Choose $h$ as a most sampled arm, breaking ties by index. For $h$ take score $\max_{v\in C_t} v_h$. For each $j\ne h$ take score $\max v_j$ over $v\in C_t$ satisfying $v_j\ge v_l$ for all $l$ and $v_j\ge v_h+s(t)$. Infeasible challengers receive score $-\infty$. Play a maximum-score arm. If $C_t$ is empty play $h$. Each score is linear optimization with an ellipsoid, coordinate intervals, affine equalities and halfspaces. The vanishing positive margin prevents an arm that can only tie on the limiting slice from consuming logarithmic exploration.

For an optimal $h$ and suboptimal $j$ let

$$S_{hj}=\{v\in F:v_h=u,\ v_j=\max_l v_l,\ v_j>u\}.$$

Call an anchor eligible for $j$ when $S_{hj}$ is nonempty. If there are no eligible optimal anchors then $\sup_T\mathbb E N_j(T)<\infty$. Otherwise put $c_j=\min_{h\text{ eligible, optimal}}\inf_{v\in S_{hj}}v_j\ge u$. Then

$$\limsup_{T\to\infty}\frac{\mathbb E N_j(T)}{\log T}\le\frac1{d(f_j,c_j)}.$$

In particular the regret has leading coefficient at most $\sum_{j:\Delta_j>0}\Delta_j/d(f_j,u)$. For two arms, $S_{hj}$ is empty iff $U\le u$. If $U>u$, convexity and the existence of the true point give $c_j=u$ and all alternatives sufficiently close above $u$. Applying the ordinary bandit change-of-measure lower bound with $v_h=u$ and $v_j\downarrow u$ proves equality. Concretely, the KL divergence of the history equals $\mathbb E_f N_j(T)d(f_j,v_j)$. Under $f$ the event $N_j(T)<T/2$ tends to probability one, while under the alternative its probability is $o(T^{-1+\epsilon})$ for each $\epsilon>0$ by Markov's inequality and uniform efficiency. Binary data processing gives the lower bound. [Combes, Magureanu and Proutière](https://arxiv.org/abs/1711.00400).

## Proof of the upper bounds

The sum over $t$ of the probabilities $f\notin C_t$ is finite. For each coordinate apply the two tails of the Bernoulli KL peeling inequality (apply the same one-sided result to $1-Y$). Each tail at time $t$ is at most $e\lceil b(t)\log t\rceil e^{-b(t)}$. Endpoints are deterministic. Summation over finitely many arms and over $t$ converges; the optional pooled intersection adds $\sum t^{-2}$. Let $D$ count these bad rounds. Then $\mathbb E D<\infty$. For fixed $\epsilon>0$, the total number $E$ of arm/sample-count pairs $(i,n)$ whose first $n$ samples have mean differing from $f_i$ by more than $\epsilon$ also has finite expectation by Hoeffding. Each such pair can be charged at most once when that arm is played. [Garivier and Cappé, Theorem 10](https://proceedings.mlr.press/v19/garivier11a.html).

If all means tie the regret vanishes. Otherwise eventually $s(t)$ is smaller than the least positive gap. On any good round after that deterministic time, some score is at least $u$: either the anchor is optimal or a true best arm qualifies as a challenger with witness $f$. Thus a chosen arm has a witness with its coordinate at least $u$. Fix $\epsilon$ smaller than a quarter of the least positive gap. Whenever suboptimal $j$ is chosen on a good round and its empirical count is uncharged, its KL constraint implies $N_j\le C b(t)$ by Pinsker. Since sample counts increase at each such pull, pathwise $N_j(t)\le C' b(t)+C'+D+E$ for all $t$. A most sampled arm has at least $(t-1)/K$ samples. The number of rounds with a suboptimal anchor is bounded by $C''(1+D+E)$: beyond a deterministic time $C'b(t)+C'\le (t-1)/(2K)$, any such round has $t\le 2K(D+E)+1$. This bound has **finite expectation**.

On good rounds with an optimal anchor, its coordinate satisfies $|v_h-u|\le\eta_t=\sqrt{2K b(t)/(t-1)}$ for every $v\in C_t$, by applying Pinsker to $v_h$ and $f_h$. Consider the compact semialgebraic set $M_j=\{v\in F:v_j\ge v_l\ \forall l\}$. If $S_{hj}$ is empty, the supremum of $(v_j-v_h)_+$ over $M_j\cap\{|v_h-u|\le\eta\}$, taken as zero for an empty slice, tends to zero by compactness. This function of $\eta$ is semialgebraic by quantifier elimination. It therefore is zero near zero or is $O(\eta^a)$ for some $a>0$, by the one-variable growth dichotomy. Since $\eta_t^a=o(s(t))$, the arm is infeasible on all sufficiently late such rounds. The exceptional rounds already have bounded expected count. This proves bounded pulls even at tangency. [Semialgebraic growth dichotomy, Lemma 2.10](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/3540F08DC6A40478C9BBAE50FE95D179/S0004972715000726a.pdf).

If $S_{hj}$ is nonempty, every point in the closed slice $M_j\cap\{v_h=u\}$ has $v_j\ge\inf_{S_{hj}}v_j$. Indeed a point with $v_j=u$ can be mixed toward any strict witness, retaining all maximizing inequalities. By compactness, for every $\epsilon>0$, late good qualifying witnesses therefore have $v_j\ge c_j-\epsilon$, uniformly over the finitely many eligible anchors. For $\epsilon$ small the KL constraint now gives, on an uncharged suboptimal pull,

$$N_j\le b(t)/d(f_j+\epsilon,c_j-\epsilon).$$

Count each bad round, exceptional empirical count and suboptimal-anchor round as above. Divide expectations by $\log T$ and let $\epsilon\downarrow0$ using the extended boundary convention. This proves the claimed coefficient. The argument does not assert optimal constants for every multi-arm structure.

## Examples and relation to existing results

For feature vectors $e_1,e_2,3(e_1+e_2)/5$, norm budget 1, and underlying coefficient $(1/2,1/10)$, the first arm is best. With its mean fixed at $1/2$, the second can be best only if its mean reaches $3/4$, and this is feasible. Its denominator improves from $d(1/10,1/2)$ to $d(1/10,3/4)$. A two-arm tangency occurs at $K=I$, $B^2=1/2$, $f=(1/2,1/4)$. The challenger can tie at $1/2$ but cannot win with the first mean fixed, so its expected total pulls are finite. Slightly enlarging the norm budget makes the exact logarithmic coefficient positive.

Classical KL-UCB already supplies the unstructured baseline for finite domains. OSSB and DUSA develop general information lower bounds and structured optimal policies. Gupta et al. study bounded pulls based on competition between arms. The result here provides a directly computable RKHS phase boundary, controls tangential alternatives through a vanishing margin, and gives a kernel-dependent KL coefficient via per-arm convex optimizations. Generalized kernelized bandits with a Bernoulli *canonical parameter* in the RKHS use a different model from the success probability in Assumption 2.1. [OSSB](https://arxiv.org/abs/1711.00400) · [DUSA](https://arxiv.org/abs/2007.07302) · [Gupta et al.](https://users.ece.cmu.edu/~oyagan/Conferences/gupta2018structured.pdf) · [Metelli, Drago and Mussi](https://marcomussi.github.io/papers/gkb2025/paper.pdf).

`KernelSlice.lean` verifies the Schur-complement identity, the strict-alternative criterion on a clipped interval, the tangency example and the product likelihood inequality underlying the pooled volume bound. `check.py` checks 2,340 Gram completions (including singular cases), 101 values of the three-arm challenger, 333 exact simplex integrals and 1,890 binomial likelihood identities. The probabilistic and asymptotic arguments are in the manuscripts.
