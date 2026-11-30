# Which moment orders can one one-bit mean estimator adapt to?

Lau and Scarlett asked whether unrestricted one-bit queries must be interactive to achieve the minimax mean-estimation rate at a known moment order. The published answer is **no**. Miao, Hu and Zhong, and Lau and Scarlett gave nonadaptive constructions. We address a further question raised explicitly by Lau and Scarlett: how much knowledge of the distributional parameters can be removed entirely? Here the estimator, including its decoder, receives no moment order. [Original COLT problem](https://arxiv.org/abs/2607.02896) · [Miao](https://arxiv.org/abs/2607.24358) · [Hu and Zhong](https://arxiv.org/abs/2608.02538) · [Lau and Scarlett, §1 and Theorem 1](https://arxiv.org/abs/2609.08564)

**At most countably many exponents below two admit their individual optimal rates under one common protocol. Any prescribed countable set can be served by one nonadaptive protocol, simultaneously with every exponent at least two.** The impossibility holds even with fully adaptive queries and shared randomness. Both statements concern fixed-confidence oracle rates. The positive result uses the published known-order protocols as subroutines. The lower bound uses only two-point distributions.

## Model and known-order benchmark

Each of $n$ agents has one independent sample from the same real distribution. The learner obtains one binary response from each agent. Its query to agent $i$ may depend on previous responses. The nonadaptive case fixes every query before sampling. The same procedure, from queries through final estimate, must work across exponents. Normalize the location and scale bounds to one: $|\mu|\le1$ and $\mathbb E|X-\mu|^p\le1$, where $p>1$. The lower bound already holds at these fixed nuisance parameters. Fix failure probability $1/10$ and let $n$ tend to infinity.

For a **known** exponent the rate in absolute error, up to multiplicative constants depending on $p$, is
$$
r_p(n)=\begin{cases}
n^{-(1-1/p)},&1<p<2,\\
\sqrt{\log(n)/n},&p=2,\\
n^{-1/2},&p>2.
\end{cases}
$$
This follows by inverting the published one-shot sample bounds and their matching lower bounds. Write that a common procedure achieves the rate at $p$ when there exist finite $C_p,n_p$ such that at every $n\ge n_p$ its worst-case failure probability at radius $C_pr_p(n)$ is at most $1/10$. The constants can vary freely with $p$. [Known-order one-shot bounds](https://arxiv.org/abs/2609.08564) · [Matching lower bounds and moment regimes](https://arxiv.org/abs/2604.07796)

## A finite bound for adaptive transcripts

Let a uniformly chosen index $j\in\{1,\ldots,M\}$ determine a distribution with mass $1-\alpha$ at zero and mass $\alpha$ at a value $b_j$. The same $0<\alpha<1$ is used for every index. Even an interactive protocol's probability of recovering the index is at most
$$ \frac{(1+\alpha)^n}{M}\le \frac{e^{n\alpha}}M. $$
Give the learner the positions of all nonzero samples for free and condition on those positions and on all independent random coins, including the agents' coins. For a fixed mask with $s$ nonzero positions the deterministic transcript tree branches at most twice at each of those $s$ positions. At every other position the value is zero and the bit is determined by the known past and coins. Thus at most $2^s$ equiprobable indices can be decoded correctly. The mask is independent of the index and its size is binomial. Averaging $2^s$ gives $(1-\alpha+2\alpha)^n$. This also covers algorithms that stop early by padding their remaining responses.

For $1<p_j<2$ let $a_j=1-1/p_j$ and take $b_j=\frac12\alpha^{-1/p_j}$. The mean is $\mu_j=\frac12\alpha^{a_j}\in(0,1/2]$. Moreover
$$\mathbb E|X-\mu_j|^{p_j}
=b_j^{p_j}\big[\alpha(1-\alpha)^{p_j}+(1-\alpha)\alpha^{p_j}\big]
\le 2^{1-p_j}\le1.$$
Hence each hypothesis belongs to its required central-moment class.

## The countability obstruction

Fix a compact interval $[p_-,p_+]\subset(1,2)$ and a putative constant $C$. Suppose infinitely many distinct exponents on this interval attain the oracle bound with constant at most $C$. Choose $T\ge1$ with $T^{1-1/p_-}>8C$. Select $M>2e^T$ of these exponents, now a fixed finite set. Put $\alpha=T/n$. For sufficiently large $n$, all $M$ individual onset thresholds have passed, and the successive means when sorted differ by factors greater than four: the exponents $a_j$ are distinct. Also $C n^{-a_j}<\mu_j/4$ for each $j$. Their radius-$\mu_j/4$ intervals are disjoint, so a successful common estimate identifies its index. Its average identification probability must be at least $9/10$, whereas the transcript bound gives less than $1/2$. This contradiction proves that only **finitely** many exponents per compact subinterval can share any fixed oracle constant. Taking a countable union over integer constants and a compact exhaustion of $(1,2)$ proves the assertion. This argument requires no continuity or uniformity assumptions on the constants or onset thresholds as functions of $p$.

There is also a finite-sample uniform penalty. Set $T=\tfrac12\log\log n$, take $n$ sufficiently large, and form a grid on $[1-1/p_-,1-1/p_+]$ with spacing $\log4/\log(n/T)$. Its size is of order $\log n$, and adjacent means have ratio four. A radius $(T/n)^{a_j}/8$ equals $\mu_j/4$. The average probability of achieving these radii is at most $e^T/M=O(1/\sqrt{\log n})$. In particular, at each sufficiently large sample size some exponent in the interval has failure probability at least $1-O(1/\sqrt{\log n})$. The maximizing exponent may depend on the sample size. This gives a lower bound on the price of uniform adaptation; the optimal uniform loss is not determined here.

## A single nonadaptive estimator for any prescribed countable set

Enumerate the desired countable set $S\subset(1,2)$ together with $2$ and a countable dense subset of $(2,\infty)$. Denote the exponents by $p_j$, $j\ge1$, and use $w_j=2^{-j}$. With a budget of $n$ assign $n_j=\lfloor w_j n\rfloor$ independent samples to index $j$. Ignore inactive indices ($n_j=0$). Run the known-$p_j$ one-shot protocol on that batch at failure level $w_j/10$, obtaining a confidence interval $I_j$. For budgets below a protocol's useful range use the interval $[-1,1]$. The known-order bound yields, for each fixed $j$, interval diameter $O_j(r_{p_j}(n))$ for sufficiently large $n$. An interval centered at the estimate with twice its certified error as diameter suffices. All of these queries are chosen before responses are observed.

Start with $[-1,1]$ and sort the finitely many active intervals by increasing exponent. Intersect them successively until the next intersection would be empty or the list ends. Output the midpoint of the last nonempty intersection. At a true exponent $p$, every listed $p_j\le p$ is a valid moment assumption by monotonicity of $L^p$ norms. With probability at least $9/10$ all those intervals contain the true mean simultaneously, by the union bound. The selected prefix therefore includes all of them. Whenever $j$ is such an index the estimate and truth both lie in $I_j$, giving error at most its diameter. For $p\in S$ use its own index, for $p=2$ use the critical index, and for $p>2$ choose a listed $2<p_j<p$, which has the identical parametric rate. The estimator itself uses only the ordered list and the observations. No data-dependent query or knowledge of the true exponent is needed. The construction is algorithmic for an effectively supplied list of exponents and known-order procedures.

Together these two directions characterize which collections of subcritical oracle rates a fully exponent-independent one-bit estimator can attain. The arguments also apply at any fixed confidence above one half after changing constants.

The [Lean certificate](OneBitAdaptation.lean) proves the deterministic transcript capacity, its binomial recurrence, interval separation and the interval-diameter bound. The [exact finite checker](check.py) exercises interactive strategies and the prefix decoder. The full statistical and asymptotic arguments appear above.
