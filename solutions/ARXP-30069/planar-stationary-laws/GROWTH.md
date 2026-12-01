# Growth of the number of vacancies from a finite seed

Fix $0<q<1$, start FA-1f from a nonempty finite vacancy set $A$, and let $A_t$ be its vacancy set at time $t$. In dimension one, for some $c,C,b>0$ depending on $q$ and the seed,
$$\Pr_A\{\exists s\in[t,t+1]:\ |A_s|<cs\text{ or }|A_s|>Cs\}\le C e^{-bt}$$
for all large $t$. In particular the **number** of vacancies grows linearly almost surely, uniformly in continuous time. Theorem 6.2 in the source proves linear growth of radius and diameter for this process. Its separate cardinality argument in Remark 6.3 is for BABP. The reasoning here gives a lower bound of order $t/\log(2+t)$ in every fixed dimension $d\ge2$. [Source, §6](https://arxiv.org/html/2510.20461v1#S6)

## The unnormalized finite-volume bound

Write $z=q/(1-q)$ and $w(F)=\sum_{B\in F}z^{|B|}$ for a finite collection of nonempty finite sets. For all $t\ge0$,
$$P_A(A_t\in F)\le e^{-\gamma t}\sqrt{w(F)/z^{|A|}}.\tag{3}$$
Here $\gamma=\gamma(q)>0$ is any common spectral-gap lower bound for the FA-1f chain on nonempty vacancy sets of a finite path with healthy exterior. The one-dimensional uniform bound is the input used in §6, including the proof of its Lemma 6.4. A rectangular box in any dimension has a Hamiltonian nearest-neighbor path (scan each successive slice in reverse order). Its FA-1f Dirichlet form dominates that of the path, with the same Bernoulli measure conditioned on a nonempty vacancy set. It therefore has this same lower bound.

To prove (3), take successively larger boxes $V$ containing $A$ and the members of $F$. The stationary law of the restricted chain is $\pi_V^*(B)=z^{|B|}/[(1+z)^{|V|}-1]$. The centered $L^2(\pi_V^*)$ semigroup contraction and Cauchy–Schwarz give
$$P_A^V(A_t\in F)\le\pi_V^*(F)+e^{-\gamma t}\sqrt{\pi_V^*(F)/\pi_V^*(A)}.$$
The first term tends to zero, while the ratio in the second stays fixed. From a finite seed, the graphical construction agrees with the infinite chain until vacancies approach the boundary, with probability tending to one at each fixed time as the box expands. This proves (3). In particular there is exponential escape from every fixed finite collection of configurations.

## Counting sparse configurations inside the propagation cone

For $s\in[t,t+1]$ all vacancies stay inside a box $Q_t$ with at most $C_d(t+1)^d$ sites except on an event of probability $Ce^{-bt}$. Indeed to propagate graph distance $k$ from $A$ requires a nearest-neighbor sequence of $k$ ordered clock rings. The union bound uses at most $|A|(2d)^k$ paths and expected ordered tuples $(t+1)^k/k!$ per path (also for paths that revisit sites). Take $k$ a sufficiently large multiple of $t+1$.

For $M=|Q_t|$, $1\le k\le M$ and $Z=\max(1,z)$,
$$ w(\{B\subseteq Q_t:1\le |B|\le k\})\le(k+1)(e M Z/k)^k. $$
This uses $\binom Mj\le(eM/j)^j$ and monotonicity of the resulting bound up to $j=M$. For $d=1$ take $k=\lfloor at\rfloor+2$ with $a>0$ so small that $a\log(e C Z/a)<\gamma$, increasing $C$ to bound $M/t$. For $d\ge2$ take $k=\lfloor at/\log(2+t)\rfloor+2$ with $a(d-1)<\gamma$. The logarithm of this weight is at most $\gamma t$ for all large $t$. Equation (3) then bounds the probability at any fixed $s\in[t,t+1]$ of having at most $k$ vacancies all in $Q_t$ by $C_Ae^{-\gamma t/2}$.

For the whole unit interval, either the bad event occurs at $t$, or a transition into the low-count set has to occur. On the good propagation event its pre-jump state lies in the same box and has at most $k$ vacancies if the target threshold is $k-1$. The rate of such transitions is at most $|Q_t|$; integrating the fixed-time bound gives at most $C_A |Q_t|e^{-\gamma t/2}$. The two spare units and an arbitrarily small reduction of $a$ accommodate rounding and $s$ in place of $t$. The upper bound in one dimension follows from $|Q_t|=O(t)$. Summability over integer times proves the asserted almost-sure bounds. The endpoint $q=1$ in one dimension follows separately by pure nearest-neighbor growth once the finite gaps in the seed fill.
