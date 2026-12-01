# An explicit finite determinant for nonreturn of an excited random walk

For a nearest-neighbor walk on the integers, take independent identically distributed cookie stacks at the sites, with at most $M$ initial cookies followed by fair coins. The $M$ entries at one site can be random and dependent, and can favor either direction. Assume weak ellipticity, so that the all-left and all-right words of length $M$ both have positive probability. The input is just the annealed probability of each of the $2^M$ possible initial arrow words. Write $Y$ for the number of right arrows in one such word and $\delta=2E Y-M$. We compute the probability of never returning to zero for the entire transient regime of this model ($|\delta|>1$), in terms of an invertible matrix of size $M$ with explicit convergent entries. Its size does not grow with the number of spatial sites. The same matrix gives the full stationary law of the backward branching chain, its power-tail constant, and the walk speed.

This answers Problem 3.12 of Kosygina–Zerner under their assumptions (IID), (BD), (WEL), namely case (3.10). The separate general stationary-ergodic setting in (3.9) is outside the result. Zerner's two-cookie formula, the Basdevant–Singh branching generating function and the speed bounds in *Involve* give earlier special cases and relations involving unknown stationary probabilities. The coefficients below contain no such unknowns. [Survey, Problems 3.11–3.12](https://arxiv.org/html/1204.1895v2) · [Zerner](https://arxiv.org/abs/math/0403060) · [Basdevant–Singh](https://arxiv.org/abs/math/0611580) · [Speed bounds and the finite set of unknown stationary masses](https://msp.org/involve/2019/12-1/involve-v12-n1-p08-s.pdf)

## The formula

By reflection it suffices to treat $\delta>1$. Let $U(j)$ be the number of successes before the $j$-th failure in a fresh site's arrow sequence, with $U(0)=0$. Write $Q_j(z)=E z^{U(j)}$. These rational functions are explicit: scan each initial word up to its $j$-th failure, returning $z$ to the power of the accumulated successes if that failure occurred. Otherwise, with $y$ successes and $f$ failures seen, return $z^y(2-z)^{-(j-f)}$. Average over the finite word distribution.

Put $\phi(z)=1/(2-z)$ and $B(z)=E[z^Y(2-z)^{M-Y}]$. Then $Q_j(z)=B(z)\phi(z)^j$ for $j\ge M$, also when the last initial arrow supplies the final failure. Define
$$t=(1-z)^{-1},\quad z_k=1-(t+k)^{-1},\quad w_0=1,\quad w_k=\prod_{i=0}^{k-1} B(z_i),\quad H_z(j)=\sum_{k=0}^\infty w_k z_k^j.$$
Write $[z^r]$ for the Taylor coefficient at zero and $H_r^{\circ}(j)=[z^r]H_z(j)$. For $0\le r<M$ form the $M\times M$ matrix
$$ D_{0r}=[z^r]\sum_{k\ge0}w_k,\qquad
D_{jr}=[z^r]\sum_{k\ge0}w_k\big(z_k^j-Q_j(z_k)\big)\quad(1\le j<M).$$
Let $c=D^{-1}(1,0,\ldots,0)^t$ and $h(j)=\sum_{r=0}^{M-1}c_r H_r^{\circ}(j)$. If $p_1$ is the annealed probability of a right first arrow, the requested answer is
$$\boxed{P_0(X_n\ne0\text{ for every }n\ge1)=p_1(1-h(1)).}$$
All entries and $h(1)$ use rational power series and convergent scalar sums. Equivalently use Cramer's rule. For $\delta<-1$, exchange right and left throughout. For $|\delta|\le1$ recurrence gives zero under the same hypotheses.

## Convergence and inversion proof

The disk $|z|<1$ maps to $\Re t>1/2$ and $z_{k+1}=\phi(z_k)$. Uniformly for $z$ in a small closed disk around zero, $|z_k|<1$ and
$$B(z_k)=1-\delta/(t+k)+O((1+k)^{-2}),\qquad |w_k|\le C(1+k)^{-\delta}.$$
This follows by expanding the finite polynomial $E[(t+k-1)^Y(t+k+1)^{M-Y}]/(t+k)^M$ and summing logarithms for the large factors. Thus $H_z(j)$ is analytic near zero, uniformly bounded over $j$, and tends to zero locally uniformly as $j\to\infty$ by dominated convergence. These statements also hold for its fixed Taylor coefficients. Truncating any matrix entry after $K$ terms costs $O(K^{1-\delta})$, by the same uniform bounds and Cauchy's formula.

Extend the large-population transition to all $j\ge0$ as a **signed** kernel $K^*$ with row generating function $B(s)\phi(s)^j$. Each row has absolutely summable coefficients since its only possible pole is at 2; rows $j\ge M$ are genuine transition probabilities. Termwise summation and $w_{k+1}=w_k B(z_k)$ yield
$$ (I-K^*)H_z(j)=z^j,\qquad (I-K^*)H_r^{\circ}(j)=\mathbf1_{j=r}.$$
In particular the $M$ columns are linearly independent as functions on all populations, and are harmonic for the true chain outside $\{0,\ldots,M-1\}$.

If $Dc=0$, their linear combination $g$ vanishes at zero and tends to zero at infinity. It is harmonic at every positive integer by the remaining rows of $D$ and the high-population identity. The real columns are sufficient here. A nonzero $g$ would attain its positive maximum or negative minimum at a finite positive state, from which a single transition to zero has positive probability (take the first $j$ arrows left). This contradicts harmonicity. Hence $g=0$, column independence implies $c=0$, and $D$ is invertible. For the stated right side, $h$ is bounded, harmonic at all positive states, $h(0)=1$, and $h(j)\to0$. On any path avoiding zero the population tends to infinity almost surely, since every finite set has a uniformly positive one-step absorption probability and cannot be visited infinitely often on survival. Bounded convergence applied to the stopped harmonic function identifies $h(j)$ with the extinction probability.

After the initial right step, the walk reaches level $n$ before returning to zero exactly when the forward population started with one survives through the first $n-1$ site stacks. Indeed the number of available departures to the right at a site is the number of successes before exhausting the available left departures; each right excursion, if it returns, uses one of those successes. Iterating this counting rule until the walk hits either endpoint gives the equivalence. There is almost surely no walk confined forever to a finite interval, because every site eventually has only fair arrows. Pass to the limit. The site of the first step is independent of the positive-site stacks, and in the right-transient regime the walk started by stepping left must cross zero again. This proves the formula.

For example, the determinant gives nonreturn about $0.88119$ and speed about $0.87756$ for the three-cookie stack $(0.94,0.97,0.92)$. For $(0.90,0.80,0.95,0.85)$ it gives about $0.78797$ and $0.75736$, respectively. These are numerical evaluations. The checker compares two truncations, recovers the classical two-cookie benchmark, and independently computes stationary quantities for backward chains capped at 15 and 30.

[The speed and stationary tail](SPEED.md) · [Formal identities](BranchingIdentities.lean) · [Finite checker and numerical examples](check.py)
