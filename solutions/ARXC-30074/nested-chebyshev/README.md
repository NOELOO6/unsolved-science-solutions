# Which stopping times can share a minimax gradient-descent schedule?

Kornowski and Shamir asked whether a predetermined positive stepsize schedule can accelerate the last iterate at every stopping time on all smooth convex objectives. Zhang, Lee, Du and Chen answered yes in 2025, with exponent about 1.119. We study the exact stopping-time question on positive semidefinite quadratics. The fixed-horizon Chebyshev schedule is classical. Our results concern compatibility between horizons, an explicit infinite schedule, and the difference between optimizing objective error exactly and optimizing the gradient rate. [Original question](https://proceedings.mlr.press/v247/kornowski24a.html) · [General convex answer](https://proceedings.mlr.press/v291/zhang25a.html) · [Fixed-horizon formula, §5.2](https://arxiv.org/abs/2607.02053) · [Related Chebyshev orderings and numerical stability](https://proceedings.mlr.press/v139/agarwal21a.html)

## Exact common stopping times

Let the quadratic have Hessian with spectrum in $[0,L]$, $L>0$, and have a minimizer. Write $x=\lambda/L$, normalize each step by $h=L\eta$, and let $p_t(x)=\prod_{i=1}^t(1-h_i x)$. With starting distance at most $R$, the worst objective gap over this entire class is exactly $(LR^2/2) E_t^2$, where $E_t=\max_{[0,1]}\sqrt{x}|p_t(x)|$. Diagonalization gives the upper bound and one dimension attains it.

**Theorem.** For $1\le n<m$, a common schedule attains the exact fixed-horizon minimax objective gap at both $n$ and $m$ if and only if $2n+1$ divides $2m+1$. The successive positive exact horizons therefore grow by at least $m\ge 3n+1$. There is one infinite schedule attaining equality in this spacing at every stage, with exact horizons $1,4,13,40,\ldots$. Every intervening last iterate is within a factor **9 in objective error** of its own fixed-horizon minimax benchmark.

**Proof of the fixed-horizon benchmark and uniqueness.** Set $d=2n+1$ and $x=\sin^2\theta$, $0\le\theta\le\pi/2$. Define
$$P_d(x)=\frac{\sin(d\theta)}{d\sin\theta},\qquad P_d(0)=1.$$
This is a polynomial of degree $n$ by the multiple-angle identity (or the recurrence $S_{d+2}=2(1-2x)S_d-S_{d-2}$ for $S_d=dP_d$). Its $n$ simple roots are $\sin^2(j\pi/d)$, $1\le j\le n$. Its weighted norm is $1/d$. To prove uniqueness among all real degree-at-most-$n$ polynomials normalized at zero, interpolate at $x_j=\sin^2((j+1/2)\pi/d)$, $0\le j\le n$. The Lagrange coefficient $\ell_j(0)$ has sign $(-1)^j$. Since $\sqrt{x_j}P_d(x_j)=(-1)^j/d$, interpolation of $P_d(0)$ gives $\sum_j |\ell_j(0)|/\sqrt{x_j}=d$. Interpolation of any competitor gives $1\le d E_n$. Equality forces its values to agree with $P_d$ at every node. The roots yield a positive-step realization.

**Compatibility.** A prefix polynomial divides every later polynomial. Its first root $\sin^2(\pi/d)$ has to equal $\sin^2(k\pi/e)$ for $e=2m+1$ and $1\le k\le m$. Both angles belong to $(0,\pi/2)$, hence $e=kd$. Conversely, for $e=qd$ each old root reappears with index $qj$ and all roots are simple. Append the reciprocal new roots as steps. This also characterizes any finite or infinite list of exact horizons by divisibility at consecutive pairs.

**Order within a refinement.** For odd $q$, the appended full block has residual $P_{qd}/P_d=\sin(qd\theta)/(q\sin(d\theta))$, with the removable values given by continuity. Its absolute value is at most one by the elementary multiple-angle bound $|\sin(qv)|\le q|\sin v|$. Order new steps from smallest to largest. For each fixed $x$, factors $|1-hx|$ are at most one until $hx>2$, then at least one afterwards. The maximum absolute prefix product is therefore at one of the two ends of the block. The conclusion also holds if a factor vanishes. Every prefix is nonexpansive from the block entry in exact arithmetic.

Start at $d=1$, refine repeatedly by $q=3$, and set $n=(d-1)/2$. Between $n$ and the next endpoint $(3d-1)/2$, prefix stability gives $E_t\le1/d$. Since $2t+1<3d$ before the endpoint, the worst objective gap is less than $9 LR^2/[2(2t+1)^2]$. At the endpoint itself the benchmark is attained.

## Gradient accuracy and a second anytime schedule

At an exact objective horizon, $|P_d(1)|=1/d$. Thus if a schedule attains the exact objective benchmark infinitely often, its worst gradient norm cannot be $o(LR/t)$ along all times. There is also a quantitative form. For any competitor with $E=\|\sqrt{x}p\|_\infty$ and $g=|p(1)|$,
$$1\le(d-1/d)E+g/d.$$
Indeed $x_n=1$ and $|\ell_n(0)|=1/d$. To see this, $C(x)=\cos(d\theta)/\cos\theta$ is a polynomial of degree $n$ with roots at the other nodes, $C(0)=1$, and $|C(1)|=d$ by taking the endpoint limit. Use $\ell_n=C/C(1)$ in the preceding interpolation inequality.

A different *single* infinite schedule attains the optimal order for every spectral power $s>0$ simultaneously:
$$\max_{0\le x\le1}x^s|p_t(x)|\le C_s/(t+1)^{2s}.$$
In particular its gradient norm is $O(LR/t^2)$ and its objective gap is $O(LR^2/t^2)$ at every time. For this schedule concatenate independent Chebyshev blocks of lengths $1,2,4,8,\ldots$, ordering steps increasingly within each block. Let $m$ be the most recently completed length. For $t\ge1$, $2m-1\le t\le4m-2$. Each completed block of length $b$ satisfies $|P_{2b+1}(x)|\le\min(1,1/((2b+1)\sqrt{x}))$. All other block factors, including the incomplete block, have modulus at most one. For $k=\lceil 2s\rceil$, once $k$ blocks are complete the last $k$ lengths are at least $m/2^{k-1}$. Putting $a=m/2^{k-1}$ gives
$$x^s|p_t(x)|\le x^s\min(1,(a\sqrt{x})^{-k})\le a^{-2s}.$$
The last inequality follows by splitting at $a\sqrt{x}=1$. Since $m\ge(t+1)/4$, the constant $C_s=2^{2s(k+1)}$ works, including the finite initial times when fewer than $k$ blocks are complete (there $t+1<2^k$). At $x=0$ the expression vanishes.

**Matching order.** For any normalized residual of degree $t\ge1$, take $\delta=1/(4t^2)$ and $M=\max x^s|p(x)|$. Its norm on $[\delta,1]$ is at most $M\delta^{-s}$. Chebyshev extrapolation from that interval to zero amplifies by at most
$$T_t((1+\delta)/(1-\delta))=\cosh(2t\,\mathrm{atanh}(1/(2t)))\le\cosh(\log 3)=5/3.$$
Here $\mathrm{atanh}(u)/u$ is increasing by its positive power series. The extrapolation inequality follows by subtracting a multiple of the Chebyshev polynomial matching the extrapolation point: a larger outside value would force alternating signs at its $t+1$ extrema and an additional zero outside the interval. Consequently $M\ge(3/5)(4t^2)^{-s}$ for every schedule. These guarantees concern exact iterates from the initial point. Perturbation amplification from an interior step has a different product of factors.

## Verification

Run `python3 check.py`. It checks divisibility of integer residual polynomials by exact long division independently of trigonometric root matching, tests endpoint identities, and exercises actual prefixes of both schedules on a spectral mesh. The finite mesh is a numerical regression check. The all-spectrum bounds follow from the proofs above. `NestedSteps.lean` proves the ordered-prefix theorem for arbitrary finite lists and real eigenvalues and verifies the index divisibility equivalence.
