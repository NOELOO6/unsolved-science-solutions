# What can the survival tail of an open rectangle determine?

Consider a unit-speed specular billiard in a rectangle of width $A$ and height $h$. Both vertical sides absorb. On each horizontal side, the reflecting set consists of the same finitely many disjoint closed intervals in $(0,A)$, separated from one another and from the corners by holes of positive width. Denote the interval lengths by $L_1,\ldots,L_m>0$. Use uniform position and uniform direction (normalized Liouville volume) at time zero. We determine the late-time survival probability $P(t)$ exactly, including its first oscillating term. **The tail uniquely determines the height and all distinct reflecting lengths.** For known width it also recovers the multiplicities. It cannot distinguish permutations or translations of the intervals within the specified class.

This gives an exact expansion and inverse theorem for the family above, addressing Problems 17 and 19 in Dettmann's survey. The same formula yields hole-placement optima (Problem 3) and describes exactly which neighborhoods survive (Problem 7) for this geometry. The source also asks about more general polygonal and chaotic tables. Prior results identify slow escape in open squares, and calculate survival in stadium and circular tables; a $1/t$ exponent alone is insufficient to identify even this rectangular family. [Dettmann, Problems 3, 7, 17, 19](https://arxiv.org/html/1007.4166v1) · [Open circle and square, 2001](https://www.sciencedirect.com/science/article/pii/S0378437101001388) · [Dettmann–Georgiou, stadium](https://www.sciencedirect.com/science/article/abs/pii/S0167278909003017) · [Exact survival in an open circle](https://doi.org/10.1080/10586458.2024.2423180)

## An exact formula after a finite transient

Write $y_+=\max(y,0)$. Measure the direction $\theta\in[0,\pi/2]$ from vertical after taking absolute values. Under Liouville measure its density is $2/\pi$. Put $u=\sin\theta$, $v=\cos\theta$, $d=h u/v$, $z=t v/h$, $N=\lfloor z\rfloor$, $r=z-N$. Fix $\theta_0>0$ small enough that $h\tan\theta_0$ is less than every hole width, including the two end holes. For every $t>\max(A/\sin\theta_0,3h/\cos\theta_0)$,
$$
P(t)=\frac{2}{\pi A}\int_0^{\theta_0}\sum_{i=1}^{m}
\left[(1-r)(L_i-(N-1)d)_++r(L_i-Nd)_+\right]d\theta.\tag{1}
$$
This finite integral is elementary piecewise: split where $z$ is an integer and where $k h\tan\theta=L_i$ for the active indices. The integrands are linear combinations of $1,\cos\theta,\tan\theta,\sin\theta$.

Indeed directions above the cutoff reach an absorbing vertical wall before time $t$. At smaller angles there are at least two horizontal-wall hits. Their coordinates form a monotone progression with step $d$. It cannot jump over a hole. All the hits must lie in the same reflecting interval. The part before the first hit and the part after the last each extend horizontally by at most $d$, so they cannot touch a vertical wall when the hit positions lie in the interval. Given the first-collision phase, the Lebesgue measure of initial horizontal positions giving $k$ successful hits in an interval of length $L$ is therefore $(L-(k-1)d)_+$. The uniform vertical starting position makes the time to the first horizontal wall uniform on $[0,h/v]$, in either vertical direction. The hit count is $N$ or $N+1$ with probabilities $1-r,r$. Reflection of the horizontal velocity gives the same lengths. This proves (1); corner or endpoint equalities have measure zero.

Late survivors have $|v_x|\le A/t$ and their first and last wall hits belong to one reflecting interval. Their entire path stays within $h\tan\theta=O(1/t)$ horizontally of that interval, i.e. inside the corresponding neighborhood of vertical periodic paths in phase space. For fixed total reflecting length and number of intervals, equal lengths minimize the entire sufficiently late survival curve. Coalescing lengths into one interval maximizes it if the number of intervals may vary (otherwise this is the supremum). Indeed each of the positive parts in (1) is convex as a function of $L$, vanishes at zero and is superadditive on the nonnegative axis. Apply Jensen's inequality for the minimum and superadditivity for the maximum. For comparisons use a common transient large enough for the layouts being compared. The leading coefficient below also makes the minimum strict if the lengths differ.

## Third-order expansion in continuous time

Put $S_j=\sum_i L_i^j$ and $r_0=\{t/h\}$. Uniformly for all sufficiently large real $t$,
$$
P(t)=\frac{1}{\pi A}\left[\frac{S_2}{t}+\frac{h S_2}{t^2}
+\frac{h^2(1+r_0(1-r_0))S_2+S_4/12}{t^3}\right]+O(t^{-4}).\tag{2}
$$
There is a genuine oscillation at third order; its size is determined by the height and the leading coefficient.

Here are remainder details. Substitute $s=t\sin\theta$. The integrand vanishes beyond a fixed $s$ (the physical cutoff $s\le A$ suffices). The contribution for one interval is an expectation of $(L-s+C d)_+$, with $C=1+r$ of weight $1-r$ and $C=r$ of weight $r$. Its mean is $1$. On bounded $s$, $d=hs/t+O(t^{-3})$, and $r$ is within $O(t^{-1})$ of $r_0$ in circular distance. The laws of $C$ at two phases at circular distance $b$ admit a coupling of mean absolute difference at most $3b$: on an ordinary subinterval couple the two choices by a common uniform variable (crossing the threshold changes the value by at most one extra unit), and concatenate through 0 when needed. The phase laws at 0 and 1 coincide. Outside $|s-L|\le C_0/t$ both positive-part branches have the same sign and the mean of $C$ eliminates phase dependence exactly. Inside this interval replacing $r$ by $r_0$ incurs $O(t^{-2})$ pointwise and hence $O(t^{-3})$ after $s$-integration. Replacing $d$ by $hs/t$ everywhere incurs a further $O(t^{-3})$. All cutoffs may be extended beyond the support; each $L_i<A$.

The angular Jacobian is $t^{-1}(1+s^2/(2t^2)+O(t^{-4}))$. For $e=h/t$ and fixed $c$, the integral of $(L-(1-ce)s)_+$ is $L^2/(2(1-ce))$, and $\int_0^L s^2(L-s)ds=L^4/12$. The two moments of the phase law are $1$ and $1+r_0(1-r_0)$. Expand the geometric denominator to order two and sum to obtain (2).

The proof of tail inversion, including a complete equivalence criterion, is in [INVERSE.md](INVERSE.md). The [Lean certificate](EscapeIdentities.lean) checks the finite-difference and phase identities. The [exact finite checker](check.py) also compares the gap formula directly to unfolded trajectories.

A [numerical quadrature cross-check](asymptotics.py) tests (2) against (1) at 24 times, including the narrow neighborhoods of integer multiples of the height.
