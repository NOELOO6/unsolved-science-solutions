# How many sorting permutations does a scalar heavy-ball cycle search require?

For fixed period $K$, the scalar cycle search in Goujaud, Taylor and Dieuleveut sorts the $K$ iterates and solves one linear feasibility problem per proposed order. Section 2 suggests that one order suffices. We give an exact counterexample at $K=5$. On every fixed smooth strongly convex class $0<\mu<L$, the minimum number of orders required is unbounded: it grows at least logarithmically along all odd periods. For each $K\ge3$ there is also a single class arbitrarily close to condition number one on which different tunings require at least $\varphi(K)/2$ orders. Time shifts and global sign changes do not eliminate these obstructions. [Original paper, §2](https://arxiv.org/abs/2502.19916)

For the main scalar nonacceleration question, a separate estimate lowers the published asymptotic upper bound on the best rate coefficient from $50/3$ to $16$. This reaches the known limit of the single-jump cycle and slow-quadratic method. [Rate proof](RATE.md)

## An exact five-cycle

Use the iteration $x_{t+1}=(1+\beta)x_t-\beta x_{t-1}-\gamma g(x_t)$, with $g=f'$. Fix $\gamma=1$, $\beta=99/100$, $\mu=7/2$, and $L=15/4$. The period-five orbit is
$$ (x_0,x_1,x_2,x_3,x_4)=(8,-8,5,0,-5). $$
At these points prescribe $g(x_t)=(1+\beta)x_t-x_{t+1}-\beta x_{t-1}$, with indices modulo five. In increasing order of the points the adjacent gradient slopes are $363/100,18/5,891/250,11/3$. They all lie strictly between $\mu$ and $L$. Linearly interpolate $g$ between the nodes and extend it affinely with slope $\mu$ on each exterior ray. Its integral is differentiable, $\mu$-strongly convex and $L$-smooth. This exhibits an exact period-five orbit with distinct iterates. All quadratics of this curvature class are stable at this tuning since $0<\beta<1$ and $0<\gamma L<2(1+\beta)$.

The proposed order starts with the smallest and second-smallest time indices adjacent on the time cycle. We exclude **every** weak ordering with that property, in either temporal direction. Rotate time so the minimum occurs at time zero. For each sorted list $s=(0,s_1,s_2,s_3,s_4)$ with $s_1=1$ or $4$, let $d_a=x_{s_{a+1}}-x_{s_a}\ge0$, $a=0,1,2,3$, and set $G_t=(1+\beta)x_t-x_{t+1}-\beta x_{t-1}$. A feasible orbit satisfies $R_a=100(G_{s_{a+1}}-G_{s_a}-\mu d_a)\ge0$. The listed nonnegative weights $w$ give $w\cdot R=c\cdot d$ identically. Each component of $c$ is strictly negative.

| $s_1s_2s_3s_4$ | $w$ | $c$ |
| --- | --- | --- |
| 1234 | 0,1,1,0 | −99,−250,−251,−100 |
| 1243 | 0,0,0,1 | −100,−100,−1,−52 |
| 1324 | 0,1,0,0 | −99,−250,−99,−100 |
| 1342 | 0,1,0,1 | −199,−251,−99,−150 |
| 1423 | 0,0,1,0 | −100,−1,−152,−1 |
| 1432 | 0,0,1,0 | −100,−100,−151,−99 |
| 4123 | 0,0,1,0 | −99,−99,−151,−100 |
| 4132 | 0,0,1,1 | −99,−99,−151,−51 |
| 4213 | 0,1,0,0 | −100,−251,−100,−1 |
| 4231 | 0,1,0,0 | −100,−251,−100,−99 |
| 4312 | 0,0,1,2 | −99,−199,−150,−103 |
| 4321 | 0,1,0,1 | −1,−52,−100,−52 |

These four-variable identities follow by substitution and are independently recomputed by the verifier. Nonnegativity forces all $d_a=0$, so no nonconstant cycle can have one of those orders. Applying the same argument to the sign-reversed function and orbit excludes the corresponding adjacent-maximum patterns. Both the strict inequalities for the example and the coefficient negativity persist on an open neighborhood of its tuning and curvature endpoints.

## How long can the method move in one direction?

On a cycle write $v_t=x_t-x_{t-1}$ and let $s_t$ be the secant slope of $g$ between those iterates (any value in $[\mu,L]$ if they coincide). Subtraction gives
$$ v_{t+1}=(1+\beta-\gamma s_t)v_t-\beta v_{t-1}. $$
For $\beta>0$ assume both angles
$$ \theta_h=\arccos\big((1+\beta-\gamma h)/(2\sqrt\beta)\big),\qquad h=\mu,L, $$
lie in $(0,\pi)$. Any run of $r$ consecutive strictly positive velocities, maximal on the periodic orbit, satisfies
$$ \pi/\theta_L-1\ \le r\ \le \pi/\theta_\mu+1. $$
The same holds for a negative run. Unwrap the run and its two neighboring sites to the integers and multiply its velocities by $\beta^{-t/2}$ and a common sign, obtaining $y_t>0$ inside and $y_t\le0$ at the two neighbors. Then $y_{t-1}+y_{t+1}=a_t y_t$ with $2\cos\theta_L\le a_t\le2\cos\theta_\mu$. On an interval of $m$ sites multiply by the positive Dirichlet vector $\phi_j=\sin(\pi j/(m+1))$ and sum. The left side is $2\cos(\pi/(m+1))\sum\phi_j y_j$ plus the left and right exterior values times $\phi_1$ and $\phi_m$. For the full run these corrections are nonpositive. This gives the lower bound on $r$. On its $r-2$ interior sites both corrections are nonnegative, giving the upper bound. When $r\le2$ this upper bound already follows from $\theta_\mu<\pi$.

A nonconstant periodic orbit has no consecutive zero velocities. At an isolated zero the recurrence makes the neighbors opposite in sign. Let $q$ be the number of cyclic strict sign runs after deleting the zeros. Then the number of zeros is at most $q$ and
$$ \frac{K}{\pi/\theta_\mu+2}\le q\le\frac{K}{\pi/\theta_L-1}. $$
A fixed sorting order determines $q$, including for weakly sorted nonconstant cycles. Replace each zero velocity by the sign given by its tie-breaking ranks. Its two neighbors have opposite signs, so this substitution preserves the total number of sign changes. All nonzero signs already follow from the ranks. Rotation of time, its reversal, and changing the sign of all points preserve this integer.

## A lower bound at every fixed condition number

Fix $a=(\mu+L)/2$. For any odd $K\ge64$, use the frequencies $m=1,R,R^2,\ldots\le K/64$, where $R$ is a power of two greater than $6\pi^2\sqrt{2a/\mu}$. All these $m$ are coprime to $K$. Set $\gamma_m=4\sin^2(\pi m/K)/a$. For each $m$ sample $x_t=\cos(2\pi mt/K+\phi)$ with a phase chosen to make all samples distinct. At $\beta=1$ the forced gradient is exactly $a x_t$. At nearby $\beta$ its correction is $(1-\beta)(x_{t-1}-x_t)/\gamma_m$. The finitely many secant slopes thus remain strictly inside $(\mu,L)$ for a common $\beta<1$ sufficiently close to one. The interpolation used above gives a genuine scalar $K$-cycle for every selected tuning. They are all strictly in the quadratic stability region. Projected harmonic cycle constructions, including nontrivial winding, already appear in the work of Fotopoulos, Helcig, Deck and Alsbach. The restriction below applies to *all* cycles at the given tuning. [Projected-cycle construction](https://odi.inf.ethz.ch/blog/heavy-ball-one-dimension/)

At $\beta=1$ the angles equal $2\arcsin(\sqrt{h/a}\sin(\pi m/K))$. On $[0,\pi/2]$ use $2x/\pi\le\sin x\le x$ and on $[0,1]$ use $x\le\arcsin x\le\pi x/2$. By continuity we may also require of the chosen $\beta$ that
$$ 2\sqrt{\mu/a}\,m/K\le\theta_\mu\le\theta_L\le2\pi^2\sqrt2\,m/K<\pi/2. $$
The run count therefore lies in the interval
$$ [(2/(3\pi))\sqrt{\mu/a}\,m,\ 4\pi\sqrt2\,m]. $$
The choice of $R$ makes all these intervals disjoint. Since one sorting order supplies at most one run count, at least $1+\lfloor\log_R(K/64)\rfloor$ orders are necessary to cover all these tunings. The condition number was held fixed throughout, and the same momentum works for the entire collection at each $K$.

## Separation by angular neighbors

If the curvature interval and tuning can vary together, fix $K\ge3$ and a residue $m$ coprime to $K$, modulo sign. Put $\lambda_m=4\sin^2(\pi m/K)$. Use a common class with $\mu=1-\varepsilon$, $L=1+\varepsilon$, common $\beta=1-\varepsilon^2$, and stepsize $\gamma_m=\lambda_m$ for small $\varepsilon>0$. The forced gradient increments after multiplication by the stepsize have slope between $\lambda_m(1-\varepsilon)$ and $\lambda_m(1+\varepsilon)$. The strict secant argument above gives a genuine cycle. Every nonconstant cycle at these parameters must have its two lowest ranks at time separation $\pm m^{-1}\bmod K$ for all sufficiently small $\varepsilon$.

To prove this, take a contrary sequence with $\varepsilon\to0$. Center the samples and scale their range to one; translating the gradient's argument and rescaling preserves slopes and the forced-gradient equation. Pass to a convergent subsequence in the finite-dimensional centered unit-range set, keeping the weak sorting order fixed. The forced gradients have mean zero, so the limiting slopes force $G_t=\lambda_m x_t$ (differences already imply equality up to a constant). The resulting linear recurrence has exactly the real solutions $A\cos(2\pi mt/K)+B\sin(2\pi mt/K)$, with $A,B$ not both zero. On a regular $K$-gon the two smallest scalar projections must be angular neighbors: they are the two sample points nearest the minimum direction, including both choices when the second rank ties. Their time difference is precisely $\pm m^{-1}$. This contradicts the weak order. Equivalently, finitely many bad normalized order cones are compact and disjoint from the limiting eigenspace on the unit-range section. Varying the parameters slightly keeps them infeasible while preserving the explicit strict-cycle witness. There are finitely many $m$ at fixed $K$, so one common sufficiently small $\varepsilon$ works for all. Distinct inverse classes modulo sign require distinct sorting orders, giving the claimed $\varphi(K)/2$ lower bound for this single class and momentum.

The one-dimensional nonacceleration result and the spectral treatment of the second riddle are existing work. The results here address the conjectured completeness of one permutation and quantify the number of genuinely different orderings that a scalar cycle search must represent. The written proof supplies the trigonometric comparison and compactness arguments. The Lean certificate checks the five-cycle interpolation inequalities and algebra behind the order exclusions; the Python verifier checks the rational certificates independently. [Existing one-dimensional result](https://arxiv.org/abs/2610.25104) · [Spectral analysis of the second riddle](https://arxiv.org/abs/2610.09912) · [Later rate constants](https://arxiv.org/abs/2611.12310) · [Catalogue’s earlier certificate](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30151/unbowedgod-heavy-ball-riddle1-lean4.json)

[Lean cycle certificate](ScalarCycleOrders.lean) · [Exact Python verifier](check.py)
