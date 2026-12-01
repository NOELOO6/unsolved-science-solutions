# Sharp convergence rates for the two heat stencils

Katalova, Nikbakht and Remizov measure the supremum-norm error of two
three-point approximations to the heat semigroup. At each fixed time $t>0$
write $P_t=e^{t\partial_x^2}$ and $E_n^T=T(t/n)^n-P_t$. Their first-order
walk $G$ places mass $1/4$ at each of $\pm2\sqrt{t/n}$ and the rest at zero.
Their second-order walk $S$ places mass $1/6$ at each of $\pm\sqrt{6t/n}$.
Put $r=1$ for $G$ and $r=2$ for $S$. The following answers the rate question in
§§3–4, including the observations about smoothness, oscillations, and the
apparent third-order behavior of $S$. [Source, v5](https://arxiv.org/html/2301.05284v5)

| Initial condition $f$ | Sharp exponent $s$ in $\|E_n^T f\|_\infty\asymp n^{-s}$ |
|---|---|
| $e^{-|x|^\alpha}$ or $\lvert\sin x\rvert^\alpha$, $\alpha>0$ outside the even integers | $\min(r,(1+\alpha)/2)$ |
| These two families at positive even integers | $r$ |
| $\sin x$, $\cos x$, $\sin^3 x$, $e^{-x^2}\sin x$, any nonzero Schwartz function | $r$ |
| $\sin x\,\lvert\sin x\rvert$, also after adding $e^{-x^2}$ | $\min(r,3/2)$ |

The true slopes for both cusp families equal $-(1+\alpha)/2$ on $0<\alpha<1$.
The first stencil saturates at order one and the second at order two. The last
threshold is $\alpha=3$, with the smooth exceptions above. For $e^{-x^4}$,
the published second-stencil regression over $4\le n\le11$ gave about
$-3.08$. The asymptotic slope is **−2**. An independent grid calculation
gives −3.11 over that short window, then −2.010 using $n=64,128,256$.
The numerical slopes depend on the sampling grid. The theorem concerns the
supremum on the whole line.

## Central frequencies and the smooth limit

Write $d=4,6$ and $w=1/4,1/6$ respectively, $h=\sqrt{dt/n}$,
$K=2\pi/h$, and $m(\theta)=1-2w+2w\cos\theta$. The walk has Fourier
multiplier $m(h\xi)^n$. On the cell $|\xi|\le K/2$ it is bounded by
$e^{-c_t\xi^2}$, since $1-\cos\theta\ge 2\theta^2/\pi^2$ for
$|\theta|\le\pi$ and $m\ge0$. Every translated cell has the same bound in
its local coordinate. With $z=t\xi^2/n$, the two log multipliers for one step
are
$$
 \log m_G=-z-z^2/6+O(z^3),\qquad
 \log m_S=-z+z^3/15+O(z^4).
$$
Consequently $n^r(m(h\xi)^n-e^{-t\xi^2})$ on the central cell converges to
$b_r(\xi)e^{-t\xi^2}$, where $b_1=-t^2\xi^4/6$ and $b_2=t^3\xi^6/15$.
These scaled differences are bounded by $C_t(1+|\xi|^{2r+2})e^{-c_t'\xi^2}$.
For $|h\xi|$ below a fixed small constant this follows by the mean value
estimate on the exponential and the displayed log series. In the rest of the
cell $n=O(\xi^2)$ and both unscaled terms are exponentially small. This also
proves summable domination on the integer frequency lattice.

Use the Fourier convention $\hat f(\xi)=\int e^{-ix\xi}f(x)\,dx$, with
inverse factor $1/(2\pi)$. Write $B_r f$ for the inverse transform of
$b_r e^{-t\xi^2}\hat f$. In particular
$$
 B_1 f=-t^2(P_tf)^{(4)}/6,\qquad B_2 f=-t^3(P_tf)^{(6)}/15.
$$
For Schwartz data the noncentral cells are $o(n^{-r})$ by rapid Fourier
decay. For trigonometric polynomials all frequencies are eventually in the
central cell. Thus $n^rE_n^T f\to B_r f$ uniformly in either case. The limit
is nonzero for the claimed nonconstant data by Fourier injectivity. Sine
and cosine are translates, so their error norms agree at every $n$. On a
single mode of frequency $u>0$ the two leading norm constants are
$t^2u^4 e^{-tu^2}/6$ and $t^3u^6 e^{-tu^2}/15$. Their ratio $2tu^2/5$
can lie on either side of one. This rules out a universal ordering of the
two logarithmic intercepts.

## Algebraic Fourier tails and localized cusps

For $f=e^{-|x|^\alpha}$ put $p=1+\alpha$. At every non-even $\alpha>0$,
$$
 \hat f(\xi)=c_\alpha |\xi|^{-p}+o(|\xi|^{-p}),\qquad
 c_\alpha=2\Gamma(1+\alpha)\sin(\pi\alpha/2)\ne0.
$$
To verify this without assuming differentiability at zero, subtract a smooth
cutoff equal to one there and the model $-|x|^\alpha e^{-|x|}$ from $f$.
The Fourier transform of the model is
$-2\Gamma(p)\operatorname{Re}(1+i\xi)^{-p}$. The remainder near zero and
its $j$th one-sided derivatives have bounds $O(|x|^{\alpha+\delta-j})$
with $\delta=\min(1,\alpha)>0$. On a smooth dyadic annulus of radius
$u\le1$, integration by parts $N$ times bounds its transform by
$C_N u^{1+\alpha+\delta}\min(1,(u|\xi|)^{-N})$.
Sum the geometric estimates on both sides of $u=1/|\xi|$ with
$N>1+\alpha+\delta$. All contributions away from zero decay rapidly.
The same argument applies to periodic cusps after localization at each zero.

Let $g_t(x)=e^{-x^2/(4t)}/\sqrt{4\pi t}$ and
$F_p(v)=\sum_{j\ne0}|j|^{-p}e^{ijv}$. Uniformly for $x\in\mathbb R$,
$$
 E_n^T f(x)=n^{-r}B_rf(x)+K^{-p} c_\alpha g_t(x)F_p(Kx)
                 +o(n^{-r})+o(K^{-p}).
$$
Indeed, in cell $j\ne0$ write $\xi=jK+u$. The heat multiplier there
contributes exponentially little in total. For fixed $u,j$,
$K^p\hat f(jK+u)\to c_\alpha |j|^{-p}$ and $m(hu)^n\to e^{-tu^2}$.
The product with the cell indicator is bounded by
$C |j|^{-p}e^{-c_t u^2}$ because $|jK+u|\ge |j|K/2$.
Dominated convergence in the sum of the $L^1(du)$ norms proves the uniform
inverse-transform estimate; the central-cell estimate was proved above.

For $p<2r$ the norm has the exact equivalent
$K^{-p}|c_\alpha|g_t(0)2\zeta(p)$, attained to leading order at zero.
For $p>2r$ it is asymptotic to $n^{-r}\|B_r f\|_\infty$.
At equality $p=2r$, evaluate at $x=0$ and $x=\pi/K$. The continuous central
term has difference $o(n^{-r})$, and $F_p(0)>F_p(\pi)$ makes the difference
of the alias terms a nonzero constant times $n^{-r}$. Hence the two terms
cannot cancel in supremum norm. The same proof works with conjugate one-sided
tail constants for a localized odd cusp. In that case the Fourier series
contains a sine component, and evaluating at two phases of different values
again gives the lower bound. For instance, a smooth localization of
$x|x|$ gives exponents 1 and $3/2$. The positive quartic exponential printed
in Appendix A.22 grows without bound, outside the stated space $UC_b$.

## Periodic cusps and oscillations

For $|\sin x|^\alpha$ the Fourier coefficients vanish at odd integers and on
$2\mathbb Z$ satisfy $a_l=A|l|^{-p}+o(|l|^{-p})$ with $A\ne0$. Indeed,
the local model $|x|^\alpha$ at 0 and at $\pi$ has the same nonzero leading
cosine coefficient, by the preceding dyadic argument. The two coefficients
add on the even lattice. For $\sin x|\sin x|$ the local models at 0 and
$\pi$ are opposite odd cusps. Their sine transforms have nonzero leading
coefficient (the model $x|x|e^{-|x|}$ has transform given by subtracting
the two one-sided Laplace integrals). They add on the odd lattice and have
magnitude asymptotic to a positive constant times $|l|^{-3}$.

The central-cell contribution is $O(n^{-r})$. On translated cells, use the
Gaussian cell bound and sum over lattice points. The resulting total is
$O(K^{-p}\sum_{j\ne0}|j|^{-p})$, since each translated discrete Gaussian
has bounded total independently of its center. For the lower bound, fix a
nonzero low Fourier coefficient. Its error coefficient has size comparable
to $n^{-r}$. Also take a frequency $l$ on the allowed parity lattice within
one of $K$. Its multiplier stays bounded below uniformly, the heat multiplier
there tends to zero, and $|a_l|\asymp K^{-p}$. A Fourier coefficient is at
most the supremum norm, giving both lower bounds, including the threshold.
Adding $e^{-x^2}$ to the signed periodic cusp preserves its sharp exponent:
the added error is $O(n^{-r})$ and decays at spatial infinity for each fixed
$n$. Translated copies of the periodic supremum therefore give the same
lower bound.

There is an explicit oscillation for $|\sin x|^\alpha$ when $p<2r$. Define
$\Theta_t(y)=\sum_{l\in 2\mathbb Z} e^{-t(l-y)^2}$. Then
$$
 K^p\|E_n^T f\|_\infty
 = |A|\sum_{j\ne0}|j|^{-p}\Theta_t(jK)+o(1).
$$
On each fixed cell the Fourier coefficients have the same eventual sign and
are $A|jK|^{-p}(1+o(1))$ uniformly at bounded distance from its center.
The local multiplier converges to the Gaussian uniformly on each bounded
interval. Gaussian tails and $\sum |j|^{-p}<\infty$ bound the remaining
cells uniformly. The triangle inequality and evaluation at $x=0$ give the
same leading term. By the Gaussian Poisson summation formula $\Theta_t$ has
strictly positive Fourier coefficients, so $\Theta_t(1)<\Theta_t(0)$.
The displayed sum therefore takes different values at $K=0$ and $K=1$
modulo 2. Because $K$ grows as a constant times $\sqrt n$ with vanishing
successive increments, both phases are subsequential limits. Thus persistent
waves can occur in the normalized periodic error. In contrast, the localized
$e^{-|x|^{9/2}}$ in Figure 18 is in the $p>2r$ regime for both stencils.
Its normalized error converges to a positive constant, so its early waves
do not represent an oscillatory leading term.

## Reproduction and prior work

Run `python3 check.py` with the standard library. The checker verifies the
rational log coefficients, the exact discrete moments, 1,968 lattice
frequency tests and the short- and longer-window regressions. It measures
the smooth example on $[0,3]$ with spacing $1/64$ and evaluates the Gaussian
integral by quadrature. Those floating-point regressions illustrate the
analytic result. Lean verifies the exact coefficients, uniqueness of the
second-order three-point stencil, the iterated eigenmode formula, and a
uniform-error lemma for the separate question in [SUPERFAST.md](SUPERFAST.md).

Prudnikov treated model examples, and Galkin and Remizov established general
derivative-based upper estimates for Chernoff products. The central expansions
here are the elementary Fourier form of cumulant expansions for lattice
walks. The cusp rates, threshold lower bounds and explicit periodic leading
term address the empirical questions for these two operators.
[Prudnikov](https://arxiv.org/abs/2012.09615) ·
[Galkin and Remizov](https://arxiv.org/abs/2104.01249) ·
[Lattice expansions in binomial approximation](https://www.mdpi.com/2227-9091/4/2/15)
