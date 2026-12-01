# Local return probabilities

Throughout, $D=-\Delta$, $a_\pm$ are the mean horizontal edge conductances, $m_\pm=2+2a_\pm$, and $g_s(\theta)=g(\lambda h+s\mu)$ as in [the recurrence proof](README.md). We establish pointwise even-time return equivalents. A logarithmic equivalent for a cumulative Green function alone would give insufficient information for the first of them.

## Two half-lines with finite mean conductances

Assume $a_\pm<\infty$ and $a_++a_->0$. Put $\varepsilon=\sqrt s$. At each fixed real $v$ and $c>0$ the energy limit is

$$
\lim_{s\downarrow0}\sqrt{s}\,g_{cs}(\sqrt{s}\,v)
=F_c(v)
=\frac1{\sqrt{cm_++v^2a_+}+\sqrt{cm_-+v^2a_-}} . \tag{2}
$$

To prove this, divide the discrete energy by $\varepsilon$ and interpolate profiles linearly at the points $\varepsilon j$. The gradient term is exactly the integral of the squared derivative of this interpolant. By the Cesàro assumptions the measures

$$
\varepsilon\sum_j \left(c\mu_j+
\frac{2(1-\cos(\varepsilon v))}{\varepsilon^2}h_j\right)\delta_{\varepsilon j}
$$

converge on compact intervals to densities $cm_\pm+v^2a_\pm$ on the respective half-lines. For an interval on one half-line, subtract two cumulative sums; approximation by step functions then gives convergence against continuous compactly supported functions. Mass at site zero contributes $O(\varepsilon)$.

Sampling a compactly supported smooth profile equal to one at zero proves the upper bound on the limiting minimum. For the lower bound choose profiles within $o(\varepsilon)$ of the discrete infimum. Their rescaled energies are bounded by the upper bound. On every compact interval the interpolants are uniformly bounded and equicontinuous, from the value at zero and the gradient bound. A diagonal subsequence converges uniformly on compact sets and weakly in the local Sobolev space $H^1$. Local uniform convergence and the locally bounded masses give convergence of the potential terms on compact intervals with endpoints of zero limiting mass. Weak lower semicontinuity of the gradient followed by exhaustion bounds the limiting energy from below by the continuum minimum. The continuum minimum on one half-line with density $b>0$ is $\sqrt b$, achieved by $e^{-\sqrt b\,|x|}$. This follows by completing the square and integrating the cross term; truncated smooth approximations attain the same infimum. The two sides add, giving (2).

**An integrable difference.** For $0<s\le1$ there is an environment-dependent constant $C$ such that

$$
g_s(\theta)\le\frac{C}{\sqrt s+|\theta|},\qquad -\pi\le\theta\le\pi. \tag{3}
$$

Indeed $q_j\ge2s$. The crossing-radius argument of the recurrence proof with total load $q$ gives $g_s\le C/\sqrt s$, choosing $R\asymp1/\sqrt s$. For $|\theta|$ near zero, $H(r)\ge c_0r$ for all large $r$, so the horizontal load alone gives $g_s\le C/|\theta|$. Away from zero a fixed active layer bounds the Green function by a constant. These estimates also hold for each killed strip, by extension of the admissible profiles by zero.

The normalized minimizing voltage $f_{s,\theta}(j)$ in a strip satisfies $0\le f(j)\le\rho_s^{|j|}$, where $\rho_s=1+s-\sqrt{(1+s)^2-1}$. Positivity and the upper bound follow from the discrete maximum principle on each side, comparing to the constant potential $2s$ solution with voltage one at zero. In particular $\rho_s\le e^{-c_0\sqrt{s}}$ for $0<s\le1$. The hypothesis gives $\sum_{|j|\le r}\mu_j\le C(1+r)$, and summation by parts therefore yields $\sum_j\mu_j f(j)^2\le C/\sqrt s$, uniformly in the strip and frequency. Differentiating the finite matrix inverse gives

$$
-\partial_s g_{M,s}(\theta)
=g_{M,s}(\theta)^2\sum_{|j|\le M}\mu_j f_{M,s,\theta}(j)^2 .
$$

Integrating from $s$ to $cs$ with fixed $c>1$ and exhausting the strips now gives
$0\le g_s(\theta)-g_{cs}(\theta)\le C_c\sqrt s/(\sqrt s+|\theta|)^2$.
Thus after $\theta=\sqrt{s}\,v$, the scaled difference is dominated by $C_c/(1+|v|)^2$. The full integrals of $g_s$ are $O(1+|\log s|)$ by (3), so the prefactors $1+s$ and $1+cs$ in (1) may be replaced by one in this *difference*, at an error tending to zero.

Write $L(s)=G(1/(1+s))$. Dominated convergence using (2) gives

$$
L(s)-L(cs)\longrightarrow
\frac{\mu_0}{2\pi}\int_{\mathbb R}[F_1(v)-c^{-1/2}F_1(v/\sqrt c)]\,dv
=K\log c,\quad K=\frac{\mu_0}{2\pi(\sqrt{a_+}+\sqrt{a_-})}.
$$

For the last identity integrate first symmetrically to $B$ and change variables in the second term. The result is twice the integral of $F_1$ from $B/\sqrt c$ to $B$. Here $vF_1(v)\to1/(\sqrt{a_+}+\sqrt{a_-})$ as $v\to+\infty$, also when one mean vanishes.

**From differences to a single time.** Reversibility makes $u_n=\|P^n{\bf1}_0\|_{\ell^2(\mu)}^2/\mu_0$ nonincreasing, since $P$ is a contraction. For $0<a<b$, the difference limit implies

$$
\sum_{n\ge0}u_n(e^{-an/N}-e^{-bn/N})\longrightarrow K\log(b/a).
$$

Indeed substitute $s=e^{a/(2N)}-1$ and squeeze the ratio $(e^{b/(2N)}-1)/s\to b/a$ between fixed constants. Give $y=e^{-n/N}\in[0,1]$ mass $u_n(y-y^2)$. The preceding limit at $(a,b)=(j+1,j+2)$ gives convergence of every moment, including the total mass. The limit measure is the pushforward under $y=e^{-x}$ of $K(e^{-x}-e^{-2x})\,dx/x$, by the elementary Frullani integral. Polynomials approximate continuous functions uniformly on the compact interval. The limits of the moments consequently imply weak convergence. Dividing by $y-y^2$ on any compact subinterval of $(0,1)$ yields $\sum_{aN<n\le bN}u_n\to K\log(b/a)$; the limiting measure gives no mass to interval endpoints. The means on $(N,bN]$ and $(N/b,N]$ bound $Nu_N$ from below and above in the limit by $K\log b/(b-1)$ and $K\log b/(1-1/b)$. Letting $b\downarrow1$ proves $nu_n\to K$.

## Finite total horizontal conductance and combs

Now suppose $0<H=\sum_jh_j<\infty$. The applicable scale is $\theta=s^{1/4}v$ and the vertical spacing is still $\varepsilon=\sqrt s$. In the energy divided by $\varepsilon$, the speed measure $\varepsilon\sum\mu_j\delta_{\varepsilon j}$ converges to $2\,dx$. The horizontal potential measure
$\lambda(s^{1/4}v)\sum h_j\delta_{\varepsilon j}/\varepsilon$
converges to $Hv^2\delta_0$. This follows by first summing over a fixed finite set of sites and then using summability for the tails. The compactness and sampling proof of (2) applies verbatim to these two nonnegative measures; uniform convergence of the voltage near zero preserves the atom, whose voltage is one. The two continuum half-lines each contribute $\sqrt2$, and the atom contributes $Hv^2$. Therefore

$$
\sqrt s\, g_s(s^{1/4}v)\longrightarrow (2\sqrt2+Hv^2)^{-1}.
$$

For domination, the uniform potential again gives $g_s\le C/\sqrt s$. Fix a site $j_*$ of positive weight. Cauchy–Schwarz bounds $1\le 2f(j_*)^2+2|j_*|E$, giving $g_s\le 2/(\lambda h_{j_*})+2|j_*|\le C/\theta^2$ on $0<|\theta|\le\pi$. Combining the bounds gives the integrable majorant $C/(1+v^2)$ after scaling. Equation (1) and $\int_{\mathbb R}du/(A+Bu^2)=\pi/\sqrt{AB}$ give

$$
G(1/(1+s))\sim \frac{\mu_0}{2^{7/4}\sqrt H}s^{-1/4}.
$$

With $1/(1+s)=e^{-t/2}$ the coefficient of $t^{-1/4}$ becomes $\mu_0/(2^{3/2}\sqrt H)$. The power-series Karamata theorem and the monotone density theorem (or interval differences of its partial-sum equivalent) give $u_n\sim \mu_0 n^{-3/4}/[2^{3/2}\sqrt H\,\Gamma(1/4)]$. This covers the $K$-comb and arbitrary summable horizontal weights.

**Direct probabilistic normalization for the usual single comb.** Start on the backbone at the origin. A vertical excursion has first-return generating function $1-\sqrt{1-z^2}$ conditional on taking the first step vertically. Indeed, the first hitting-time generating function from height one is the smaller root of $r=z(1+r^2)/2$, and the first vertical step multiplies it by $z$. A horizontal step has Fourier generating function $z\cos\theta$. Each of these alternatives has probability $1/2$. At successive backbone visits the strong Markov property gives the geometric series with common term $\tfrac12(1-\sqrt{1-z^2}+z\cos\theta)$. Its constant horizontal Fourier coefficient equals

$$
G(z)=\frac{1}{2\pi}\int_{-\pi}^{\pi}\frac{2\,d\theta}{1+\sqrt{1-z^2}-z\cos\theta}
=\frac{\sqrt2}{\sqrt{1-z^2+\sqrt{1-z^2}}}.
$$

The elementary integral follows by the tangent half-angle substitution. In $w=z^2$, the leading singularity is $\sqrt2(1-w)^{-1/4}$, giving $\sqrt2\,n^{-3/4}/\Gamma(1/4)$ for the backbone return probability. As a finite check the coefficient of $w$ is $3/8$, the direct two-step return. This agrees with the exact single-comb Green function of Bertacchi–Zucca and the preceding general formula at $\mu_0=4,H=1$. The coefficient printed in the survey’s (23) is half this value. [Original comb Green function](https://arxiv.org/abs/math/0008042) · [Survey, Theorem 14 and Question 3](https://doi.org/10.3390/e26121082)
