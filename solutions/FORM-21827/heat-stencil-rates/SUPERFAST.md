# The quantified error bound and a coefficient-based approximation

The separate question in §2.3 of Katalova–Nikbakht–Remizov specifies a single
$M$ in a bound $M/q^n$ valid for **every** $f$ in a dense linear subspace.
For fixed $t,n$ the error is a bounded linear operator $A$. Applying the
bound to $\lambda f$ and letting $\lambda\to\infty$ forces $Af=0$ on this
subspace and hence everywhere. Thus any family satisfying the printed bound
must give the exact product for each tested $t,n$. This implication even
holds for $M$ depending on $t$ or $n$, provided it is independent of $f$.
[Source, §2.3](https://arxiv.org/html/2301.05284v5)

A bound $M_t\|f\|q_t^{-n}$ instead expresses accuracy on the unit ball.
Here is a single explicit Chernoff family for that formulation on a class
with variable diffusion, drift and potential on $UC_b(\mathbb R)$.
Assume $a,a',b,c$ are bounded uniformly continuous, $a$ differentiable
and $a\ge a_0>0$. No higher coefficient derivatives are needed. Write
$L=a\partial^2+b\partial+c$. The construction uses Gaussian integrals and
coefficient evaluations. Its error in operator norm for fixed $t>0$ is
$\exp(-\Omega_t(n\log n))$. The cost of the increasing integral dimension
is a separate numerical issue.

## Reduction to a bounded drift

Let $y=\Phi(x)=\int_0^x a(u)^{-1/2}\,du$. This bi-Lipschitz change of
variable gives an isometric isomorphism of the two $UC_b$ spaces. Chain
differentiation gives the transformed operator
$\partial_y^2+\beta(y)\partial_y+\gamma(y)$ with
$\beta(\Phi(x))=(b(x)-a'(x)/2)/\sqrt{a(x)}$ and
$\gamma(\Phi(x))=c(x)$. Both coefficients are bounded uniformly continuous.
The change of variable also identifies the twice differentiable domains with
both derivatives in $UC_b$. Bounded smooth mollifications form a core there:
mollify all derivatives up to order two uniformly. The graph norm of the
transformed generator is equivalent to the twice-differentiable graph norm,
by the interpolation estimate
$\|f'\|\le 2\|f\|/s+s\|f''\|/2$ for every $s>0$ (Taylor's formula).
Thus the construction uses the same closure as the source.

## Integral operators

Put $B=\beta\partial+\gamma$, let $P_s$ denote integration against the
explicit free Gaussian $g_s$, and define $D_0(h)=P_h$. For $j\ge1$ set
$$
 D_j(h)=\int_{s_i>0,\ \sum_{i=1}^j s_i<h}
 P_{h-\sum s_i} B P_{s_1} B P_{s_2}\cdots B P_{s_j}\,ds_1\cdots ds_j .
$$
Each $B P_s$ uses only $g_s$, its first derivative and the two coefficients.
For $0<s\le H$,
$\|BP_s\|\le \|\beta\|/\sqrt{\pi s}+\|\gamma\|
\le C_H/\sqrt{s}$. The simplex beta integral gives
$$
 \|D_j(h)\|\le (C_H\sqrt{\pi h})^j/\Gamma(1+j/2),\qquad h\le H.
$$
The sum is the target semigroup. To see the identification, denote the
known generated semigroup by $U$. Differentiate
$U(h-s)P_s f$ at $0<s<h$ to obtain $-U(h-s)B P_s f$; Gaussian smoothing
puts $P_sf$ in the twice-differentiable domain. Strong continuity at
the endpoints and the integrable estimate justify the Duhamel formula
$U(h)=P_h+\int_0^h U(h-s)BP_s\,ds$. Iterate it. The remainder is bounded
by the same simplex bound with an additional factor
$\sup_{v\le H}\|U(v)\|$ and tends to zero. This argument identifies the
sum in the proof. Only the finite integrals occur in the approximation.

For $h>0$ put $m=\lfloor 1/h\rfloor$, $\theta=1/h-m$, and take
$$
 C(h)=\sum_{j=0}^m D_j(h)+\theta D_{m+1}(h),\qquad C(0)=I.
$$
At integer changes of $1/h$ the two formulas meet, giving strong
continuity. Each term is strongly continuous for $h>0$ by rescaling the
simplex, strong continuity of its convolution factors, and the integrable
majorant above. Near zero the one-step error is bounded by the series tail
from $m+1$. For $h\le1$ sufficiently small its successive terms in steps of
two have ratio at most $C_1^2\pi h/(1+(m+1)/2)$. The even and odd tails
are therefore bounded by twice their respective initial terms. In particular
$\delta(h)=\|U(h)-C(h)\|\le \exp[-c h^{-1}\log(1/h)]$ for some $c>0$,
using the elementary growth of the gamma function (or Stirling's formula).
This bound implies tangency on the generator core since $\delta(h)=o(h)$.

Stability near zero follows from $\|U(h)\|\le e^{h\|\gamma\|}$ and
$\delta(h)=o(h)$. On a compact interval away from zero the finite simplex
bounds give a uniform bound. For $h\ge1$, the formula equals
$P_h+D_1(h)/h$, with norm bounded by
$1+2\|\beta\|/\sqrt{\pi h}+\|\gamma\|$. Together these give
$\|C(h)\|\le e^{\omega h}$ for a fixed $\omega$. Finally the telescoping
identity bounds the $n$-step error by $n e^{O(t)}\delta(t/n)$.
Conjugate back by $\Phi$ to obtain the stated family on the original line.
The proof gives a normalized result for the specified regularity of $a$;
the source also discusses arbitrary uniformly continuous $a$.

Koudjinan's 2026 preprint had already given superfast Richardson
extrapolations in analytic settings, and credits prior Chernoff product
estimates. The construction above uses one family of truncated perturbation
integrals on $UC_b$ and yields a unit-ball estimate. The main submission
addresses the sharp rates for the specific unmodified stencils.
[Koudjinan](https://arxiv.org/abs/2610.16094)
