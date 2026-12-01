# Explicit norm estimates for the frequency cutoff

Let $g$ be the convolution on the line of $1_{[-2,2]}$, two copies of the uniform probability density on $[-1/4,1/4]$, and a smooth even probability density supported on $[-1/4,1/4]$. It is smooth, even, supported in $[-3,3]$ and one on $[-1,1]$. Its $L^1$ norm is 4. Differentiating the first factor gives a signed measure of total variation 2. Differentiating one box as well gives a second-derivative $L^1$ bound of 8. Take $\psi(t)=g((t-t_0)/\epsilon)+g((t+t_0)/\epsilon)$ on the fundamental interval, extended periodically.

For a multiplier $H$ smooth on the two supporting arcs let
$$U=\sup\max(|H|,\epsilon|H'|,\epsilon^2|H''|).$$
For each center $t_*$, the rescaled product $G(s)=g(s)H(t_*+\epsilon s)$ has $\|G\|_1\le4U$, $\|G''\|_1\le(8+4+4)U=16U$. Twice integrating by parts, $|\widehat G(y)|\le8U/(1+y^2)$ for every real $y$. Consequently
$$\|K_{\psi H}\|_1\le16U\sum_{n\in\mathbb Z}\frac{\epsilon}{1+(n\epsilon)^2}
 \le16U(\epsilon+\pi)\le200U.$$
The sum bound follows by comparing the positive decreasing half of the summand with its integral. This uniform bound is the reason for rescaling the cutoff derivatives.

On both arcs $1/4<|t|<1/2$. For $M(t)=2\cos(3\pi t/2)$ we have $|M|\le30\epsilon$, $|M'|<10$, $|M''|<45$. Also $|1/h|<1$, $|(1/h)'|<3$ and $|(1/h)''|<21$. Thus $U(M/h)\le42\epsilon$, giving $\|K_{\psi M/h}\|_1\le8400\epsilon$. For $j=k-1\ge1$, the magnitude of $h^j$ is at most $4^j$; its first and second derivatives are bounded by $7j4^{j-1}$ and $49j(j-1)4^{j-2}$. These imply $U(h^{k-1})\le16^k$, also for $j=1$ when the second derivative vanishes. We use $\|K_{\psi h^{k-1}}\|_1\le200\cdot16^k$.

On the closed ball of radius $r$, the map $a\mapsto a^{\odot k}$ is $kr^{k-1}$-Lipschitz. Summation gives a Lipschitz bound
$$3200(e^{16r}-1)\le \frac{51200r}{1-16r}<0.052,$$
using $e^x\le1/(1-x)$ for $0\le x<1$. The first-term norm $8400\epsilon$ is less than $r/2$. These bounds apply simultaneously to every binary sequence, since $\|e\|_\infty\le1$.

## Local dependence on the optional pairs

For each integer $n$ the displacement $a_n$ depends continuously on $e$ in the product topology. Finite iterations from zero have the property: localize each absolutely summable convolution to finitely many indices and truncate the uniformly convergent degree series, then pass to uniform limits. The contraction rate is independent of $e$, so the limiting fixed point retains the property. Since the convolutions commute with integer shifts, the construction is equivariant. The sequence is recovered from the presence of the fixed satellites of residue $3/4$. Thus every binary pattern is encoded in the tilings by this single $f$.

## The half-line example approaches two periodic point sets rapidly

For $e_n=1_{n\ge0}$ the forcing sequence $b=-K_{\psi M/h}*e$ is Schwartz. Indeed the Abel limit of the geometric series for $\mathcal F e$ equals $(1-e^{-2\pi it})^{-1}$ on the cutoff support. Its product with the multiplier extends smoothly by zero. Picard iterates from zero belong to $\ell^1$ and are Cauchy there: the very same Lipschitz estimate works in $\ell^1$ for inputs in the $\ell^\infty$ ball, since $\|a^{\odot k}-c^{\odot k}\|_1\le kr^{k-1}\|a-c\|_1$. Thus $a\in\ell^1$.

In fact $\sum_n(1+|n|)^s|a_n|<\infty$ for every nonnegative integer $s$. Write $K_k=K_{\psi h^{k-1}}$ and $w_N(n)=\min(N,(1+|n|)^s)$. The inequality
$$w_N(n)\le2^s\big[(1+|n-m|)^s+w_N(m)\big]$$
bounds the weighted norm of $K_k*a^{\odot k}$. The first term summed over $k$ with weights $1/k!$ is uniformly finite since $\|a^{\odot k}\|_1\le r^{k-1}\|a\|_1$ and $\|(1+|\cdot|)^s K_k\|_1\le C_{s,\epsilon}(1+k)^{s+2}8^k$ by $s+2$ integrations by parts. In the second term split the $m$-sum into a finite part and a tail where $|a_m|\le u$. The finite part is bounded uniformly in $N$. The tail is at most
$$2^s u\Big[\sum_{k\ge2}\|K_k\|_1 r^{k-2}/k!\Big]\|w_N a\|_1.$$
Choose $u$ so that the coefficient is below $1/2$, using $a_m\to0$. Absorbing this term in the fixed-point equation bounds $\|w_N a\|_1$ independently of $N$. Monotone convergence finishes the proof. In particular the center displacements decay faster than every power on both sides of the interface.
