# The asymptotic scalar nonacceleration constant is at most 16

Let $q=\mu/L$, $h=\gamma L$, $\delta=1-\beta$, and let $\rho$ denote the worst-case scalar heavy-ball rate in the iterate convention of Hernanz. Uniformly over all constant tunings, for $0<q\le1/1024$,
$$ \rho\ \ge\ 1-\frac{16q}{1-454q}. $$
Consequently $\limsup_{\kappa\to\infty} c_1(\kappa)\le16$, where $1-c_1(\kappa)/\kappa$ is the optimal scalar worst-case rate. Hernanz’s Theorem C gives $50/3$ in this limit, and his Proposition 2 shows that $16$ is the smallest asymptotic coefficient obtainable by combining the slow-quadratic bound with single-jump projected cycles. Our bound reaches that method limit. Determining the actual optimal scalar coefficient remains open. For finite $q$ take the better of Hernanz’s bound and ours. [Hernanz, Appendix D](https://arxiv.org/abs/2611.12310)

We use three inputs from that appendix. For $0\le\beta<1$, $0<h<2(1+\beta)$, set $u_K=1-\cos(2\pi/K)$ and
$$ \chi(u)=4(u-h/4)^2-h^2/4+2h\delta+qh^2. $$
If $u_K\ge\delta/2$ and $\chi(u_K)\le0$ then a projected scalar $K$-cycle exists (equation (19) and Lemma 6). A cycle also exists whenever $h(6-25q)\ge50\delta$ in the present range (Lemma 7). The quadratic of curvature $\mu$ has spectral radius $r$ with $1-r\le qh/(1-\sqrt\beta)$ (Lemma 8). These are published inputs. The estimate below uses the fine spacing of $u_K$ only when $h$ is small; when $h$ is larger the real quadratic root gives a better bound directly.

If a cycle exists, $\rho\ge1$. Unstable quadratic tunings likewise give $\rho\ge1$. For a stable tuning with negative momentum, the two roots at $\mu$ have opposite sign and the positive root $r_+$ satisfies $1-r_+=qh/(1-r_-)<qh<2q$. It remains to take $0\le\beta<1$ and assume there is no projected cycle. Lemma 7 then gives $\delta/h>(6-25q)/50>1/9$.

**Steps $h\ge400q$.** For the quadratic at $\mu$, substituting a root $1-v$ gives the polynomial $v^2-(\delta+qh)v+qh$. Its discriminant exceeds
$$ \delta^2(1-4qh/\delta^2)\ge (1-324/400)\delta^2> (2\delta/5)^2. $$
The smaller root is $v=2qh/(\delta+qh+\sqrt{(\delta+qh)^2-4qh})$. Since $1-\rho\le 1-r\le v$, we get $(1-\rho)/q<18/(1+2/5)=90/7<16$.

**Steps $0<h<400q$.** Choose $K\ge4$ with $u_{K+1}<h/4\le u_K$; this is possible since $u_4=1$. Monotonicity of $\sin x/x$ on $(0,\pi/2]$ gives $u_K/u_{K+1}\le(1+1/K)^2\le1+3/K$. Also $u_{K+1}=2\sin^2(\pi/(K+1))\ge8/(K+1)^2$, so $1/K^2\le4/(K+1)^2<h/8$. Thus
$$ 0\le u_K-h/4\le3h/(4K),\qquad
   4(u_K-h/4)^2\le (9/32)h^3. $$
If $\delta/h\le1/8-q/2-9h/64$ then both $u_K\ge h/4\ge\delta/2$ and $\chi(u_K)\le0$. This would give a cycle. Therefore
$$ (1-\rho)/q \le h(1+\sqrt\beta)/\delta
    \le 2h/\delta < 16/(1-4q-9h/8) \le 16/(1-454q). $$
The denominators are positive by $q\le1/1024$. All estimates are uniform in the step and momentum, so taking the infimum of rates over tunings and then the limit superior gives the assertion.

Combining this upper bound with the published tuning lower bound gives $8\le\liminf c_1(\kappa)\le\limsup c_1(\kappa)\le16$. Neither the existence of a scalar limit nor equality at either endpoint follows here.
