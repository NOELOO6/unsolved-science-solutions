# The raw moments of Pillai's gcd sum

Write $P(n)=\sum_{j=1}^n\gcd(j,n)$, $A(n)=P(n)/n$, and $L=\log x$. Tóth asked for the raw integer moments of $P$. Zhang and Zhai obtained the requisite normalized moment theorem in 2013. Corollary 2 of their paper displays a factor $x^2$ for the raw moment for every integer $k\ge2$. The endpoint $j=n$ gives $P(n)\ge n$. Summing just the $m$ terms with $m<n\le 2m$ gives at least $m^{k+1}$. This contradicts the displayed corollary for every such $k$, for every fixed candidate polynomial, on choosing its allowed error parameter sufficiently small. The corrected exponent, polynomial, and error follow from Theorem 1 of the same paper. [Article and original TeX](https://cs.uwaterloo.ca/journals/JIS/VOL16/Zhang/zhang20.html)

## Corrected integer moments and transfer of errors

For fixed $k\ge2$, let $Q$ and $\beta=\beta_k<1$ be exactly those of Zhang and Zhai's Theorem 1. Then
$$
 \sum_{n\le x} P(n)^k=x^{k+1}R(\log x)+O_{k,\epsilon}(x^{k+\beta+\epsilon}),\qquad
 R=Q-k\sum_{j=0}^{\deg Q}{(-1)^jQ^{(j)}\over(k+1)^{j+1}}.
$$
In particular the degree remains $2^k-1$, and the leading coefficient is the leading coefficient of $Q$ divided by $k+1$.

Indeed if $M(x)=\sum_{n\le x}A(n)^k$, the exact raw sum is $x^kM(x)-k\int_1^x t^{k-1}M(t)\,dt$. Integrate its polynomial terms, absorbing the finite lower endpoint in the error. Equivalently $(D+k+1)R=(D+1)Q$, with $D$ ordinary differentiation. The finite derivative formula is the inverse on polynomials. Conversely, partial summation with $t^{-k}$ sends the raw error $O(x^{k+\theta})$ to $O(x^\theta)$ whenever $0<\theta<1$. Its main term recovers precisely $Q$ by the same differential equation, since $D+1$ is invertible. Thus an improvement of the power exponent in either formulation transfers without loss after shifting by $k$. A bounded endpoint term is harmless in both directions.

## Real powers and the reciprocal transition

For fixed real $q,r$, put $z=2^q$, and
$$
 G_q(s)=\prod_p (1-p^{-s})^{z}
  \sum_{e\ge0}(1+e(1-1/p))^q p^{-es},\qquad C_q=G_q(1)/\Gamma(z)>0 .
$$
Then for $r>-1$, the sum of $n^r A(n)^q$ up to $x$ is asymptotic to $C_q x^{r+1}L^{z-1}/(r+1)$. For $r<-1$ the series converges and its tail beyond $x$ is asymptotic to $C_q x^{r+1}L^{z-1}/(-r-1)$. For $r=-1$ the partial sum is asymptotic to $C_q L^z/z$. The diagonal $r=q$ gives the full transition for the raw real moments of $P$.

To prove the formulas, group the gcd sum by divisors to get $A(n)=\sum_{d\mid n}\varphi(d)/d$. This gives multiplicativity and the displayed prime-power coefficients. In the half-plane of absolute convergence $F_q(s)=\sum A(n)^q n^{-s}=\zeta(s)^z G_q(s)$. The coefficient of $p^{-s}$ in each factor of $G_q$ is $(2-1/p)^q-2^q=O_q(1/p)$. Higher local coefficients are polynomially bounded in their index, by convolution of the binomial series and the displayed prime-power series. These bounds hold uniformly on compact $q$-intervals. Consequently $G_q$ has an absolutely convergent Dirichlet series locally uniformly on $\Re s>1/2$. Its product at 1 is positive by absolute convergence and positivity of each real local factor.

The classical Selberg–Delange expansion for a zeta power times an absolutely convergent factor gives
$$
 M_q(x)=\sum_{n\le x}A(n)^q=x\left(C_q L^{z-1}+c_1 L^{z-2}+O_q(L^{z-3})\right),
 \quad c_1={G'_q(1)+(z\gamma-1)G_q(1)\over\Gamma(z-1)} .
$$
Use the entire reciprocal gamma function at its zeros. The two coefficients follow by expanding $[h\zeta(1+h)]^zG_q(1+h)/(1+h)$ at $h=0$. One may equivalently apply the classical expansion to the generalized divisor function followed by convolution with the coefficients of $G_q$, splitting at $\sqrt x$. Absolute convergence at $3/4$ controls all logarithmic moments and the tail. Constants are uniform for $q$ in a compact interval. Partial summation proves the three leading formulas above, with integration from $x$ to infinity for the convergent tail. [Granville and Koukoulopoulos](https://doi.org/10.1007/s11139-018-0119-3)

For $q<0$, the critical sum satisfies a sharper formula with zero constant term:
$$
 H_q(x)=\sum_{n\le x} A(n)^q/n
 ={C_q\over z}L^z+
 {G'_q(1)+z\gamma G_q(1)\over\Gamma(z)}L^{z-1}+O_q(L^{z-2}).
$$
Indeed $H_q=M_q(x)/x+\int_1^x M_q(t)/t^2\,dt$. Integrate the expansion from 2 and bound the tail of the integrated remainder by $O(L^{z-2})$. This yields the stated coefficients and a possible constant $B$. For $h>0$, $F_q(1+h)=h\int_0^\infty H_q(e^v)e^{-hv}dv$, including the mass at 1. The decaying remainder after the leading power and constant is $o(1)$ under this averaging, so $F_q(1+h)=G_q(1)h^{-z}+B+o(1)$. The Euler factorization instead gives $G_q(1)h^{-z}+O(h^{1-z})$. Here $0<z<1$, which forces $B=0$. In particular the reciprocal raw sum grows as $2C_{-1}\sqrt{\log x}$, with its next term of order $1/\sqrt{\log x}$.

Finally set $r=-1+u/L$. Uniformly for $u$ bounded,
$$
 {1\over C_q L^z}\sum_{n\le x}n^r A(n)^q
 \longrightarrow \int_0^1 e^{uv}v^{z-1}\,dv .
$$
In fact the critical weights $A(n)^q/n$ on $v=\log n/L$, divided by $C_qL^z$, have cumulative mass tending to $v^z/z$ on $[0,1]$, including the vanishing normalized atom at zero. Integrate $e^{uv}$ against these measures. Uniformity follows from equicontinuity on a compact rectangle, or integration by parts. The same proof applies for varying $q\to-1$ by the uniform asymptotics above. Control the interval $[0,\delta]$ by its mass, then send $\delta\downarrow0$. On the raw diagonal $q=r=-1+u/L$ one may replace the denominator by $C_{-1}\sqrt L$ and the limiting exponent by $z=1/2$, since $(2^q-1/2)\log L\to0$ uniformly. Normalizing by the total mass gives the limiting distribution with density proportional to $e^{uv}v^{z-1}$.

## Evidence and scope

Run `python3 verify.py` for direct gcd sums, exact integer and rational Abel identities, dyadic blocks, polynomial transfers and local Euler coefficients. `PillaiMoments.lean` proves the dyadic obstruction from the gcd definition for arbitrary natural $m,k$ and the finite Abel identity for all real weights. The asymptotic statements use the cited published analytic theorems and the arguments above. The previous official submission examined the catalogue specification. [Earlier audit](https://github.com/Okidoki9903/unsolved-science/pull/3096)
