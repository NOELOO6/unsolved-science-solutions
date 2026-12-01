# The typical scale of the Erdős divisor-barrier excess

For $a>0$ define
$$ H_a(n)=\max_{1\le m<n}\{m+\tau(m)^a-n\}, $$
where $\tau$ counts positive divisors. Erdős's second question in the catalogue is whether $H_1(n)\to\infty$ at **every** integer. We determine its size for almost all integers, locate the maximizing witnesses and reduce the remaining pointwise question to a quantitatively sparse set. The all-integer limit remains open. The earlier catalogue audit explains the uniformity gap in the 1986 argument, and Lau's theorem answers the separately listed question about a small multiple of the prime-factor count. [Erdős, p. 74](https://www.renyi.hu/~p_erdos/1979-23.pdf) · [Catalogue source](https://arxiv.org/abs/0705.1381) · [Lau](https://arxiv.org/abs/2604.15042) · [Earlier audit](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30025/unbowedgod-spec-audit-erdos-limits.json)

## Scale and location

Set $\lambda=2^a$. There is a unique $v>\lambda$ satisfying
$$ v\log(v/\lambda)-v+1=0. $$
The left side is negative at $v=\lambda$, increases strictly thereafter, and tends to infinity. Put $\theta=\log v/\log\lambda>1$, $\gamma=v\log\lambda$, $\eta=1/[2(\theta-1)]$. For $X\to\infty$ write $L=\log X$, $\ell=\log L$ and
$$ S_X=L^\gamma\ell^{-\eta}. $$
For uniform integer $n\in[X,2X]$ and **every** $w(X)\to\infty$,
$$ \Pr\{S_X/w(X)\le H_a(n)\le w(X) S_X\}\longrightarrow1. $$
The same assertion holds simultaneously for the offsets $n-m$ of **all** maximizers. In particular $\log H_1(n)=\gamma\log\log X-\eta\log\log\log X+O_{\mathbb P}(1)$. For $a=1$ the coefficients are approximately $2.98820630$ and $0.45124475$. The result uses Goudout's local law for the number of distinct prime factors. [Goudout, Theorem 1 and §5.1](https://arxiv.org/pdf/1607.08666)

### A tail estimate with its local prefactor

Write $\omega(s)$ for the number of distinct prime factors of $s$. For fixed $v>1$ and $z$ sufficiently large,
$$ \sup_{j\ge0}v^j\#\{s\le z:\omega(s)=j\}
       \ll_v z(\log z)^{v-1}/\sqrt{\log\log z}.\tag{1} $$
Here are details about uniformity. On each compact positive range of $j/\ell_z$, $\ell_z=\log\log z$, the Sathe–Selberg estimate for $\omega$ bounds the count by $C(z/\log z)\ell_z^{j-1}/(j-1)!$. Stirling's bound for the maximal Poisson point mass gives (1). For $j\ge2v\ell_z$ apply the elementary estimate $\sum_{s\le z}b^{\omega(s)}\ll_b z(\log(2z))^{b-1}$ with $b=2v$. Relative to $z(\log z)^{v-1}$ this saves $\exp((v-2v\log2)\ell_z)$. For $j\le v\ell_z/2$ use $b=(1+v)/2$; then $b-v+(v/2)\log(v/b)<0$. The elementary estimate for $b>1$ follows by expanding over squarefree divisors and bounding the reciprocal divisor sum by $\prod_{p\le z}(1+(b-1)/p)$, using Mertens' estimate. The local Sathe–Selberg estimate used here is also recalled by Goudout.

For $i=0,1$, summing the geometric series in $(\lambda^i/v)^j$ for $\lambda^j\ge Z$ gives
$$ \sum_{\substack{s\le z\\\lambda^{\omega(s)}\ge Z}}\lambda^{i\omega(s)}
   \ll_{a,v} z(\log z)^{v-1}(\log\log z)^{-1/2} Z^{i-\theta}.\tag{2} $$
This also holds for $Z<1$. Every integer $m=qs$ has a unique decomposition into its powerful part $q$ (each prime exponent at least two) and coprime squarefree part $s$. Thus $\tau(m)^a=\tau(q)^a\lambda^{\omega(s)}$. For $q\le\sqrt X$, apply (2) to $z=2X/q$, $Z=Y/\tau(q)^a$, dropping the coprimality and squarefreeness conditions in an upper bound. The sum over $q$ costs at most $\sum_{q\text{ powerful}}\tau(q)^{a\theta}/q<\infty$. For $q>\sqrt X$ use the elementary $v^{\omega}$ bound without the square-root saving and the same threshold bound. The sum over such $q$ is $O_a(X^{-1/8})$ since $\sum_{q\text{ powerful}}\tau(q)^{a\theta}/q^{3/4}<\infty$ by its Euler product. Consequently, for $Y\ge1$,
$$ \frac1X\sum_{\substack{m\le2X\\\tau(m)^a\ge Y}}\tau(m)^{ai}
 \ll_a \frac{L^{v-1}}{\sqrt\ell}Y^{i-\theta},\qquad i=0,1.\tag{3} $$

### Upper bound by covering; lower bound from almost all short intervals

A given $m$ can give $H_a(n)\ge Y$ for at most $\tau(m)^a$ integers $n$, and then $\tau(m)^a\ge Y$. Equation (3) with $i=1$ gives $\Pr(H_a(n)\ge u S_X)\ll_a u^{1-\theta}$ for $uS_X\ge1$. The cancellation uses $v-1=(\theta-1)\gamma$ and $\eta(\theta-1)=1/2$.

For the other direction it suffices to truncate $w$ above by $\log\ell$ and take $Y=S_X/w$, $h=\lfloor Y\rfloor$, $k=\lceil\log_\lambda(3Y)\rceil$. Then
$$ k=v\ell-(\eta\log\ell+\log w)/\log\lambda+O(1). $$
Let $I(s)=s\log s-s+1$. The Sathe–Selberg density $\delta_k(X)$ in Goudout's theorem is comparable here to $\ell^{-1/2}\exp[-\ell I(k/\ell)]$. We have $I(v)=\gamma$ and $I'(v)=\log v$. Taylor expansion gives
$$ h\delta_k(X)\asymp w^{\theta-1}\ell^{\eta(\theta-1)-1/2}=w^{\theta-1}\to\infty, $$
where rounding costs a bounded factor and the quadratic remainder is $O((\log\ell)^2/\ell)$. Goudout's Theorem 1 now gives some $m\in[n-h,n-1]$ with $\omega(m)=k$ for all but $o(X)$ choices of $n$. The integer endpoint shift loses only $O(h)$ boundary indices, and interval counts with integral $h$ are constant between integer endpoints. For such $m$, $\tau(m)^a\ge\lambda^k\ge3Y$, giving $H_a(n)\ge Y$.

To locate the offsets, choose any small $c>0$ on the event $H_a(n)\ge cS_X$. A witness within $bS_X$ positions of $n$ must have $\tau(m)^a\ge cS_X$. By (3) with $i=0$ the proportion of indices with such a witness is $O_a((b+1/S_X)c^{-\theta})$. For an offset above $BS_X$, the jump must itself exceed $BS_X$, and (3) with $i=1$ bounds its coverage by $O_a(B^{1-\theta})$. The proven arbitrary-$w$ lower bound makes $S_X/H_a$ tight: failure of tightness would yield a sequence of diverging $w$ and a subsequence with a fixed positive failure probability. Choose $c$ small, then $b$ small and $B$ large to prove the simultaneous assertion.

The [exceptional-set reduction](EXCEPTIONAL.md) gives an explicit preliminary test for a bounded excess with a stretched-exponential sparsity estimate. It also explains why typical divergence coexists with bounded subsequences for sufficiently small positive powers of the divisor function.

Erdős and Hall determined the mean of short-window maxima of the divisor function for a different range of window lengths. Here the subtraction of the offset selects its own typical window, and the theorem concerns probabilities and the locations of all maximizing witnesses. [Erdős and Hall, Theorem 1](https://www.renyi.hu/~p_erdos/1980-46.pdf)

[DivisorBarrier.lean](DivisorBarrier.lean) formalizes the finite-witness reduction, interval geometry and saddle identities. The analytic estimates and their use of Goudout's theorem are proved above. Run [check.py](check.py) with Python 3 to reproduce independent exact checks of the finite reduction, powerful-part factorization and truncated sieve.
