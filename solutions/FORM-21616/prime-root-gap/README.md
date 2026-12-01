# The Smarandache–Russo prime-root bound fails at large orders

Felice Russo's 2001 paper, §3, p. 176, conjectures that for consecutive primes
$p<q$ and every integer $k\ge2$,
$$
 C_p(k)=q^{1/k}-p^{1/k}\ \le\ 2/k^{2a},
 \qquad 127^a-113^a=1,\quad a>0.
$$
The paper tested primes below $2^{25}$ and orders through 150. The stronger
denominator in this display identifies the named Smarandache–Russo conjecture.
The preceding third Smarandache conjecture has denominator $k$.
[Original paper, pp. 176–178](https://doi.org/10.5281/zenodo.9586)

**Theorem.** Every fixed pair of consecutive primes eventually violates Russo's
bound as $k$ increases. For the pair $(3,5)$ the first failing integer is
**25,920**, and it fails at every subsequent order. For every real $k\ge111$,
this pair uniquely maximizes $C_p(k)$ over all consecutive primes. Thus every
pair satisfies the bound at every integer $111\le k\le25,919$. Over the entire
domain the first failing integer is either 2 or 25,920. Choosing between these
possibilities amounts exactly to the still unproved uniform square-root bound
at $k=2$.

## Failure on each pair

The function $113^t((127/113)^t-1)$ increases strictly from zero to infinity
on $t\ge0$, so $a$ exists uniquely. The integer inequalities
$(1427/100)^{16}<113^9$ and $127^9<(1526/100)^{16}$ give
$127^{9/16}-113^{9/16}<0.99$ and hence $a>9/16$. For every fixed $p<q$,
$$
 k C_p(k)=\int_{\log p}^{\log q} e^{t/k}\,dt
   \ \longrightarrow\ \log(q/p)>0,
 \qquad 2k^{1-2a}\longrightarrow0.
$$
This already refutes the universal assertion, independently of any estimates
for prime gaps. There is also a short explicit counterexample. Since
$\log(5/3)\ge1-3/5$, at $k=2^{24}$ we have
$C_3(k)\ge (2/5)/k>2/2^{27}\ge 2/k^{2a}$. The accompanying Lean theorem
proves this inequality for every nonnegative $a$ satisfying the defining
equation. Le proved a bound for sufficiently large prime index at each **fixed**
integer $k>2$. That result allows the threshold in the index to depend on $k$.
[Maohua Le, “On Russo's conjecture about primes”](https://fs.unm.edu/SN/RussoConjPrimes.pdf)

## The largest gap for orders at least 111

Write $g=q-p$. Integrating in logarithmic coordinates and using concavity
of $x^{1/k}$, respectively, gives
$$
 k C_p(k)\le q^{1/k}\log(q/p),\qquad
 k C_p(k)\le p^{1/k}g/p.
$$
For $(3,5)$ the integral exceeds $\log(5/3)>1/2$, the last inequality following
from $\log(5/3)=2\operatorname{atanh}(1/4)$. Fix $k\ge111$. We show that
every other pair has $k C_p(k)<1/2$.

* For $p<25$, excluding $p=3$, inspection of the primes from 2 through 29
  gives $q/p\le11/7$. The atanh series gives
  $\log(11/7)\le 2(2/9)/(1-(2/9)^2)=36/77$.
  Since $29^{1/111}<26/25$, the first bound gives $kC_p(k)<1/2$.
* For $25\le p<396738$, Nagura gives $g/p<1/5$. Here
  $p<2^{111}$, so $kC_p(k)<2/5$.
  [Nagura, pp. 177–181](https://doi.org/10.3792/pja/1195570997)
* For $396738\le p\le e^{512}$, Dusart's Proposition 6.8 gives
  $g/p\le1/(25\log^2p)$. We have $\log p>12$ and
  $p^{1/k}\le e^{512/111}<243$. Thus $kC_p(k)<243/3600<1/2$.
  [Dusart, Proposition 6.8](https://arxiv.org/html/1002.0442)
* For $p\ge e^{512}$, put $B=25\cdot512^2$. The same estimate and Visser's
  explicit exponent $1-1/106$ give $g/p\le\min(B^{-1},p^{-1/106})$.
  To apply the closed-interval theorem to consecutive primes, take $x>p$
  and pass to $x\downarrow p$ in $q\le x+x^{1-1/106}$.
  The two terms in $p^{1/k}\min(B^{-1},p^{-1/106})$ cross at $p=B^{106}$.
  The minimum increases up to the crossing and decreases afterwards.
  Its maximum is $B^{106/k-1}\le B^{-5/111}<1/2$, since $B^5>2^{111}$.
  [Visser, v3](https://arxiv.org/abs/2508.18786v3)

## The crossing and all intermediate orders

Set $\epsilon=2a-1$ and $H_p(k)=k^{2a}C_p(k)/2$. For $(3,5)$,
$$
 H_3(k)=\tfrac12\int_{\log3}^{\log5} k^\epsilon e^{t/k}\,dt .
$$
Each integrand is strictly increasing for $k\ge111$ because
$\epsilon k>111/8>\log5$. Rational enclosures give
$$
 0.99999491 < H_3(25919)<0.99999492,\qquad
 1.00000009 < H_3(25920)<1.00000010 .
$$
This proves the sharp integer boundary on the entire tail and strict
inequality at both adjacent integers.

For any pair, write $s=1/k$. Its integrand $f(s)=s^{-\epsilon}e^{ts}$ has
$f''(s)=f(s)((t-\epsilon/s)^2+\epsilon/s^2)>0$. Thus $H_p(1/s)$ is
convex in $s$. Its maximum on $[1/25919,1/2]$ occurs at an endpoint.
The checker certifies $H_3(2)<1$, which also rules out all earlier failures
for $(3,5)$. For any pair the endpoint at 25,919 already satisfies the bound.
Consequently any failure at orders 3 through 25,918 forces a failure for the
same pair at order 2. This gives the two alternatives for the first global
failure without assuming a square-root prime-gap conjecture.

## Verification

Run `python3 check.py`. The checker uses rational arithmetic, the atanh series
for logarithms, the exponential Taylor series with a geometric remainder,
and outward rounding to multiples of $2^{-128}$. Evaluating
$127^t-113^t$ on either side of 1 brackets $a$ between
0.567148130201 and 0.567148130203. It then verifies both crossing intervals,
the square-root endpoint for $(3,5)$, the small primes and the constants in
the range estimates. The Lean file proves the larger explicit counterexample
directly. The sharp cutoff proof uses the cited prime-gap theorems.
