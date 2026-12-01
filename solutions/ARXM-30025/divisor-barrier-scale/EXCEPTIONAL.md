# A sparse set for the remaining uniform question

Fix $B\ge0$ and $0<b<\log 2/(1+\log 2)$. Put $L=\log X$, $\ell=\log L$ and $J=\lfloor L^b\rfloor$. For $n\in[X,2X]$ use the preliminary test
$$ \tau(n-j)\le B+j\qquad(1\le j\le J).\tag{4} $$
There are at most $O_{b,B}(X\exp(-c_b J\ell))$ integers passing this test for large $X$, with $c_b>0$. Every integer failing (4) already has an explicit witness to $H_1(n)>B$.

## Proof of sparsity

Choose an even integer $D$ with $100J\ell\le D\le100J\ell+2$ and let $z=X^{1/(4D)}$. For each prime $J<p\le z$ let $I_p(n)$ indicate that $p$ divides some $n-j$, $1\le j\le J$. It divides at most one, since $p>J$. Put $Y=\sum_p I_p(n)$ and
$$ \mu=J\sum_{J<p\le z}1/p=(1-b+o(1))J\ell $$
by Mertens' estimate. If (4) holds, then $2^{\omega(n-j)}\le\tau(n-j)\le B+J$, giving $Y\le J\log(B+J)/\log 2=(b/\log2+o(1))J\ell$. The hypothesized range of $b$ ensures this is at most $(1-\delta)\mu$ for some fixed $\delta>0$.

For a fixed $0<s<1$, put $t=1-e^{-s}$. The even Bonferroni truncation gives the upper bound
$$ e^{-sY}=\prod_p(1-tI_p)
 \le\sum_{r=0}^{D}(-t)^r\sum_{|S|=r}\prod_{p\in S} I_p. $$
This follows also by independently retaining each hit with probability $t$ and applying ordinary inclusion–exclusion to the probability of retaining none. For $q=\prod_{p\in S}p$, CRT gives exactly $J^{|S|}$ residue classes modulo $q$. Averaging over a uniform integer in $[X,2X]$ gives $J^r/q+O(J^r/X)$. Since $q\le z^D=X^{1/4}$, there are at most $X^{1/4}$ different nonempty products in the truncation. The total averaging error is $O(X^{-3/4}J^D)=X^{-3/4+o(1)}$, because $b<1$. This error is negligible compared with $\exp(-2\mu)$.

The main truncated sum differs from the full product $\prod_p(1-tJ/p)$ by at most $\sum_{r>D}(t\mu)^r/r!\le e^{-2\mu}$ for large $X$, using $D\ge100J\ell$ and $r!\ge(r/e)^r$. The full product is at most $e^{-t\mu}$. Markov's inequality now bounds $\Pr(Y\le(1-\delta)\mu)$ by $O(\exp([s(1-\delta)-(1-e^{-s})]\mu))$. Choose $s$ small enough to make the coefficient negative. This proves the claimed bound.

In fact the same argument works for a growing cutoff $B\le L^e$ whenever $\max(b,e)<(1-b)\log2$. For the original all-integer statement it suffices to take fixed integer $B$. It is equivalent to the following sparse test: for every such $B$ and all sufficiently large dyadic $X$, each integer passing (4) has a witness with
$$ J<j\le\lceil2\sqrt{2X}\rceil,\qquad \tau(n-j)>B+j,\qquad j<n. $$
The upper cutoff follows by pairing divisors to get $\tau(m)\le2\sqrt m$. Thus both the candidate-set bound and every remaining finite witness bound are explicit. Proving every sparse survivor has a witness remains the unresolved step.

## Small powers on exceptional subsequences

Lau's backward estimate gives infinitely many $N$ and an absolute $C$ for which $\Omega(N-k)\le C\log k$ for all $2\le k<N$ (use the corresponding backward theorem of v2). Set $n=N-1$. For every $1\le j<n$, putting $k=j+1$ gives $\tau(n-j)^a\le2^{a\Omega(n-j)}\le(j+1)^{aC\log 2}$. Whenever $aC\log2\le1$, we obtain $H_a(n)\le1$ on this infinite sequence. Also $\omega(n-j)\le C\log(j+1)\le Cj\log2$, giving the published positive answer to the small-multiple prime-factor barrier question with the fixed shift fully accounted for. The density-one divergence in the main theorem holds for each of these same exponents $a>0$. [Lau, v2 Theorem 1.3](https://arxiv.org/html/2604.15042v2)
