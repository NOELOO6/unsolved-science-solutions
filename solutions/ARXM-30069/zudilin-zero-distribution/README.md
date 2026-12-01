# Real zeros and their limiting locations for Zudilin's multiple-zeta polynomials

Write $x=t^3$ and $B_n^\alpha(x)$ for the polynomial of §4 of Zudilin's 2015 paper. For **every real parameter** $\alpha$, every zero of every nonzero $B_n^\alpha$ is real and nonpositive. If $\alpha\notin\{0,-1,-2,\ldots\}$ the zeros are simple, strictly negative, and strictly interlace between successive degrees in the sequence. For $\alpha>0$ the $j$-th zero counting from the right increases strictly to $-(\alpha+j-1)^3$ as $n\to\infty$. These statements prove and quantify the observation about the $B$ family in the OPSFA13 report. [Zudilin, §4, equations (9) and Lemmas 3–4](https://arxiv.org/html/1504.07696v1#S4) · [OPSFA13, §7](https://arxiv.org/html/1607.06196v2#S7).

## The sign needed for interlacing

Set $P_n=(n!)^2 B_n^\alpha$. The source's recurrence becomes

$$P_{n+2}=q_n P_{n+1}+(n+1)(x-(n+\alpha)^3)P_n, \qquad q_n=2n^2+3n(\alpha+1)+\alpha^2+3\alpha+1.$$

We have $P_0=1$, $P_1=\alpha^2$, and $P_n(0)=(\alpha)_n^2$ by (9). At a negative root of $P_{n+1}$ we need $x<(n+\alpha)^3$. For $n+\alpha\ge0$ this is immediate. Otherwise put $n+\alpha\le t<0$. In term $k$ of (9) for $B_{n+1}$ the two *real* rising factorials have the same length $n+1-k$. Every factor in both is nonpositive, since their largest possible factors are at most $\alpha+t+n$ and $\alpha-t+n$, respectively. Their product is nonnegative. The other two rising factorials are complex conjugates. The term $k=n+1$ is strictly positive because $t$ is real and nonzero and $\omega$ is non-real. Thus the whole polynomial is positive throughout $(n+\alpha)^3\le x<0$. This argument supplies the sign even when the recurrence coefficients change sign at negative parameters.

## Counting every root

For $k\ge0$ put $E_k=(2k-1)!!$, including $E_0=1$. The coefficients at degrees $k$ of $P_{2k}$ and $P_{2k+1}$ respectively are

$$E_k,\qquad (2k+1)E_k\left((\alpha+k)^2+\frac{k(3k+2)}5\right).$$

Higher coefficients vanish by induction on the recurrence. The even leading coefficient multiplies by $2k-1$ in going from $2k-2$ to $2k$. For the odd coefficient $O_k$ the recurrence gives $O_k=(\alpha^2+6k\alpha+8k^2-2k)E_k+2k O_{k-1}$. Substitution gives the stated formula, with $O_0=\alpha^2$. Both are strictly positive except for the identically zero $P_1$ at $\alpha=0$.

First take $\alpha$ outside the nonpositive integers. Every constant term is positive. $P_2=x+\alpha^2(\alpha+1)^2$ starts the induction. Suppose the roots of $P_n,P_{n+1}$ strictly alternate with the rightmost root belonging to $P_{n+1}$ (constant polynomials have an empty list). At each root of $P_{n+1}$ the sign of $P_{n+2}$ is the opposite of that of $P_n$ by the sign lemma. There is therefore a new root in each gap and another strictly between the last root and zero. When $\deg P_{n+2}=\deg P_{n+1}+1$, the two previous degrees were equal. At the leftmost root of $P_{n+1}$ exactly $\deg P_n-1$ roots of $P_n$ lie to its right. Hence the sign of $P_{n+2}$ there is $(-1)^{\deg P_n}$, opposite to its sign at minus infinity. This gives the extra root on the left. When the degree stays constant all roots were already counted. The degree bound makes all these roots simple. This proves strict interlacing and moves every fixed rightmost rank strictly to the right.

At a nonpositive integer take a sequence of nonintegral parameters tending to it. Coefficients converge and the leading coefficient stays positive for $n\ge2$. Each specialized root therefore belongs to $(-\infty,0]$, by continuity of roots. In particular zero occurs exactly when $(\alpha)_n=0$, subject to the excluded zero polynomial. This explains the closed endpoint in the original conjecture.

## Limit for every positive parameter

For $\alpha>0$ the polynomials $H_n(x)=B_n^\alpha(x)/B_n^\alpha(0)$ converge locally uniformly on the complex plane to

$$H(x)=\prod_{j=0}^\infty\left(1+\frac{x}{(\alpha+j)^3}\right).$$

To see this first take real $t>1+\alpha$ with $\alpha-t$ not an integer. In the terminating ${}_3F_2(1)$ expression in the proof of Lemma 4 of the source, dividing by the constant term gives prefactor $(\alpha+t)_n(\alpha-t)_n/(\alpha)_n^2$. In its $k$-th summand the $n$-dependent ratio is

$$\frac{(-n)_k}{(1-\alpha-n-t)_k}=\prod_{i=0}^{k-1}\frac{n-i}{n+\alpha+t-1-i}.$$

For $k\le n$ it lies in $[0,1]$ and tends to 1 at each fixed $k$. Extend the summand by zero for $k>n$. The remaining Gauss series has excess $\alpha>0$ and converges absolutely. By dominated convergence, the gamma-ratio asymptotic for the prefactor and Gauss's summation, the limit is

$$\frac{\Gamma(\alpha)^2}{\Gamma(\alpha+t)\Gamma(\alpha-t)}\frac{\Gamma(\alpha-t)\Gamma(\alpha)}{\Gamma(\alpha+\omega t)\Gamma(\alpha+\omega^2t)}=H(t^3).$$

The last equality follows from the Euler product for the gamma function and $1+\omega+\omega^2=0$. The infinite product defines an entire function of $x$. All coefficients of $H_n$ are nonnegative by the zero theorem and $H_n(0)=1$. On any complex disk take a larger admissible positive $R=t^3$. Then $|H_n(x)|\le H_n(R)$ there and the right side is bounded by the convergence just proved. Normality and the identity theorem give local uniform convergence of the full sequence. Each zero of the product is simple, and the zero-free compact intervals between successive zeros remain zero-free away from arbitrarily small neighborhoods of them. Rouché's theorem on disjoint circles and $H_n(0)=1$ now give convergence in each fixed rightmost rank. The strict monotonicity follows from interlacing. At $\alpha=1$ the product recovers the limit in Zudilin's §4.

`ZeroSigns.lean` verifies the sign reversal at a recurrence root, the coefficient induction and the scalar inequalities in the Pochhammer positivity argument. `check.py` independently counts negative roots by exact rational Sturm division and compares cubic-limit brackets against exact signs. This contribution is about $B_n^\alpha$. The separate alternating families $A_n,\widetilde A_n$ and the report's hypergeometric question for them remain open here. The earlier catalogue solution [#661](https://github.com/Okidoki9903/unsolved-science/pull/661) treats Chihara's question in §2.
