# Which vertical chains satisfy the alternating bound?

Let $Q$ be the vertical-coordinate chain on $\mathbb Z$. From $j$ it steps to each neighbor with probability $p_j$ and holds with probability $1-2p_j$. Write $v_n=Q^n(0,0)$. Under the sole growth condition $\sum_{|j|\le r}\mu_j=O(1+r)$, the bound in Csáki–Földes Theorem 15(iii) is equivalent to existence of a single holding layer $p_{j_*}<1/2$. In particular this decides Questions 4 and 5 under the other assumptions in Theorem 15. [Source, Questions 4–5](https://doi.org/10.3390/e26121082)

Use the spectral probability measure $\nu$ of the self-adjoint contraction $Q$ at the normalized origin vector in $\ell^2(\mu)$. Thus $v_n=\int_{[-1,1]}x^n\,d\nu(x)$. The measure near $-1$ controls the positive part of the alternating sum. Put

$$
B(s)=\int\frac{d\nu(x)}{1+x+s},\qquad s>0.
$$

Conjugating $I+Q+sI$ by multiplication by $(-1)^j$, then multiplying the $j$th row by $\mu_j$, gives the matrix $D+4h+s\mu$ with off-diagonal entries $-1$. Consequently $B(s)=\mu_0 g(4h+s\mu)$. The equality follows in finite killed intervals and passes to infinite volume by strong resolvent convergence: the compressed transition operators extended by zero remain contractions and converge strongly to $Q$ on finitely supported vectors, hence everywhere. Polynomial approximation of $x\mapsto(1+s+x)^{-1}$ gives the asserted convergence.

If $h_{j_*}>0$, the path to $j_*$ gives $1\le2 f(j_*)^2+2|j_*|E$ for unit-voltage profiles. Thus $B(s)$ is bounded uniformly as $s\downarrow0$. As in [the return proof](RETURNS.md), the normalized minimizer is bounded by $\exp(-c\sqrt s\,|j|)$ for $0<s\le1$, and the assumed linear mass growth gives $\sum\mu_j f(j)^2=O(s^{-1/2})$. The finite inverse derivative formula and the uniform bound on the diagonal therefore give $B(t)-B(s)\le C(\sqrt s-\sqrt t)$ for $0<t<s\le1$, after enlarging the strip. Taking $t\downarrow0$ yields $B(0)-B(s)=O(\sqrt s)$. In particular $\nu$ has no atom at $-1$.

Write $y=1+x$. The identity
$B(0)-B(s)=\int s/[y(y+s)]\,d\nu$ implies
$\int_{0<y\le s}y^{-1}\,d\nu\le C\sqrt{s}$. For $0\le n\le N$, summing the geometric series shows the nonnegative contribution from $x<0$ to $\sum_{m=n}^N(v_{2m+2}-v_{2m+1})$ is at most

$$
\int_{-1}^0\frac{|x|^{2n+1}}{1+x}\,d\nu(x)\le
\int_{0<y\le1}\frac{e^{-(2n+1)y}}{y}\,d\nu(x)=O((1+n)^{-1/2}).
$$

For the last estimate, split at $1/(2n+1)$ and group the remaining $y$ into dyadic intervals from $2^j/(2n+1)$ to $2^{j+1}/(2n+1)$. Their bounds sum because $\sum e^{-2^j}2^{j/2}<\infty$. The portion with $x\ge0$ is nonpositive term by term. Taking the supremum over $N\ge n$ proves precisely (iii).

If every layer has zero holding then $Q$ is ordinary simple random walk on $\mathbb Z$. All odd returns vanish, and $v_{2m}=\binom{2m}{m}/4^m\asymp m^{-1/2}$ has divergent sum. The supremum over $N$ is infinite for each fixed $n\ge1$. This gives the converse.
