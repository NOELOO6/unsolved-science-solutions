# The best coefficient at each polynomial degree

For each integer $n\ge2$ let $\alpha_n$ be the least endpoint coefficient that upper-bounds the uniform integral for **every convex polynomial of degree at most $n$**. Put $k=\lfloor(n-2)/2\rfloor$. Then $4\alpha_n$ is the largest of the top generalized eigenvalues of the following rational matrix pencils.

Normalize the interval and let $t$ be the absolute distance to the midpoint, divided by the half-length. The symmetrized curvature equals $h(t^2)$ for a polynomial $h$ of degree at most $k$, nonnegative on $[0,1]$. Conversely every such $h$ integrates twice to an even convex polynomial of the required degree in the centered coordinate. By the curvature identity in the [main proof](README.md),
$$ 4\alpha_n=\max_{0\ne h\ge0}
  \frac{\int_0^1(1-t)^2h(t^2)\,dt}{\int_0^1(1-t)h(t^2)\,dt}. $$

For a weight $w$ in the table and $0\le i,j\le l$, set
$$ A_{ij}=\int_0^1(1-t)^2t^{2(i+j)}w(t^2)\,dt,\qquad
 B_{ij}=\int_0^1(1-t)t^{2(i+j)}w(t^2)\,dt. $$

| Degree of $h$ | Pairs $(w(u),l)$ |
| --- | --- |
| $k=2q$ | $(1,q)$ and $(u(1-u),q-1)$ |
| $k=2q+1$ | $(u,q)$ and $(1-u,q)$ |

Omit a pair with $l<0$. The classical Markov–Lukács interval factorization expresses $h$ as a sum of the corresponding $w(u)p(u)^2$, each $p$ of degree at most $l$. For completeness, this representation also follows by substituting $u=z^2/(1+z^2)$: the even polynomial $(1+z^2)^k h(z^2/(1+z^2))$ is nonnegative on the real line. Factoring its real roots of even multiplicity and taking one from each conjugate pair expresses it as a sum of real polynomial squares of degree at most $k$ inside each square. Averaging at $z$ and $-z$ separately squares the even and odd parts. Substituting $z^2=u/(1-u)$ back gives precisely the two types in the table, with the indicated degree bounds. These sums of squares suffice for the ratio formula.

A ratio over a sum is a weighted average over its terms. For each single term the extremum is the top eigenvalue of $A v=\lambda B v$, as $B$ is positive definite. The entries are rational since $\int_0^1t^{2j}(1-t)^a\,dt=a!/[(2j+1)\cdots(2j+a+1)]$. This also constructs an extremizing polynomial by integrating $w(t^2)p(t^2)^2$ twice. For example $\alpha_2=\alpha_3=1/6$ and $\alpha_4=\alpha_5=9/50$, attained in the latter case with curvature $1-t^2$.

## How fast the polynomial constants approach the smooth constant

There are absolute constants $c,C>0$ such that
$$ c/n\le 1/4-\alpha_n\le C/n\qquad(n\ge2). $$
Indeed $1-4\alpha_n$ is the least mean of $t$ under densities proportional to $(1-t)h(t^2)$. Write $Z$ for their normalizing integral. The nonnegative trigonometric polynomial
$$ Q(\theta)=\sin^4\theta\, h(\cos^2\theta) $$
has degree at most $2k+4$. Its mean is $\frac2\pi\int_0^1(1-t^2)^{3/2}h(t^2)\,dt\le C_0 Z$, since $(1-t^2)^{3/2}\le 2^{3/2}(1-t)$. Each Fourier coefficient of a nonnegative function is bounded in absolute value by its mean. Summing the at most $4k+9$ coefficients bounds $Q$ by $C_1 n Z$. For $0\le t\le1/2$ the factor $(1-t^2)^2$ is bounded below, giving $h(t^2)\le C_2 n Z$. Consequently the probability of $t\le c_0/n$ is at most $1/2$ for a sufficiently small absolute $c_0$, proving the lower bound on the mean.

For the other direction choose an odd integer $K=2j+1$, with $4j\le k$ and $K$ comparable to $n$ for large $n$. Take
$$ h(t^2)=\left(\frac{\sin(K\arcsin t)}{Kt}\right)^4 $$
with its continuous value at zero. The odd-angle sine polynomial divided by $t$ is a polynomial of degree $j$ in $t^2$. The fourth power is nonnegative and has degree $4j$. On $0\le t\le1/(4K)$ its value is bounded below by an absolute positive constant: use $t\le\arcsin t\le2t$ there and $\sin x\ge x/2$ for $0\le x\le1/2$. This gives $Z\ge c_1/K$. On the whole interval it is bounded by $\min(1,(Kt)^{-4})$, using $|\sin(K\theta)|\le K|\sin\theta|$. Hence its unnormalized first moment is at most $\int_0^1t\min(1,(Kt)^{-4})\,dt\le1/K^2$. Dividing proves the claimed upper bound. The finitely many small degrees are covered by enlarging the absolute constants.
