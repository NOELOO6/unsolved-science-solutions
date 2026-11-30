# Exact certificates for the high-dimensional rook-walk recurrences

For each dimension $d=4,5,\ldots,12$, the order-$d$ recurrence published by Kauers and Zeilberger annihilates the diagonal rook-walk sequence for **every** integer $n\ge0$. This answers Chen and Kauers's Problem 17 across its requested range. The recurrence coefficients are the original authors' guesses. The proof below reduces certification to identities in a $d$-component system of polynomial moments. The authors' nine coefficient files, their SHA-256 digests and a standard-library verifier are included. [Chen and Kauers, Problem 17](https://arxiv.org/abs/1609.03768) · [Kauers and Zeilberger](https://arxiv.org/abs/1011.4671) · [Original coefficient archive](https://www3.risc.jku.at/people/mkauers/walks/) · [Earlier three-dimensional proof](https://arxiv.org/abs/1105.4456)

## Reduction from rook paths to $d$ moments

A positive rook move advances one coordinate by any positive integer. Write $a_d(n)$ for the number of walks from $0$ to $(n,\ldots,n)$. With $z=\sum_i x_i/(1-x_i)$, the generating function for arbitrary sequences of moves is $1/(1-z)$. Let $\Lambda$ be the linear functional on rational polynomials in $t$ defined by $\Lambda(t^j)=j!$. Applying $\Lambda$ coefficientwise to $\exp(tz)$ gives $1/(1-z)$, since $z$ has zero constant term. Set

$$G(x,t)=\exp(tx/(1-x))=\sum_{n\ge0}p_n(t)x^n.$$

The product over the $d$ coordinates gives $a_d(n)=\Lambda(p_n^d)$. Explicitly $p_0=1$ and $p_n=\sum_{j=1}^n\binom{n-1}{j-1}t^j/j!$ for $n>0$. Factorials also give the polynomial integration-by-parts identity $\Lambda(F')=\Lambda(F)-F(0)$.

Fix $n\ge1$, set $u=p_n$ and $q=p_{n+1}-p_n$, and write $u_+,q_+$ for the same quantities at $n+1$. Then

$$q'=u,\qquad tu'=(1-t)u+(n+1)q,\qquad
u_+=u+q,\qquad (n+2)q_+=t(u+q)+nq.$$

Indeed $\partial_tG=xG/(1-x)$ gives the first identity. The equations $(1-x)^2\partial_xG=tG$ and $t\partial_tG=x(1-x)\partial_xG$ give $(n+1)p_{n+1}=(2n+t)p_n-(n-1)p_{n-1}$ and $tp_n'=np_n-(n-1)p_{n-1}$. Substituting gives the remaining identities.

Let $E_j=u^{d-j}q^j$ and $M_{s,j}=\Lambda(t^s E_j)$. Integration by parts on $q^d$ gives $M_{0,d}=d M_{0,d-1}$, because $q(0)=0$. Thus the initial state is $v(n)=(M_{0,0},\ldots,M_{0,d-1})^T$. Its first coordinate is $a_d(n)$. Integration by parts on $t^{s+1}E_j$ and the displayed differential identities give

$$(d-j+1)M_{s+1,j}-j M_{s+1,j-1}
=(s+1+d-j)M_{s,j}+(d-j)(n+1)M_{s,j+1}.$$

Terms with zero prefactors are omitted at the endpoints. Compute $j$ in increasing order. Each $M_{s,j}$ is now a linear form on $v(n)$ whose coefficients have degree at most $s$ in $n$ and rational constants as denominators. For an integer implementation take $L=(d+1)!$ and compute $L^sM_{s,j}$. The triangular solve for one additional level divides only by products of distinct integers from $1$ through $d+1$. Thus $L$ clears that entire level. The program asserts exact division at each entry.

## A degree bound that makes finitely many exact checks conclusive

Expanding $u_+^{d-j}q_+^j$ under $\Lambda$ gives, for $0\le j<d$,

$$(n+2)^jv_j(n+1)=\sum_{b=0}^j\binom jb n^b
\sum_{\ell=b}^d\binom{d-b}{\ell-b}M_{j-b,\ell}.$$

Each term has degree at most $b+(j-b)=j$ as a linear form on $v(n)$. These rows define an integer matrix $C(n)$, each entry of degree at most $d-1$, such that

$$D(n)v(n+1)=C(n)v(n),\qquad D(n)=[L(n+2)]^{d-1}.$$

In particular, this construction gives an order bound of $d$ for a scalar rational-coefficient recurrence in **every** dimension $d\ge1$. Indeed the $d+1$ successive first-coordinate linear forms belong to a $d$-dimensional vector space over $\mathbb Q(n)$. This bound suffices even when some forms are dependent earlier.

For the published operator, write $c_i(n)$ for the coefficient of the shift by $i$ and $g=\max_i \deg c_i$. Let $e=(1,0,\ldots,0)$. Transport $\sum_{i=0}^d c_i(n)a_d(n+i)$ back to the single state $v(n)$ and multiply by $\prod_{k=0}^{d-1}D(n+k)$. This gives a row of $d$ integer polynomials. The $i$th summand has $i$ numerator matrices and $d-i$ scalar denominators, each of degree at most $d-1$. Hence each row entry has degree at most

$$H=g+d(d-1).$$

For each $n=1,\ldots,H+1$ the checker initializes the row to $c_d(n)e$ and $P=1$. For $i=d-1,\ldots,0$, replace $P$ by $P D(n+i)$, then replace the row by $\mathrm{row}\,C(n+i)+P c_i(n)e$. Every entry of the resulting row is zero in exact integer arithmetic. A polynomial of degree at most $H$ with $H+1$ distinct roots vanishes identically. It follows that the recurrence holds on the actual moment states for every $n\ge1$, since $D(n)>0$. The separate evaluation at $n=0$ uses $\Lambda(p_i^d)$ directly and does not use the $q(0)=0$ relation.

| Dimension and order | Largest coefficient degree $g$ | Distinct integer nodes for each row entry |
| ---: | ---: | ---: |
| 4 | 9 | 22 |
| 5 | 18 | 39 |
| 6 | 31 | 62 |
| 7 | 50 | 93 |
| 8 | 75 | 132 |
| 9 | 108 | 181 |
| 10 | 149 | 240 |
| 11 | 200 | 311 |
| 12 | 261 | 394 |

All nine boundary equations also pass. For a small independent check, the first five counts in dimension four are $1,24,6384,2306904,964948464$. Direct recursion over legal moves and explicit polynomial moments agree with 12 separately evaluated transfer matrices. [All nine original-source certificates](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46434431213)

## Reproduction

Run `python3 verify.py 4 5 6 7 8 9 10 11 12` for the complete offline proof, or `python3 verify.py 4` for the smallest instance. The archive `operators.zip` contains the authors' nine unmodified Mathematica coefficient files. The verifier checks the individual digests, reads only the polynomial grammar, and uses arbitrary-precision integers. Pass `--primary` to retrieve the same inputs from the authors' archive, or `--data-dir DIR` to use unpacked copies. Run `python3 -B sanity.py` for the independent small-board check.

`Moments.lean` verifies factorial integration by parts and the theorem turning a bounded-degree polynomial-row certificate into an identically zero scalar residual. The moment transfer and degree bound are derived above. The Python verifier evaluates the nine original coefficient systems exactly.

[Full offline verification](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46435038627) · [Lean compiler and axiom audit](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46434728747)
