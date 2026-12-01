# Exact certification of equal or unequal graph energy

For any two finite simple graphs a rational separating cut and two polynomials with integer coefficients suffice to decide which energy is larger, including exact equality. All constructions are finite. The largest intermediate degree can be exponential in the order after cancellation, so shared spectral factors can substantially reduce the work. Gutman asks for a general method to turn a numerical indication of equality into a proof. This algorithm specializes exact real algebraic arithmetic to that question. [Gutman's problem](https://doi.org/10.22052/ijmc.2015.10844)

Let $P,Q$ be the adjacency characteristic polynomials, with real roots by symmetry. Cancel their monic gcd, writing $p=P/\gcd(P,Q)$ and $q=Q/\gcd(P,Q)$. After cancellation the sums of roots of $p,q$ agree because both original adjacency matrices have trace zero. Thus comparing energies reduces to comparing the sums of the strictly positive roots, counted with multiplicity. Indeed $\sum_i|\lambda_i|=2\sum_{\lambda_i>0}\lambda_i-\sum_i\lambda_i$.

For a real-rooted monic polynomial $p$ of degree $d$ with roots $\lambda_1,\ldots,\lambda_d$, let $k$ count its strictly positive roots. Descartes' rule gives exactly $k$ sign changes in its coefficient list. To see exactness, remove zero roots and apply the rule to both $p(x)$ and $p(-x)$. The two variation counts sum to at most the remaining degree (each gap of length $j$ contributes at most $j$) and the two real root counts sum to that degree. The same test on $p(x+t)$ counts roots strictly larger than rational $t$.

Form the monic integer polynomial
$$S_k(p)(x)=\prod_{I\subseteq[d],\ |I|=k}\left(x-\sum_{i\in I}\lambda_i\right).$$
Integrality follows from symmetric polynomials in the roots. All its roots are real and its largest root is the sum we need. For $k=0$ the polynomial is $x$. To compute it without splitting fields let $s_l=\sum_i\lambda_i^l$ with $s_0=d$, and $h_{r,m}=\sum_{|I|=r}(\sum_{i\in I}\lambda_i)^m$. Start with $h_{0,0}=1$, $h_{0,m}=0$ for $m>0$. Newton's identities for the elementary symmetric polynomials of $e^{t\lambda_i}$, followed by $m$ derivatives at zero, give
$$r h_{r,m}=\sum_{j=1}^r(-1)^{j-1}\sum_{l=0}^m\binom ml j^l s_l h_{r-j,m-l}.$$
Compute $s_l$ from $p$ by Newton's identities, then use the displayed recurrence to $m=\binom dk$. The $h_{k,m}$ are precisely the power sums for $S_k(p)$, whose coefficients follow by Newton's identities again.

Let $L,R$ be the subset-sum polynomials for the two residual spectra and let $U$ be the square-free part of $LR$. Bisect in a Cauchy root bound to find a rational $a$ for which $U$ has exactly one root strictly above $a$. Such a cut exists because the largest distinct root is separated from all lower distinct roots, including when there is only one. At each midpoint replace the lower endpoint if at least one root lies strictly above it, and replace the upper endpoint otherwise. The positive-root counts of $L(x+a)$ and $R(x+a)$ are then both nonzero precisely in the case of equal energy. Otherwise the side with nonzero count has larger energy. The certificate consists of the common factor, $L,R$, the cut and those two counts; a reviewer can recompute the coefficient and square-free operations. No tolerance enters the conclusion.

## Seven-vertex census

Stanković, Milošević and Stevanović report 21 energy classes containing noncospectral connected graphs on seven vertices, using high-precision computations. Applied to Brendan McKay's 853 connected isomorphism classes, the exact algorithm gives the following counts. [Original census and Table 2](https://draganstevanovic.wordpress.com/wp-content/uploads/2012/09/equismall.pdf) · [McKay's input data](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)

| Class size | Classes counted by number of graphs | Classes counted by number of distinct spectra |
| --- | ---: | ---: |
| 2 | 16 | 18 |
| 3 | 4 | 2 |
| 6 | 1 | 1 |

The 853 graphs have 821 distinct characteristic polynomials. Group those first. For each polynomial, enclose each positive root in a dyadic interval of width $2^{-18}$ by exact sign-variation counts, then add interval endpoints. Only overlapping sum intervals can represent equal energies. Comparing the polynomials in every overlapping cluster takes 33 exact comparisons and proves that all remaining classes are separated. Two of the four graph triples have exactly two distinct spectra.

Run `python3 -B census.py graph7c.g6` on [the 5,118-byte dataset](https://users.cecs.anu.edu.au/~bdm/data/graph7c.g6). Add `--members` for the graph6 strings grouped by spectrum and energy. The script checks the SHA-256 digest of the input. For the 107-vertex trees the common characteristic factor has degree 101, and the degree-six residuals both have three positive roots. The algorithm finds that the rational cut $16527/4096$ leaves exactly one subset sum above it on each side and one distinct root above it in their union.
