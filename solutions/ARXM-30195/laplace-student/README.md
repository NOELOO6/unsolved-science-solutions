# Five frequencies identify the Laplace and Student coefficients in unlinked regression

Balabdaoui, Slawski and Steffani conjecture in §4.5, third example, that independent unit-variance Laplace and Student-$t_5$ predictors identify the two regression coefficients up to separate signs. This holds for **every** coefficient pair, including zero coordinates. Five positive, equally spaced characteristic-function values suffice. There is also an exact answer for any known finite numbers of independent predictors of these two types. The earlier registry filing disproved the general §5 conjecture and included a tail-and-variance proof of this §4.5 example. This independent verification strengthens the §4.5 result to a finite observation bound and multiple predictors. [Source, §4.5 and §5](https://arxiv.org/html/2507.14986v1) · [Prior filing and tail proof](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30195/artifacts/aghilliotti-two-predictor-unlinked/laplace-student.txt)

## The conjecture and an explicit inverse

Let $L$ be Laplace with scale $1/\sqrt2$, let $T$ be Student with five degrees of freedom scaled by $\sqrt{3/5}$, and take them independent. For $Y=aL+bT$, $p=\sqrt3|b|$ and $v=a^2/2$, its characteristic function on $t\ge0$ is

$$\phi(t)=\frac{e^{-pt}(1+pt+p^2t^2/3)}{1+vt^2}.$$

The Laplace factor follows by integrating its two exponential half-densities. The Student factor is the degree-two Bessel-polynomial characteristic function of the odd-degree Student law. It also follows by twice differentiating the Fourier transform $\int_{\mathbb R} e^{itx}/(x^2+s^2)\,dx=\pi e^{-s|t|}/s$ in $s^2$ and normalizing at zero. [Berg and Vignat, Student characteristic functions](https://arxiv.org/abs/math/0506458)

The right Taylor coefficient of $t^5$ is $-p^5/45$. Indeed $e^{-x}(1+x+x^2/3)=1-x^2/6+x^4/24-x^5/45+O(x^6)$, and the reciprocal Laplace factor is even. Thus equality of response laws gives $|b|$ by taking a nonnegative fifth root. Since $\operatorname{Var}(Y)=a^2+b^2$, it gives $|a|$ as well. Conversely changing either sign preserves the distribution by independence and symmetry. The fifth-order term is a one-sided characteristic-function coefficient even when $E|Y|^5=\infty$.

The first four moments really can coincide for two different interior pairs. Set $a^2+b^2=1$ and write $x=b^2$. Symmetry fixes the odd moments and the fourth moment is $3+3(1-x)^2+6x^2$. Both $x=1/6$ and $x=1/2$ give $21/4$, although their Student coefficient magnitudes differ.

## Five equally spaced frequencies

Fix any $h>0$. At $t=nh$ the preceding formula is $e^{-qn}B(qn)/(1+un^2)$ for $q=h\sqrt3|b|$, $u=h^2a^2/2$, and $B(x)=1+x+x^2/3$. Assume two parameter pairs give the same values at $n=1,\ldots,5$. Equality at zero is automatic. If $q<q'$, cross multiplication gives

$$k^n P(n)=Q(n),\qquad k=e^{q'-q}>1,\qquad n=0,\ldots,5,$$

where $P(n)=B(qn)(1+u'n^2)$ and $Q(n)=B(q'n)(1+un^2)$. Both are polynomials of degree at most four with nonnegative coefficients and constant term one. The fifth forward difference of $Q$ vanishes. For the left-hand side at zero it is $[(k-1)I+k\Delta]^5 P(0)>0$. Indeed $\Delta n^j=(n+1)^j-n^j$ has nonnegative coefficients, and the constant-operator term contributes $(k-1)^5$. This contradiction rules out $q<q'$; interchanging the candidates rules out $q>q'$. With $q=q'$, the first positive frequency determines $u$. This proves the exact signed fiber using finite data from the population characteristic function.

The Lean theorem `signed_fiber` proves this equivalence for the displayed characteristic-function model, all real coefficients and arbitrary positive units. The standard Fourier formulas connecting the predictor densities to that model are supplied above. Known independent noise can be divided out at the five frequencies whenever its characteristic function is nonzero there. A sufficiently small $h$ always works by continuity at zero. Five is a sufficient count.

## Any number of Laplace and Student predictors

Let $r$ Laplace and $s$ Student-$t_5$ standardized predictors be mutually independent. For each Student coefficient set $q_i=h\sqrt3|b_i|$, and for each Laplace coefficient set $u_j=h^2a_j^2/2$. The positive-grid transform is

$$e^{-n\sum_i q_i}\frac{\prod_{i=1}^{s} B(q_i n)}{\prod_{j=1}^{r}(1+u_j n^2)}.$$

Its values at positive $n\le 2(r+s)+1$ determine the multiset of magnitudes **separately within each predictor type**. To prove this, cross multiply as above. The two polynomials have nonnegative coefficients, constant term one and degree at most $D=2(r+s)$. The same strict $(D+1)$-st difference forces equality of the sums of the Student scales. Polynomial interpolation then identifies the rational function everywhere.

Every nonconstant denominator factor has a purely imaginary pair of roots $\pm i/\sqrt{u_j}$. Every nonconstant numerator factor has its pair at $(-3\pm i\sqrt3)/(2q_i)$ in the strict left half-plane, of modulus $\sqrt3/q_i$. Thus the reduced rational function records all nonzero Laplace and Student scales, with multiplicities and without cancellation. The known counts give the zero multiplicities. Independent orderings within either type and independent coefficient signs give exactly the remaining ambiguities. In particular, the statement covers repeated scales and arbitrary zero coordinates.

## Reproduction

Run `python3 check.py` with the Python standard library. The script verifies the fifth-order cusp and the four-moment ambiguity with exact fractions, checks 243 finite-difference cases, and compares 196 exact exponential-polynomial signatures. An independent density quadrature reproduces 20 Student characteristic-function values. The finite-difference tests include disappearing coefficients, repeated scales and scales close enough to make the strict difference small.
