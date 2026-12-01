# Isospectral kernels on an interval with polynomially different confidence widths

For each $s>0$ there are two bounded continuous positive-semidefinite kernels on the **same interval** $[0,1]$ with identical pointwise variance $k(x,x)$, identical nonzero Mercer eigenvalues for Lebesgue measure, and the same order of maximum information gain $\gamma_n\asymp n^{1/(2s+1)}$. Yet their sharp simultaneous fixed-horizon online confidence widths, uniformly for $0<\delta\le1/4$ at large $n$, are respectively
$$ B+\frac R\lambda\sqrt{n^{1/(2s+1)}+\log(1/\delta)},\qquad
B+\frac R\lambda\sqrt{\log n+\log(1/\delta)} $$
up to constant factors. At a prespecified test point $x_*$ the hard width still has the first order of growth, while the easy pointwise width has order $B+(R/\lambda)\sqrt{\log\log n+\log(1/\delta)}$. For each fixed nonnegative integer $p<s$ the two kernels can be taken $C^p$. Thus the published worst-case answer already occurs on a connected, one-dimensional domain, and even the entire Mercer spectrum and the pointwise variance together cannot determine the rate. The construction below proves both bounds directly. [Original question](https://arxiv.org/abs/2110.15458) · [Hu and Simchi-Levi’s two-dimensional construction](https://arxiv.org/abs/2611.19772)

## The two feature maps

Use real orthonormal coordinates $e_0,e_1,\ldots$. Fix disjoint groups of three open intervals of equal length $l_j$ within group $j\ge1$, accumulating only at zero inside $[0,1/2]$. For example take $l_j=Cj^{-t}$ for any fixed $t>1$ and sufficiently small $C$, and arrange the triples consecutively in reverse order toward zero. Use the same nonnegative smooth bump on each interval, rescaled to its width, with compact support in its interior and maximum one. There is also one common bump in $(1/2,1)$ of peak feature $a_0 e_0$, $a_0>0$, reached at $x_*$. Elsewhere use feature zero. In group $j$ set $a_j=c j^{-s}$ with a fixed $0<c\le\min(\lambda,1/\sqrt2)$. In the table each displayed feature is multiplied by its interval’s bump:

| | Pilot interval | Second interval | Third interval |
| --- | --- | --- | --- |
| Hard | $a_j e_j$ | $a_j(e_j+e_0)$ | $a_j(e_j-e_0)$ |
| Easy | $a_j e_j$ | $\sqrt2 a_j e_j$ | $\sqrt2 a_j e_0$ |

Let $k(x,y)=\langle\phi(x),\phi(y)\rangle$. Both feature maps are norm-continuous at zero since $a_j\to0$. For $1\le p<s$ choose $1<t<s/p$; their derivatives through order $p$ on group $j$ are bounded by constants times $a_j l_j^{-p}\to0$. The derivatives glue with zero at all boundaries and extend with zero derivatives at the accumulation point, by induction and the fundamental theorem of calculus. This gives the asserted $C^p$ kernels. One can choose $a_0\le1$ so all diagonal entries are at most one.

The two maps have equal norms at each input. Even their feature covariance operators $\int\phi(x)\phi(x)^\top dx$ coincide. The second and third bumps in each group have equal integrals of their squares, and
$$(e_j+e_0)(e_j+e_0)^\top+(e_j-e_0)(e_j-e_0)^\top
=2e_je_j^\top+2e_0e_0^\top.$$
Thus the covariances are identical, including their eigenvectors in feature space. The integral operator on $L^2([0,1])$ has the same nonzero spectrum with multiplicities as the feature covariance, by applying the equality of nonzero singular spectra of $T^*T$ and $TT^*$ to the feature integral operator.

## Information gain

Use $\gamma_n=\tfrac12\max\log\det(I+K_n/\lambda^2)$. For any design count $n_j$ observations in group $j$. Express the determinant in feature coordinates using the determinant identity; only finitely many coordinates occur in a design. The $e_0$ diagonal is $O(1+n)$ and the $e_j$ diagonal is at most $1+C n_j j^{-2s}$. Hadamard’s bound thus gives
$$2\gamma_n\le O(\log(2+n))+\sup_{\sum n_j\le n}\sum_j\log(1+C n_j j^{-2s}).$$
Take $d=\lceil n^{1/(2s+1)}\rceil$. Above $d$ the sum is $O(nd^{-2s})=O(d)$. For $j\le d$, concavity of the logarithm bounds the sum by
$$ d\log(d^{2s}+Cn/d)-2s\log(d!)=O(d).$$
For the matching lower bound sample just the pilot peaks $1\le j\le d'$ with $q_j=\lceil\lambda^2/a_j^2\rceil$ observations each. The resulting determinant contributes at least $d'\log2$ to its logarithm. Taking $d'=\lfloor c' n^{1/(2s+1)}\rfloor$ with sufficiently small $c'>0$ allows even $2\sum_{j\le d'}q_j\le n$. Use zero features to pad to any deadline.

## Hard kernel

Take zero signal and independent $N(0,R^2)$ noise. In each group up to $d'$, sample the pilot peak $q_j$ times. Let $P_j$ be $a_j/(R\lambda)$ times the sum of those noises and choose $s_j=\operatorname{sign}P_j$ (either choice at zero). Then sample the peak $a_j(e_j+s_j e_0)$ another $q_j$ times. Let $Q_j$ be its similarly rescaled sum of fresh noises. In these coordinates the $P_j,Q_j$ are independent $N(0,z_j)$ with $z_j=q_j a_j^2/\lambda^2\in[1,2]$. The sign is predictable before the second phase. Pad all remaining rounds with the zero action.

The ridge precision, divided by $\lambda^2$, has entries $1+\sum z_j$ at $(0,0)$, $1+2z_j$ at $(j,j)$ and $s_jz_j$ at $(0,j)$. Distinct nuisance coordinates have no cross entry. The correspondingly normalized noise score $\sum x_i\epsilon_i/(\lambda R)$ has components $\sum s_jQ_j$ and $P_j+Q_j$. Eliminating the nuisance coordinates gives the standardized error at $x_*$, in units of $R/\lambda$, as
$$\frac{-\sum_j c_j|P_j|+\sum_j s_j(1-c_j)Q_j}
{\sqrt{1+\sum_j z_j(1-c_j)}},\qquad c_j=\frac{z_j}{1+2z_j}.$$
Here $1/3\le c_j\le2/5$. The first sum of absolute Gaussian variables has mean at least a constant times $d'$ and variance $O(d')$. The signed fresh sum has mean zero and variance $O(d')$ by conditioning. Chebyshev’s inequality shows that with probability tending to one the magnitude of the numerator is at least a positive constant times $d'$. The denominator is of order $\sqrt{d'}$. This proves the information-gain lower bound even for a fixed test point, under independent Gaussian noise. Repeated sampling at $x_*$ gives the Gaussian quantile term, and playing zero throughout gives the bias term $B$. The upper bound follows from the kernel self-normalized inequality (Theorem 2 in the source, with noise units $R/\lambda$). It applies simultaneously to all test points; its exponential-supermartingale proof also allows conditional sub-Gaussian increments. In this example one can first project onto finitely many axes for that inequality, truncating all remaining feature coordinates. For each realized length-$n$ design the determinant and score eventually coincide with the originals, and the dimension-free inequality passes to the limit. [Chowdhury and Gopalan](https://proceedings.mlr.press/v70/chowdhury17a.html)

## Easy kernel

For a target on line $j$, the posterior uses only its line’s scalar energy $Q=\sum a_t^2$ and score $Z=\sum a_t\epsilon_t$ (here $a_t$ is the signed feature amplitude). Its standardized noise is $|Z|/(\lambda\sqrt{Q+\lambda^2})$. At most $n$ different nonzero directions can be sampled. Label them **by order of first discovery** to avoid a union bound over infinitely many labels: the slot assigned to the feature at time $t$ is determined before observing its noise. For each slot, including hypothetical slots never discovered, its masked sum obeys the scalar exponential-supermartingale inequality. There are $O(\log(2+n))$ variance bins for each of $n$ slots by the bounded feature norm. Union over these bins, both signs and the slots. The bound is $B+O((R/\lambda)\sqrt{\log(2+n)+\log(1/\delta)})$ simultaneously at all inputs, including unsampled directions with zero score.

Deterministically sampling the $d'$ pilot groups as above gives $d'$ independent standardized errors with standard deviations $(R/\lambda)\sqrt{z_j/(1+z_j)}\ge R/(\sqrt2\lambda)$ at their peaks. Their maximum exceeds a constant times $(R/\lambda)\sqrt{\log d'}$ with probability tending to one by the Gaussian tail bound. Add the separate bias and quantile lower bounds as before. At a single fixed nonzero test point the upper bound needs just one slot with a **fixed** line label; geometric variance bins give the iterated-log rate and leading constant at most one by the refinement in BOUNDARY.md. Repeating that test action and padding with zero gives the matching lower constant. These conclusions hold at the common $x_*$, so the pointwise rates separate as well.
