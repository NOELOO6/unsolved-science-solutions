# A level-zero tiling with different densities on the two half-lines

Kolountzakis and Lev ask in §6.1 whether a nonempty bounded-density set of translates in a level-zero tiling of the real line must have uniform density. The answer is **no**. In the example below the translation set is uniformly separated and relatively dense. Its left-hand density is 1 and its right-hand density is 3. A second example even lacks a symmetric asymptotic density. The same real Schwartz function tiles with both sets. [Kolountzakis and Lev, §6.1](https://arxiv.org/abs/2009.09410) · [Journal discussion](https://discreteanalysisjournal.com/article/28122-tiling-by-translates-of-a-function-results-and-open-problems)

## Construction

Set $t_0=1/3$, $d=3/4$, $r=10^{-6}$ and $\epsilon=10^{-12}$. For **any** two-sided binary sequence $e=(e_n)$ there are real $|a_n|\le r$ such that
$$\Lambda_e=\{n+a_n:n\in\mathbb Z\}\ \cup\
 \{n-d,n+d:n\in\mathbb Z,\ e_n=1\}$$
has a gap in its counting measure's Fourier transform throughout $|t-t_0|<\epsilon$ and $|t+t_0|<\epsilon$. The satellites have distinct residues $1/4,3/4$; the minimum spacing is at least $1/4-r$, and each integer is within $r$ of a point. Choose any nonzero real even smooth Fourier bump supported in those two open windows, and take its inverse Fourier transform $f$. Then $f$ is real Schwartz and $f*\delta_{\Lambda_e}=0$. The translate sum converges absolutely and locally uniformly by separation and rapid decay, so it vanishes everywhere.

For $e_n=1_{n\ge0}$ the point counts on the two half-lines in intervals of length $R$ are $R+O(1)$ and $3R+O(1)$. More generally for every interval $[x,x+R)$,
$$\#(\Lambda_e\cap[x,x+R))=R+2\!\sum_{x\le n<x+R} e_n+O(1)$$
with an absolute constant independent of $e,x,R$: only integer centers within distance one of an endpoint can affect the count. To destroy symmetric density, take $R_0=2$, $R_{k+1}=R_k^2$ and set $e_n$ alternately 0 and 1 on $R_k\le |n|<R_{k+1}$. On $[-R_{k+1},R_{k+1})$ the preceding blocks have relative size $O(R_k/R_{k+1})$. Thus the lower and upper symmetric densities are exactly 1 and 3. Even within intervals tending to infinity on one side uniform density can fail, using the same positive-side blocks.

## Cancelling the Fourier error

Use $h(t)=-2\pi it$ and $\mathcal F b(t)=\sum_n b_n e^{-2\pi int}$ for a bounded sequence $b$, as a periodic distribution. Put $M(t)=2\cos(2\pi dt)$. The two optional points give $M\mathcal F e$, with $M(\pm t_0)=0$. This cancellation at the center makes their entire localized contribution small even when the locations of the extra pairs are arbitrary. The correction moves only the integer centers. We use a localized version of the perturbative Fourier method of Kargaev and Kolountzakis–Lev. [Kolountzakis and Lev, non-periodic tilings](https://eigen-space.org/ps/nonperiodic-tilings.pdf)

Choose a real even smooth cutoff $\psi$ equal to one on the two windows, supported within $3\epsilon$ of their centers, as in [ESTIMATES.md](ESTIMATES.md). For a smooth multiplier $g$ supported in $(-1/2,1/2)$ write $K_g$ for its sequence of periodic Fourier coefficients, with $\mathcal F K_g=g$ on this fundamental interval. Products with $g$ then act on sequences by convolution with $K_g$. Define on real $\ell^\infty(\mathbb Z)$
$$T_e(a)=-K_{\psi M/h}*e-
 \sum_{k=2}^\infty K_{\psi h^{k-1}}*a^{\odot k}/k!,$$
where powers are coordinatewise. The cutoff kills a neighborhood of zero in the first kernel. Hermitian symmetry of the multipliers ensures their coefficients are real. The estimates below give $\|T_e(0)\|_\infty\le8400\epsilon$ and a Lipschitz constant below $0.052$ on $\|a\|_\infty\le r$. Thus the series defines a contraction of that closed ball into itself. Its unique fixed point there can be computed by iteration.

On the windows, Fourier transforming the fixed-point equation and multiplying by $h$ gives
$$M\mathcal F e+h\mathcal F a+
 \sum_{k\ge2}h^k\mathcal F(a^{\odot k})/k!=0.$$
This is exactly $\widehat{\delta_{\Lambda_e}}$ there: the Fourier transform of the unperturbed integer comb vanishes away from the integers, and expansion of $\exp(h(t)a_n)-1$ gives the remaining moving-center terms. For rigor, against any smooth test supported in the window, integrate twice by parts in $t$ in each coefficient with index $n\ne0$. At degree $k$ the bound is $C_\phi(1+n^2)^{-1}(1+k)^2 8^k r^k/k!$, also valid at $n=0$ on increasing the constant. This is summable in both indices and justifies the distributional identity.

The construction uses bounded-density translates and a mean-zero function. Tselishchev's result and the earlier catalogue proof concern the separate compact-support, unbounded-density question in §6.3. [Tselishchev](https://arxiv.org/abs/2608.09354) · [Earlier catalogue proof](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30094/unbowedgod-tiling-level-zero-aperiodic-lean4.json)

In the half-line example the displacements even decay faster than every power away from the interface, as shown at the end of [ESTIMATES.md](ESTIMATES.md). [GapConstants.lean](GapConstants.lean) certifies the satellite cancellation, contraction margins, exact satellite interval conditions and the implication from unequal interval counts to failure of uniform density. [check.py](check.py) independently checks the finite counts and constants by exact arithmetic. The Fourier fixed-point proof is given above.
