# Characteristic heights of ternary Toeplitz Hessenberg matrices

Consider Sendra's upper Hessenberg Toeplitz family with subdiagonal $-1$ and first row $(t_1,\ldots,t_n)\in\{-1,0,1\}^n$. For its monic characteristic polynomial $P_n(z)$ let $H$ be the largest absolute coefficient and $\mu$ the largest degree attaining it. We settle the order-four common-degree conjecture in §7, determine the complete low-height distribution in all sufficiently large dimensions with a sharp cutoff, and prove Chan et al.'s Conjecture 4.22 on the maximum. Its constant is $\sqrt{5\sqrt5/(6\pi)}=0.77015287628\ldots$. The companion proof also gives the limiting distribution of the oscillation in their Figure 4.1. [Sendra, 2024](https://doi.org/10.5206/mt.v4i4.21827) · [Chan et al., §4.2](https://arxiv.org/abs/1907.10677) · [Catalog specification audit](https://github.com/Okidoki9903/unsolved-science/pull/2010)

## Heights, degrees and patterns

Set $b_j=(-1)^{j-1}t_j$. First-row determinant expansion gives $P_0=1$, $P_n=zP_{n-1}-\sum_{j=1}^n b_jP_{n-j}$. Indeed the first $j-1$ rows/columns of the corresponding minor contribute unit subdiagonal entries of $zI-M$ with the cofactor sign. Equivalently, writing $B(x)=\sum_{j\ge1}b_jx^j$ with arbitrary continuation beyond $n$,

$$[z^k]P_n=[x^{n-k}](1+B(x))^{-k-1}.$$

At order four the polynomial is $(z-b_1)^4-3b_2(z-b_1)^2-2b_3(z-b_1)+b_2^2-b_4$. Substitution of the 81 words proves the conjecture as stated for order four. A pattern with only the final diagonal free has three completions. A shortest constant-height prefix can have more free diagonals. The table gives both counts for clarity.

| Height | Largest peak degree | Matrices | Prefixes fixing three entries | Shortest constant-height prefixes |
| --- | --- | --- | --- | --- |
| 1 | 4 | 3 | 1 | 1 |
| 2 | 1 | 6 | 2 | 2 |
| 3 | 2 | 18 | 6 | 2 |
| 4 | 3 | 18 | 6 | 2 |
| 6 | 2 | 18 | 6 | 2 |
| 9 | 2 | 6 | 2 | 2 |
| 10 | 1 | 6 | 2 | 2 |
| 12 | 1 | 6 | 2 | 2 |

The joint census is kernel-checked in Lean. Degree can vary at the same height in order five, as the source already observes. For example $b=(1,1,-1,0,1)$ and $(1,0,0,1,1)$ both give height 10, with largest peak degrees 1 and 3. In every dimension the involution $t_j\mapsto(-1)^j t_j$ sends $P_n(z)$ to $(-1)^nP_n(-z)$. This follows by diagonal similarity of $-M$ with alternating signs. Real coefficients give complex conjugation as well, so every height-and-degree class has a root multiset invariant under negation and conjugation, including algebraic multiplicities.

## Exact finite-height cutoff

Write $C_n(h)=\#\{M:H(M)\le h\}$ and suppose $1\le h\le n$. If $b_d$ is the first nonzero coefficient, $[z^{n-d}]P_n=-(n-d+1)b_d$. Thus every admissible word begins with $n-h$ zeros. For all $n\ge2h-1$, put $d=n-h+1$; then $2d>n$. No nonlinear terms in $B$ survive, and every such prefix has

$$P_n=z^n-\sum_{j=d}^n(n-j+1)b_j z^{n-j}.$$

Consequently $C_n(h)=3^h$. For $h\ge2$ in this range exactly $2\cdot3^{h-1}$ matrices have height $h$, all at peak degree $h-1$. There are just two shortest prefixes for the exact height, ending in $b_d=1$ or $-1$. For $h=1$ there are three matrices with largest peak degree $n$.

The exact cutoff can be smaller. Let $N(h)$ be the first $n\ge h$ from which $C_n(h)=3^h$ forever. For $d=n-h+1$ define

$$E(n,h)=\max\left(1,\max_{0\le k<h}\sum_{\ell=1}^{\lfloor(n-k)/d\rfloor}
\binom{k+\ell}{\ell}\binom{n-k-\ell d+\ell-1}{\ell-1}\right).$$

Then **$C_n(h)=3^h$ iff $E(n,h)\le h$**, and $N(h)$ is the first such $n$. Indeed the largest possible absolute value at each degree among words with that prefix is attained simultaneously by taking every permitted $b_j=-1$. Expanding the generating function, the second binomial counts ordered compositions of $n-k$ into $\ell$ parts of size at least $d$. For $\ell=1$ the term is $k+1$. For $\ell\ge2$ the composition slack $n-k-\ell d$ decreases with $n$ at fixed $h,k$. This proves monotonicity and the exact cutoff test. Outside the stable range the same coefficient formula gives the exact histogram by at most $3^h$ suffix tests per threshold. Differences $C_n(h)-C_n(h-1)$ give the height multiplicities.

The sharp transition is

$$N(h)=2h-(27h/2)^{1/3}+O(1).$$

To see it, put $m=2h-n-2$. In the window $m=O(h^{1/3})$ only the linear and quadratic terms occur. For $0\le k\le m$ their sum is $k+1+\binom{k+2}2(m-k+1)$. For $m<k<h$ there is only the linear term. The maximum in the first interval is $2m^3/27+O(m^2+1)$, by maximizing $k^2(m-k)/2$ on the real interval and rounding $2m/3$ to an integer. The constants in the error are absolute. Monotonicity then places the transition at $m=(27h/2)^{1/3}+O(1)$: changing $m$ by a sufficiently large fixed constant changes the cubic by more than the displayed error on either side.

## The maximum and verification

[The peak asymptotic and its lattice correction](ASYMPTOTICS.md) gives the analytic proof of Conjecture 4.22 and the first oscillatory term. The order-four census and the algebra behind the oscillation correction are formalized in `HeightCensus.lean`. The limit theorem and support cutoff are proved in writing. Run `python3 -B check.py` to reproduce 9,840 complete small matrix words, 600 independent Leibniz determinant evaluations, 70 cutoffs from exact integer arithmetic, and 471 comparisons between exact coefficient rows and the peak and oscillation formulas.
