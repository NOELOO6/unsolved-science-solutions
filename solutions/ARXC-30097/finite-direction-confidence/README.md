# The fixed-horizon online confidence width for finite feature directions

Fix a nonzero test feature $u=\phi(x_*)$, a known deterministic horizon $n$, regularization $\lambda>0$, signal norm bound $B\ge0$, and conditionally centered $R$-sub-Gaussian observation noise with $R>0$. Use the GP posterior mean and standard deviation of Vakili, Scarlett and Javidi. The confidence width $\rho_n^*(u,\delta)$ is the least deterministic multiplier giving coverage at $u$ with probability at least $1-\delta$ for **every** predictable sampling design and every admissible signal and noise law. Fixing $u$ before sampling is important. Hu and Simchi-Levi have already resolved the worst case over kernels, exhibiting a kernel with polynomial information gain and width of its square-root order. Here we determine which bounded finite-direction kernels have a different, sharp iterated-logarithm rate, including every kernel on a finite action set. [Original question](https://arxiv.org/abs/2110.15458) · [Hu and Simchi-Levi](https://arxiv.org/abs/2611.19772)

[ISOSPECTRAL.md](ISOSPECTRAL.md) also resolves the source’s uniform-width question by an independent one-dimensional construction. Two continuous kernels on the same interval have identical Mercer spectra and pointwise variances, and polynomial information gain of the same order. Their sharp simultaneous widths grow polynomially and logarithmically under the square root, respectively. Their widths at the same fixed input differ still more.

Let all nonzero feature vectors belong to $L<\infty$ real one-dimensional linear subspaces, and let their norms be bounded by $A<\infty$. A feature may have either sign or varying amplitude along its line. Zero actions, if present, are legal observations. Assume stationary features, repeated actions allowed and conditionally sub-Gaussian noise in the original filtration. For each fixed $0<\delta\le1/4$ and fixed $B,R,\lambda$, the classification as $n\to\infty$ is

| Feature geometry | Fixed-horizon pointwise width at every nonzero test action |
| --- | --- |
| All features on one line and $\inf_x\|\phi(x)\|>0$ | Bounded in $n$, with a positive noise lower bound. |
| At least two distinct lines, or $\inf_x\|\phi(x)\|=0$ | $\Theta((R/\lambda)\sqrt{\log\log n})$. |

More precisely, in the second row, uniformly over $0<\delta\le1/4$ for all large $n$, the width is comparable to
$$ B+(R/\lambda)\sqrt{\log\log n+\log(1/\delta)}, $$
with constants allowed to depend on the fixed feature geometry and $\lambda$. At fixed $\delta$, the lower leading constant in units of $(R/\lambda)\sqrt{2\log\log n}$ is at least one, even if sampling is restricted to the test action and one other action per horizon. It equals one in the orthogonal fixed-amplitude case in the companion note. For a finite action set the bounded case occurs exactly for a rank-one Gram matrix with no zero diagonal. At zero test features both posterior standard deviation and prediction error vanish. The finite-direction upper bound holds simultaneously for **all** test features.

## Uniform upper bound

Work in the real feature span, identifying $f(x)=\langle\theta,\phi(x)\rangle$ with $\|\theta\|\le B$. Set
$$V=\lambda^2 I+\sum_{t\le n}x_t x_t^\top,\quad S=\sum_{t\le n}x_t\epsilon_t,$$
where $x_t$ now denotes the selected feature. The posterior standard deviation is $\lambda\sqrt{u^\top V^{-1}u}$, and the estimation error is $u^\top V^{-1}(S-\lambda^2\theta)$. Its absolute standardized bias is at most $B$, and its standardized noise is at most $\|S\|_{V^{-1}}/\lambda$ by Cauchy–Schwarz.

Choose unit representatives $e_j$ of the lines. For observations on line $j$ write $x_t=a_te_j$, $Q_j=\sum a_t^2$ and $Z_j=\sum a_t\epsilon_t$. Zero features have no effect. For $b=\lambda^2/L$, we have $V\succeq\sum_j(Q_j+b)e_je_j^\top$, since each unit-vector projector is bounded by the identity. Weighted Cauchy–Schwarz on the line coefficients gives, for every $v$,
$$|v^\top S|^2\le(v^\top Vv)\sum_j Z_j^2/(Q_j+b).$$
For each line, $\exp(\eta Z_j-\eta^2R^2Q_j/2)$ is a nonnegative supermartingale, for every fixed real $\eta$. On $2^h b\le Q_j+b<2^{h+1}b$, the event $Z_j\ge 2R\sqrt{(Q_j+b)y}$ has probability at most $e^{-y}$: apply the exponential inequality with lower numerator threshold $2R\sqrt{2^h b y}$ and upper variance $2^{h+1}b$. The same bound holds for the opposite sign. With $J=1+\lfloor\log_2(1+nA^2/b)\rfloor$, union over $LJ$ bins and both signs. The resulting width is at most
$$ B+\frac{2R}{\lambda}\sqrt{L\log(2LJ/\delta)}.$$
This also holds for every prefix up to $n$ by the maximal supermartingale inequality. The variance-bin technique is classical. [Howard, Ramdas, McAuliffe and Sekhon](https://arxiv.org/abs/1810.08240)

If $L=1$ and every amplitude has modulus at least $a>0$, scalar martingale concentration at the deterministic horizon gives $|Z|\le RA\sqrt{2n\log(2/\delta)}$ and $V\ge\lambda^2+na^2$. The width is at most
$$\frac{\lambda B}{\sqrt{\lambda^2+na^2}}+
\frac{RA}{\lambda a}\sqrt{2\log(2/\delta)}.$$
At the fixed design that always plays $u$, a Gaussian signal-free experiment has normalized standard deviation tending to $R/\lambda$. With zero noise and a signal of norm $B$ on the line, actions with amplitudes arbitrarily close to $a$ attain the indicated bias term in the supremum. These two scenarios give the corresponding bounds below up to fixed constants for large $n$.

## Making a stopped deviation survive until the deadline

Start at signal zero with independent Gaussian noise. Play $u$ until a predictable switch following a large standardized partial sum on that arm, then use a fixed padding feature $v$ for the remaining rounds. For two lines take a $v$ nonparallel to $u$. If arbitrarily small amplitudes are available, choose $v=v_n$ with $n\|v\|^2\le1$ (including $v=0$). Let $m$ be the number of initial samples and $t=n-m$. Put $A_t=\lambda^2 I+tvv^\top$ and $h=u^\top A_t^{-1}u$. Uniformly in $m,n$ we have $h\ge h_0>0$: use the perpendicular component of $u$ in the first case, or $A_t\preceq(\lambda^2+1)I$ in the second.

Write $S_m$ for the sum of the first $m$ standard normals. By the rank-one inverse formula the standardized prediction divided by $R/\lambda$ equals
$$\sqrt{\frac{mh}{1+mh}}\frac{S_m}{\sqrt m}+G.$$
Given the time and observations at the switch, $G$ is Gaussian of mean zero and variance $t(u^\top A_t^{-1}v)^2/[h(1+mh)]\le 1/(1+mh)$, using $tvv^\top\preceq A_t$. Padding does not require the features to be orthogonal. No choice of the test action after observing the data is involved.

For any $\eta>0$ and fixed integer $M$, a Gaussian random walk crosses $(1-\eta)\sqrt{2\log\log n}\sqrt m$ at some $M\le m\le n$ with probability tending to one. This follows from the Darling–Erdős one-sided maximum theorem; the finite prefix cannot affect the diverging threshold. Switch at the first such $m$, or at $n$ if none. First take $M$ large so the shrinkage factor exceeds $1-\eta$, then take $n$ large. The Gaussian padding term is bounded in probability and the threshold diverges. Letting $\eta\downarrow0$ gives the leading lower constant one. The crossing probability exceeds $1/4$ for all sufficiently large $n$ at any fixed lower factor, yielding that order for every $\delta\le1/4$. Fixed repeated sampling at $u$ gives the separate Gaussian quantile of order $\sqrt{\log(1/\delta)}$. For the bias lower bound use zero noise, only $v$, and choose $\theta$ parallel to $A_n^{-1}u$ with norm $B$. The standardized bias is $\lambda B\|A_n^{-1}u\|/\sqrt h\ge \lambda B\sqrt{h_0}/\|u\|$ by Cauchy–Schwarz. The maximum of the three bounds is comparable to the asserted sum. [Darling and Erdős](https://old.renyi.hu/~p_erdos/1956-01.pdf)

[BOUNDARY.md](BOUNDARY.md) gives the exact fixed-horizon Gaussian worst-case probability for an orthogonal test arm, a recursion for its computation and the sharp first-order constant for arbitrary admissible sub-Gaussian noises. The Lean file proves the scalar variance and ridge identities; the manuscripts establish the probabilistic results.
