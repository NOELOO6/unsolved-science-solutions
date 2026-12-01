# The exact weighted norm and essential norm of a normalized Cauchy jump

Liaw asks in §6 how to control the interior/exterior jump for arbitrary square-integrable data of a Clark measure. Its optimal strong-type bound reduces to a scalar multiplication operator. This gives a necessary and sufficient test for every target weight, its exact constant, and a compactness criterion. The model-space representation and the earlier counterexample for the exterior transform are due to Liaw and Treil. [Liaw, §6](https://arxiv.org/html/1205.4376v1#S6) · [Liaw–Treil, equations (5.4), (5.5), (5.9) and §6.1](https://arxiv.org/html/1308.3298v2#S5.SS2).

## Statement

Let $m$ be normalized arclength, $\mu$ any probability measure on the circle other than $m$, and $R\nu(z)=\int(1-\bar\xi z)^{-1}\,d\nu(\xi)$ off the circle. Write $C_+f,C_-f$ for the interior and exterior nontangential boundary values of $R(f\mu)/R\mu$. Set $\theta=1-1/R\mu$ in the disk, $\Delta=(1-|\theta|^2)^{1/2}$ on the circle, and $E=\{\Delta>0\}$. This includes every probability Clark measure of a Schur function vanishing at zero. Changing the unimodular Clark parameter only rotates that Schur function and leaves its modulus unchanged. For $\mu=m$ the exterior denominator vanishes identically; for every other $\mu$ the Schur function is nonzero and its boundary values are nonzero $m$-almost everywhere by Hardy uniqueness. All formulas use these almost-everywhere representatives.

Let $v\ge0$ be measurable and finite almost everywhere, and $Jf=C_-f-C_+f$. For $1\le p<\infty$ put $a=v^{1/p}\Delta/|\theta|$. Then
$$
\|J:L^2(\mu)\to L^p(v\,dm)\|=
\begin{cases}
\|a\|_{2p/(2-p)}, & 1\le p<2,\\
\|a\|_\infty, & p=2,\\
0, & p>2,\quad a=0\text{ a.e.},\\
+\infty, & p>2,\quad m\{a>0\}>0 .
\end{cases}
$$
Infinity means that no finite bound holds for all inputs. For every bounded case the **essential norm equals the displayed norm**. In particular compactness is equivalent to $v\Delta=0$ almost everywhere. For singular measures $\theta$ is inner, so the two boundary traces agree $m$-almost everywhere.

## Reduction to a multiplication operator

The Sz.-Nagy–Foiaş space is
$$
K=(H^2\oplus L^2(E))\ominus\{(\theta h,\Delta h):h\in H^2\},
$$
where functions on $E$ are extended by zero. The Clark unitary maps $f\in L^2(\mu)$ to $(g_1,g_2)\in K$. Equations (5.4) and (5.5) of Liaw–Treil at contraction parameter zero give $g_1=C_+f$ and $g_-=\bar\theta C_-f$. The change of transcription gives $g_-=\bar\theta g_1+\Delta g_2$. Hence exactly
$$ Jf=\frac{\Delta}{\bar\theta} g_2. $$
The upper estimate follows since second-coordinate projection on $K$ is a contraction. This identity alone need not make all of $L^2(E)$ available as second coordinates with unit cost. The following construction gives the reverse estimate including essential norms. [Model transcription and boundary formulas](https://arxiv.org/html/1308.3298v2).

Choose any $u\in L^2(E)$. For $n\ge1$ let $w_n=(0,\bar z^n u)$ and $k_n=P_Kw_n$. Multiplication by the column $(\theta,\Delta)$ is an isometry on $H^2$. Its adjoint on $w_n$ is $h_n=P_+(\bar z^n\Delta u)$, where $P_+$ keeps nonnegative Fourier coefficients. Consequently
$$ k_n=(-\theta h_n,\bar z^n u-\Delta h_n),\qquad
\|w_n-k_n\|^2=\sum_{j\ge n}|\widehat{\Delta u}(j)|^2\longrightarrow 0.$$
In particular $\|k_n\|\le\|u\|_2$. The vectors $w_n$ tend weakly to zero by the Riemann–Lebesgue lemma applied to products of two $L^2$ functions. The same holds for $k_n$ and for their inverse Clark images $f_n$. The modulated second coordinates of $k_n$ converge to $u$ in $L^2$, hence almost everywhere along a subsequence. By Fatou on that subsequence,
$$\|au\|_p\le\liminf\|Jf_n\|_{L^p(v\,dm)}.$$
This also applies when the left side is infinite. For a bounded $J$ and any compact $Q:L^2(\mu)\to L^p(v\,dm)$ we have $\|Qf_n\|\to0$. Consequently $\|au\|_p\le\|J-Q\|\,\|u\|_2$. Taking the supremum over $u$, then the infimum over $Q$, proves both norm identities. The same lower test with $Q=0$ rules out boundedness whenever the multiplier is unbounded.

For completeness, when $p<2$ let $r=2p/(2-p)$. Hölder gives the upper estimate; for the reverse test use $u=a^{r/2}$ on $\{a\le N\}\cap E$, zero elsewhere. Its norm ratio is $(\int_{E\cap\{a\le N\}}a^r dm)^{1/r}$ whenever the denominator is positive. Let $N$ increase. At $p=2$ use indicators of sets where $a$ approaches its essential supremum. For $p>2$ and $a\ge c>0$ on a set of positive measure, normalized indicators of its arbitrarily small positive-measure subsets give ratios at least $c\,m(A)^{1/p-1/2}$.

## Sharp consequences and test cases

* The unweighted $L^2$ jump is bounded exactly when $\operatorname{ess\,inf}|\theta|>0$. This also characterizes boundedness of the exterior normalized Cauchy transform into $L^2(m)$, since the interior trace is contractive.
* Setting $v=|\theta|^2/(1-|\theta|^2)$ on $E$, zero elsewhere, gives a canonical Hilbert-space bound of norm and essential norm one whenever $m(E)>0$.
* For $\theta=r z^k$, $0<r<1$, $k\ge1$, the probability density is $w=(1-r^2)/|1-rz^k|^2$. Set $d=\sqrt{1-r^2}$. The inputs $f_n=(1-rz^k)z^{-n}/d$ for $n\ge1$ are an orthonormal sequence in $L^2(w\,dm)$ with $C_+ f_n=0$ and $C_- f_n=d z^{k-n}/r$. Indeed $f_n w=d z^{-n}/(1-r z^{-k})$ has strictly negative Fourier modes only. The exterior numerator is minus that sum and $T_-1=-r z^{-k}/(1-rz^{-k})$. Thus these are actual extremizers for every unweighted $1\le p\le2$.
* Fix $a_0>0$, $0<c<2^{-a_0}$ and $\theta(z)=cz(1+z)^{a_0}$ using the analytic branch in the disk. Its defect is bounded away from zero and $|\theta|$ vanishes like $|t-\pi|^{a_0}$ near $-1$. The unweighted finite strong-type range is exactly $1\le p<2/(1+2a_0)$, including failure at the critical exponent. Thus even integrability exponents strictly between one and two distinguish probability Clark measures.

The earlier catalogue entry derives the absolutely continuous density of finite-rank extensions in §5. This manuscript treats the scalar two-sided boundary jump in §6. The proof uses the published Clark unitary. The exact checker verifies the extremizing sequence directly through the Fourier moments of the measure, independently of the model-space formulas. The Lean file checks the multiplier lower-bound transfer, its compact-error version, and the coordinate identities. [Earlier §5 submission](https://github.com/Okidoki9903/unsolved-science/pull/787)
