# The Gibbs variance question and the functional CLT

Brown, Rosenthal and Zhou ask in §5 whether their counterexample to equality of two stationary variance formulas can occur for a genuine two-component Gibbs sampler. It cannot. On centered real $L^2(\pi)$ let $P=AB$, where both kernels are self-adjoint positive-semidefinite contractions; deterministic-scan Gibbs is the case of two conditional-expectation projections, with one full sweep per recorded step. For $h\in L^2_0(\pi)$ put $\gamma_k=\langle h,P^kh\rangle$. Then the ordinary covariance series and the normalized stationary sum variance always have the **same extended limit**. If finite, the covariance series converges absolutely and the common value is the scalar CLT variance for an ergodic chain. No spectral gap is assumed. The finite negative part even has a sharp dimension-free bound:
$$\sum_{k\ge1}(-\gamma_k)_+\le\tfrac14\min\{\langle h,(I-A)h\rangle,\langle h,(I-B)h\rangle\}.$$
Here positivity means positivity as a Hilbert-space operator. The two reversible factors in the source counterexample need not have this extra property. [Brown–Rosenthal–Zhou, §5](https://arxiv.org/html/2609.07819v2#S5) · [Qin’s two-projection analysis for Gibbs](https://arxiv.org/abs/2201.12500)

[FUNCTIONAL.md](FUNCTIONAL.md) also answers the source’s functional-CLT question in terms of its Poisson solution, including examples outside $L^2$. It gives a necessary and sufficient two-time endpoint-energy criterion for the stationary variance limit to equal the CLT variance on an arbitrary ergodic chain under the scalar CLT. A bounded observable can satisfy a Brownian functional CLT while its variance estimates oscillate.

## Negative covariance budget and exact finiteness condition

Set $T=A^{1/2}BA^{1/2}$, $u=A^{1/2}h$, and $v=A^{1/2}(I-B)h$. We have $0\le T\le A\le I$ and
$$\gamma_k=\langle u,T^{k-1}(u-v)\rangle,\qquad k\ge1.$$
Write $v=(I-T)^{1/2}w$ with $\|w\|^2\le\langle h,(I-B)h\rangle$. Indeed $D=A^{1/2}(I-B)^{1/2}$ has $DD^*=A-T\le I-T$, so $D=(I-T)^{1/2}K$ for a contraction $K$. This factorization follows directly by defining $(I-T)^{1/2}x\mapsto D^*x$ on the range: its norm is at most one by the operator inequality, so extend by continuity and zero on the orthogonal complement and take adjoints. Take $w=K(I-B)^{1/2}h$.

In the spectral representation of $T$, denote the vector fibers by $u(t),w(t)$. The signed scalar integrand of the covariance is $t^{k-1}b(t)$, with
$$ b(t)=\|u(t)\|^2-\sqrt{1-t}\operatorname{Re}\langle u(t),w(t)\rangle
       \ge-\tfrac14(1-t)\|w(t)\|^2.$$
This is a completed square. Summing the negative bounds using the geometric series on $[0,1)$ yields the negative covariance budget. At $t=1$ the integrand is nonnegative. Replacing $P$ by its adjoint $BA$ leaves every real scalar covariance unchanged and gives the other bound. Consequently $\gamma_0+2\sum_{k=1}^m\gamma_k$ has a limit in $\mathbb R\cup\{+\infty\}$. Its Cesàro means are exactly $\mathbb E S_n^2/n$, where $S_n=\sum_{j=0}^{n-1}h(X_j)$; this proves equality, including divergence to positive infinity.

The common limit is finite exactly when $u$ belongs to the range of $(I-T)^{1/2}$. Equivalently it has no component at $t=1$ and $\int_{[0,1)}\|u(t)\|^2/(1-t)<\infty$ in the spectral representation. Necessity follows by the lower bound $b(t)\ge\|u(t)\|^2/2-(1-t)\|w(t)\|^2/2$, summed with nonnegative partial geometric weights; a component at one gives linear divergence. Sufficiency follows by Cauchy–Schwarz. With the minimum-norm $b_0=(I-T)^{-1/2}u$ the common limit is
$$ \|h\|^2+2\|b_0\|^2-2\operatorname{Re}\langle b_0,w\rangle.$$
This analysis identifies when the ordinary Green–Kubo series converges without a mixing-rate hypothesis. Qin’s two-projection formulas are relevant prior work; the argument allows both sweep factors to be arbitrary positive-semidefinite reversible contractions.

## The finite value is the CLT variance

Assume finiteness and stationarity and ergodicity of the sweep chain. For $0<e<1$ let $f_e=(I-(1-e)P)^{-1}h$. Expanding the power series and using $P A^{1/2}=A^{1/2}T$ gives
$$f_e=h+A^{1/2}g_e,\qquad g_e=(1-e)(I-(1-e)T)^{-1}(I-T)^{1/2}(b_0-w).$$
In spectral coordinates $\sqrt e\, g_e\to0$ in norm by dominated convergence. The multiplier is bounded uniformly as $e\downarrow0$ because $1-(1-e)t=e+(1-e)(1-t)$ dominates twice the geometric mean of its two nonnegative terms. Also $(I-T)^{1/2}g_e$ converges in norm: its multiplier $(1-e)(1-t)/(1-(1-e)t)$ is bounded by one and has a pointwise limit.

For any $f$, the martingale difference $d_f=f(X_1)-(Pf)(X_0)$ has squared norm $\|f\|^2-\|Pf\|^2$. In particular
$$\|d_{A^{1/2}g}\|_2^2=\langle g,(A-TAT)g\rangle\le3\|(I-T)^{1/2}g\|^2.$$
Indeed $A-TAT\le I-T^2+T(I-A)T\le I-T^2+T(I-T)T\le3(I-T)$ by scalar spectral calculus in the last step. Applying this bound to differences gives $d_{f_e}\to d$ in $L^2$, where $d$ is a stationary martingale difference. Writing $h=(I-P)f_e+ePf_e$ and summing telescopically yields
$$ \frac{\|S_n-\sum_{j=0}^{n-1}d(X_j,X_{j+1})\|_2}{\sqrt n}
 \le \|d_{f_e}-d\|_2+(2/\sqrt n+e\sqrt n)\|f_e\|_2.$$
With $e=1/n$ this tends to zero. The ergodic martingale CLT gives the scalar CLT and the $L^2$ approximation identifies its variance with the common variance limit.

## Sharpness in a four-state Gibbs sampler

Give $X,Y\in\{-1,1\}$ uniform marginals and correlation $0<r<1$, with joint mass $(1+rxy)/4$. Let $A,B$ condition on the respective coordinates. On the span of $e_1=X,e_2=(Y-rX)/\sqrt{1-r^2}$ they project onto $e_1$ and $r e_1+\sqrt{1-r^2}e_2$. Set $h=a e_1+e_2$, $a=-\sqrt{1-r^2}/(2r)$. Direct multiplication gives
$$\gamma_k=-\tfrac14(1-r^2)r^{2(k-1)}\quad(k\ge1).$$
Thus the negative sum is exactly $1/4$. The $I-A$ energy is one, and the $I-B$ energy is $(1+r^2)^2/(4r^2)\ge1$. This attains the stated constant in an irreducible positive four-state model. The exact checker also uses positive contractions which are not projections.
