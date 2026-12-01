# A sharp grid-size threshold for reproducing constants

Use the Dirichlet Poisson tridiagonal matrix $A=\operatorname{tridiag}(-1,2,-1)$ on the $2M-1$ interior nodes of $[0,1]$, $h=1/(2M)$. Coarse nodes are even. Interpolation $P$ injects there and uses the two adjacent coarse values with common coefficient $a_h$ at odd nodes, with boundary values zero. Use the Galerkin coarse solve and $\nu\ge1$ pre- and post-steps of $S=I-A/4$. We train a translation-invariant row on stationary infinite-line probes and apply it at Dirichlet nodes. This specifies both the training boundary convention and the solver boundary condition. The source experiments use a two-dimensional grid and lexicographic Gauss–Seidel; this model isolates their constant-vector and test-vector effects with computable constants.

**Exact convergence criterion.** The two-grid spectral radii remain uniformly below one as $h\downarrow0$ if and only if $|2a_h-1|=O(h)$. At fixed $a\ne1/2$ the radius is $1-\Theta(h^2)$, whereas at $a=1/2$ and $\nu=1$ it is exactly $1/4$ at every mesh.

To see this, pair the Dirichlet sine modes at $\theta=j\pi/(2M)$ and $\pi-\theta$ for $j=1,\ldots,M-1$. Write $x=\cos\theta$, $d_-=2(1-x),d_+=2(1+x)$, $s_-=(1+x)/2,s_+=(1-x)/2$. The coarse sine prolongates into this pair with coefficients $\alpha=(1+2a_h x)/2$, $\beta=(2a_h x-1)/2$: the complementary sine changes sign on even nodes and agrees on odd ones. Both fine sine vectors have equal squared norm. In energy coordinates the Galerkin correction projects off $(\sqrt{d_-}\alpha,\sqrt{d_+}\beta)$. Smoothing multiplies the two coordinates by $s_-^\nu,s_+^\nu$ before and after projection. The block has eigenvalues zero and
$$ r(\theta)=\frac{d_+\beta^2s_-^{2\nu}+d_-\alpha^2s_+^{2\nu}}
{d_-\alpha^2+d_+\beta^2}. $$
The unpaired sine of frequency $\pi/2$ is energy-orthogonal to the coarse range (on odd nodes its signs alternate); its eigenvalue is $4^{-\nu}$. The spectral radius is the maximum of these numbers. For $\nu=1$, $k=2a_h$, $z=x^2$ the expression simplifies to
$$ r(\theta)=\frac{1+(3-6k+k^2)z+(3k^2-2k)z^2}{4[1+(k^2-2k)z]}. $$
In particular $k=1$ gives $(1-z)/4$.

If $|2a_h-1|\le Kh$, then at all small $\theta\ge\pi h$ we have $|\beta|\le C(h+\theta^2)\le C'\theta$, $|\alpha|\ge1/2$, and $d_-\asymp\theta^2$. The faster-smoothed term $s_+^{2\nu}$ then has weight bounded below. Away from zero both multipliers are uniformly below one. Conversely along any subsequence where $|2a_h-1|/h\to\infty$, take $\theta=\pi h$. Then $|\beta|/(\theta|\alpha|)\to\infty$ when $\alpha\ne0$ (and if $\alpha=0$ the fast weight vanishes exactly). Indeed $|2a_h\cos\theta-1|\gg h$ if $a_h$ stays bounded, and the ratio of the absolute sum and difference tends to one if $|a_h|\to\infty$. The slow multiplier tends to one with weight tending to one. For fixed wrong $a$, substitution at $\theta=\pi h$ gives $1-r(\theta)=O(h^2)$. Conversely $r(\theta)\le s_-^{2\nu}\le1-c h^2$ for all pairs. These estimates prove the criterion and rates.

## Unconstrained population fit and a soft constant datum

Start independent mean-zero variance-one samples on the infinite line and apply $\eta$ sweeps of the same binomial smoother with stencil $(1,2,1)/4$. The lag-$d$ covariance is
$$ C_d=4^{-2\eta}{4\eta\choose2\eta+d}. $$
This follows by convolving the symmetric binomial coefficients. The coarse regressors at $i-1,i+1$ have diagonal $C_0$, cross term $C_2$, and covariance $C_1$ with $Y$ at $i$. For $t=2\eta\ge2$ the two population least-squares coefficients both equal
$$ a=\frac{C_1}{C_0+C_2}=\frac{t(t+2)}{2(t^2+t+1)},\qquad
2a-1=\frac{t-1}{t^2+t+1}. $$
The latter is positive and of order $1/\eta$. Hence at fixed depth the population fit itself has $1-\Theta(h^2)$ convergence; sampling error is unnecessary for this degradation. With $\eta=\eta(h)\ge1$, mesh-independent convergence is equivalent to $\eta(h)=\Omega(1/h)$. This scaling uses the stationary training convention specified above.

Add $\tau(1-2a)^2$ to the population objective with $\tau\ge0$, representing a softly weighted constant datum. Symmetry gives
$$ 2a_\tau-1=\frac{2C_1-C_0-C_2}{C_0+C_2+2\tau}. $$
For fixed $\eta\ge1$, this is $O(h)$ exactly when $\tau=\Omega(1/h)$ as $h\downarrow0$. A constant with finite fixed weight can substantially improve practical mesh rates while failing in the limit. The local positive reweighting in the main theorem realizes exact reproduction at finite contrast without adding a probe. Indeed the unconstrained Gaussian law of the stencil is nondegenerate: no nonzero linear combination of distinct translates of a nonzero finite impulse response vanishes, by looking at the extreme nonzero index. Its unique optimal constrained row is $(1/2,1/2)$ by reflection symmetry and strict convexity. Either enforcing that row constraint or applying the optimal population local weight recovers the exact factor $1/4$ for $\nu=1$.
