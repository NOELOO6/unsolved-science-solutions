# Spectral instability for five, six, seven, and at least ten equal bodies

**Theorem.** Every planar Newtonian relative equilibrium of $n$ equal positive masses is spectrally unstable for $n\in\{5,6,7\}$ and for every $n\geq10$. Here spectral instability means an eigenvalue with nonzero real part on the reduced phase space. The argument covers 24,299 of the 24,301 integers in the proposal’s open range $5\leq n\leq24305$. The two exceptions to coverage are 8 and 9. [Problem and definitions](https://github.com/lefttosolve2/open-math-agents/pull/147502) · [Earlier general threshold](https://doi.org/10.1088/0951-7715/12/4/302)

## The trace obstruction

Choose mass and time units so the common mass is $1/n$ and the angular velocity is one. With $q_i$ measured from the center of mass, put $d_{ij}=q_i-q_j$, $r_{ij}=|d_{ij}|$ and $e_{ij}=d_{ij}/r_{ij}$. The central equations are $F_i=q_i-\sum_{j\ne i} d_{ij}/(nr_{ij}^3)=0$. The mass-normalized Hessian $H$ of the positive Newtonian potential is the block Laplacian assembled from the symmetric blocks

$$Q_{ij}=\frac{3e_{ij}e_{ij}^{T}-I_2}{nr_{ij}^3}.$$

Each pair contributes $Q_{ij}$ to both diagonal blocks and $-Q_{ij}$ to both off-diagonal blocks. In position/velocity coordinates the rotating-frame linearization is

$$A=\begin{pmatrix}0&I\\ I+H&-2J\end{pmatrix},\qquad J^2=-I,$$

where $J$ rotates each plane by $\pi/2$. These coordinates are linearly equivalent to canonical position/momentum coordinates. The translations obey $(D+J)^2u=0$, giving two copies each of $+i,-i$. On the planar span of $q$ and $Jq$, homogeneity and rotation equivariance give $Hq=2q$ and $H(Jq)=-Jq$. Its first-order characteristic polynomial is $\lambda^2(\lambda^2+1)$. These two trivial blocks contribute $-6$ to the second trace and $6$ to the fourth trace. The remaining traces are therefore

$$T_2=2\operatorname{tr}H-4n+6,\qquad T_4=2\operatorname{tr}(H^2)-12\operatorname{tr}H+4n-6.$$

For example, writing $K=I+H$, the square of $A$ has blocks $K,-2J,-2JK,K-4I$. Squaring once more and taking the trace gives $2\operatorname{tr}(K^2)-16\operatorname{tr}K+32n$. If all reduced eigenvalues are imaginary, their squares are nonpositive and their fourth powers are nonnegative, with algebraic multiplicities. Thus either $T_2>0$ or $T_4<0$ proves spectral instability, also in the presence of Jordan blocks. [Roberts, necessary second-trace condition](https://mathcs.holycross.edu/~groberts/Papers/EqualMass.pdf)

## All configurations with at least ten bodies

Rescale the planar positions to $p_i$ with $\sum p_i=0$ and $\sum|p_i|^2=n$. Write $r_{ij}=|p_i-p_j|$ in this section and $S_k=\sum_{i<j}r_{ij}^{-k}$. For equal unit masses at this scale the virial identity gives $\omega^2=S_1/n$ by taking the dot products of the central equations with $p_i$ and summing. The mass-normalized Hessian now has trace $2S_3$. Restoring angular velocity in the second trace gives $4S_3-(4n-6)\omega^2$. Hence it suffices to show

$$S_3-\big(1-3/(2n)\big)S_1>0.$$

The following geometric estimate holds for **every** centered set of $n\geq10$ distinct planar points at this normalization. Let

$$J_0(x)=\frac1{2\pi}\int_0^{2\pi}\cos(x\cos u)\,du,\qquad K(r)=\frac{23}{10}J_0(27r/10)+\frac{37}{40}J_0(23r/5).$$

For every $a$ and every finite family of planar vectors, $\sum_{i,j}J_0(a|p_i-p_j|)\geq0$. Indeed, average $|\sum_i\exp(ia p_i\cdot(\cos u,\sin u))|^2$ over $u$. Rotation invariance identifies each real summand with $J_0$. In particular $\sum_{i\ne j}K(r_{ij})\geq-nK(0)$, where $K(0)=129/40$.

For $r>0$, let $f_c(r)=r^{-3}-cr^{-1}$. The two scalar inequalities below have positive margins and are proved by the rational certificate described below.

| $c$ | $b$ | Pointwise inequality |
|---|---|---|
| $1$ | $7/10$ | $f_c(r)\geq b-311r^2/1000+K(r)$ |
| $17/20$ | $527/500$ | $f_c(r)\geq b-311r^2/1000+K(r)$ |

Set $t=10/n\in(0,1]$ and interpolate these inequalities linearly. Then $c=1-3/(2n)$ and $b(t)=(1-t)7/10+t(527/500)$. Since $\sum_{ij}r_{ij}^2=2n^2$, summing over ordered distinct pairs gives

$$\frac{2}{n^2}(S_3-cS_1)\geq (1-t/10)b(t)-622/1000-tK(0)/10.$$

The right side is concave in $t$. Its endpoint values are $39/500$ and $41/10000$, both positive. This proves the result uniformly over all $n\geq10$ and all shapes.

### Checking the two scalar inequalities

We have $|J_0|\leq1$ and $|J_0(x)-J_0(y)|\leq |x-y|$ directly from the integral. For all real $x$,

$$J_0(x)\leq\sum_{k=0}^{36}\frac{(-x^2/4)^k}{(k!)^2}.$$

To see the direction, start with $1-\cos x\geq0$. Integrating twice on $x\geq0$ successively gives the alternating cosine polynomial upper and lower bounds. Evenness covers negative $x$. The final positive term has degree 72. Averaging over the circle gives the displayed formula since the mean of $\cos^{2k}u$ is $\binom{2k}{k}/4^k$ by the binomial expansion of $(e^{iu}+e^{-iu})^{2k}$.

For $r\leq2/5$, $f_c(r)=(1-cr^2)/r^3\geq (1-c(2/5)^2)/(2/5)^3$. For $r\geq4$, use $f_c(r)\geq-c/4$, $K(r)\leq K(0)$ and $r^2\geq16$. On the intervening compact interval, the checker bisects exactly and uses the cosine-polynomial upper bound at each midpoint, enlarged by the Lipschitz bound times the half-width. On $[a,b]$ the other terms are bounded using $1/b^3-c/a+311a^2/1000$. All accepted intervals have a strictly positive lower margin. The two runs finish with 80 and 1,118 intervals, respectively. [Exact code](geometry.py)

## Five, six and seven bodies

Moczurad and Zgliczyński proved that the numbers of similarity classes, including identification under reflections and permutations, are respectively 5, 9 and 14. We use only these three counts as the classification input. The authors’ separate stability numerics motivated this test. Their published coordinate reports supply starting points, and the present checker proves existence and separation afresh. [Rigorous classification](https://doi.org/10.1007/s10569-019-9920-6) · [Authors’ planar reports](https://ww2.ii.uj.edu.pl/~zgliczyn/papers/cc-3d/rep-2d.zip) · [Earlier numerical stability study, section 8](https://arxiv.org/abs/2006.06768)

For each rounded center take the closed box of coordinate radius $10^{-8}$. Remove rotation freedom by fixing the penultimate body's $y$ coordinate to zero. Replace that component of $F$ with this coordinate. The omitted equation follows because $\sum_i q_i\times F_i=0$ identically by pair antisymmetry, and the fixed body's $x$ coordinate has a strictly positive lower bound. Summing $F_i=0$ also sets the center of mass to zero. Apart from the replaced row the Jacobian is $I+H$.

Let $x$ be the box center and $\rho=10^{-8}$. The checker computes a rational approximation $C$ to the inverse of the interval Jacobian's midpoint. For each row it verifies

$$|(CF(x))_i|+\rho\sum_j\sup_{y\text{ in the box}} |(I-CDF(y))_{ij}|<\rho.$$

Thus $y\mapsto y-CF(y)$ maps the box into itself and contracts in the maximum norm. Also $CDF(y)$ is invertible by the Neumann criterion, so $C$ is invertible. Its unique fixed point solves the reduced equations and therefore the full central equations. Intervals for $\sum_i|q_i|^2$ are disjoint within each $n$. A rotation, reflection or permutation preserves that sum, and fixing $\omega=1$ fixes scale. The boxes therefore represent the full number of inequivalent configurations in the classification.

The checker encloses $H$ throughout each box. It sums the diagonal to bound $\operatorname{tr}H$ and sums the squared entries to bound $\operatorname{tr}(H^2)$, using symmetry. Every reported configuration satisfies one of the strict trace inequalities. The weakest positive lower bound for $T_2$ exceeds $0.4845$. The negative upper bound for $T_4$ closest to zero is below $-0.8389$. All endpoints are calculated with outward-rounded integer arithmetic at scale $10^{12}$, exact rational elimination for the preconditioner, and integer square roots. [Independent root and trace checker](verify.py)

## Reproduce

Run `python3 -I geometry.py` and `python3 -I verify.py`. Both programs use only the standard library. They print the scalar-certificate results and one strict inequality for each of the 28 classes. The Newtonian problem for $n=8,9$ remains open here.
