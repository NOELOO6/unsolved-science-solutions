# Exact finite errors for constant absorption

Let $A=s-d/dx$, $s>0$, and $g\ne0$ be a smooth vector. Set
$$d\nu(\xi)=\frac{|\widehat g(\xi)|^2}{s^2+\xi^2}\,d\xi,\qquad z_0=-is,$$
using the unitary Fourier transform. Let $P_k$ be the real orthonormal polynomials for this measure, with positive leading coefficients, and $K_N(x,z)=\sum_{k=0}^N P_k(x)\overline{P_k(z)}$. The best degree-$n$ error and its residual polynomial are exactly
$$ e_n^2=1/K_{n+1}(z_0,z_0),\qquad q_*(x)=K_{n+1}(x,z_0)/K_{n+1}(z_0,z_0).$$
Indeed $q(x)=1-(s-ix)p(s-ix)$ ranges over precisely the degree-at-most-$n+1$ polynomials with $q(z_0)=1$. The squared solution error is $\int |q|^2d\nu$. Evaluation at $z_0$ in this finite-dimensional Hilbert space is represented by $K_{n+1}(\cdot,z_0)$, so Cauchy–Schwarz gives the bound and its unique minimizer. Dividing $1-q_*(x)$ by $s-ix$ recovers the optimal approximation polynomial. Here $L=D=1$ in the fixed-kernel test, so this is also exactly its Schur complement. This is the classical Christoffel minimization principle applied to the inverse-weighted source. The earlier criterion by determinacy of the source energy measure characterizes the limiting yes/no answer. These finite formulas give the error and the approximant at every order. [Earlier spectral criterion](https://github.com/NOELOO6/unsolved-science-solutions/blob/main/solutions/ARXM-30167/transport-krylov/SpectralCriterion.md) · [Simon on determinacy and Jacobi evaluation vectors](https://arxiv.org/abs/math-ph/9906008).

Fix a bandwidth $R>0$ and suppose $\widehat g$ is supported on $[-R,R]$. Write
$$t=s/R,\qquad \rho=t+\sqrt{1+t^2}>1.$$
For $N=n+1$ the Chebyshev trial residual $q(x)=T_N(x/R)/T_N(-it)$ yields
$$ e_n\le\frac{2\|A^{-1}g\|}{\rho^N-\rho^{-N}}.$$
Indeed $|T_N|\le1$ on $[-1,1]$ and $2T_N(-it)=(-i\rho)^N+(i/\rho)^N$. Its absolute value is at least $\rho^N-\rho^{-N}$. This improves the generic geometric factor for this band to $\rho^{-1}$.

This factor is **sharp even for one fixed source**, independent of $n$. Choose $\widehat g$ with squared modulus $(s^2+\xi^2)/(\pi\sqrt{R^2-\xi^2})$ on the band and zero outside. This integrable density defines a nonzero smooth vector. Its inverse-weighted measure is the arcsine probability distribution. Thus $P_0=1$, $P_k=\sqrt2 T_k(\xi/R)$ for $k\ge1$, and exactly
$$ e_n^{-2}=1+\tfrac12\sum_{k=1}^{n+1}\left(\rho^{2k}+\rho^{-2k}+2(-1)^k\right).$$
In particular $e_{n+1}/e_n\to\rho^{-1}$. A bounded invertible gauge change to variable absorption preserves this geometric rate in the sense $e_n^{1/n}\to\rho^{-1}$, since it multiplies errors above and below by fixed constants. The general-coefficient test of the main manuscript does not need such a gauge.
