# The stationary law, tail coefficient, and speed

Let $V$ be the backward branching chain: from $v$ take the number of failures before the $(v+1)$-st success at a fresh site. For the forward variable $U(j)$, the arrow-word events $\{U(j)\le v\}$ and $\{V(v)\ge j\}$ agree for $j\ge1$. This gives the iterated duality
$$P_j(U_n=0)=P_0(V_n\ge j).$$
Indeed, the one-step kernel identity with kernel $\mathbf1_{j\le v}$ iterates by matrix multiplication (or use independent stacks in reverse order); zero is absorbing for the forward chain. In the transient regime $\delta>1$, the backward chain from zero converges to its stationary law $\pi$. Therefore $h(j)=\pi([j,\infty))$, where $h$ is the determinant expression of the main proof. In particular $\pi(j)=h(j)-h(j+1)$ for $j\ge0$.

For $\delta>2$, sum the series over $j\ge1$:
$$
E_\pi V=\sum_{r=0}^{M-1}c_r[z^r]\sum_{k\ge0} w_k(t+k-1),
\qquad
v_{\rm walk}=(1+2E_\pi V)^{-1}.\tag{1}
$$
This geometric sum uses $z_k/(1-z_k)=t+k-1$. Exchanging the sums and derivatives is justified on a small disk by $\sum_{j\ge1}|z_k|^j=O(1+k)$ and $w_k=O((1+k)^{-\delta})$. The speed identity is the usual count of backward steps per advanced site. Thus (1) evaluates the speed using only the finite input word law. For $1<\delta\le2$ the speed is zero. The same formulas by reflection apply to left transience. The matrix and probabilities are real analytic in the word probabilities inside the transience region, and the speed is real analytic inside the ballistic region: the bounds in the main proof persist locally for complex word weights of total one with $\Re\delta>1$ (or $>2$). [Basdevant–Singh](https://arxiv.org/abs/math/0611580) · [General signed-cookie setting](https://arxiv.org/abs/0801.1924)

There is an explicit leading constant for the entire stationary tail. Set
$$R(T)=E[(T-1)^Y(T+1)^{M-Y}]=\prod_{i=1}^{M}(T-\rho_i),\qquad
C(z)=\Gamma(t)^M\big/\prod_i\Gamma(t-\rho_i).$$
Then $w_k=\big(\prod_i(t-\rho_i)_k\big)/(t)_k^M$, where $(b)_k=b(b+1)\cdots(b+k-1)$. The gamma quotient and Stirling's formula yield $w_k=C(z)k^{-\delta}(1+O(1/k))$ uniformly near zero; the sum of the roots is $\delta$. Shrink the disk if necessary: $R(1+i)>0$ for all nonnegative integers $i$ by weak ellipticity, and hence none of these gamma denominators is singular near $z=0$.

It follows that
$$\lim_{j\to\infty} j^{\delta-1}\,h(j)=\Gamma(\delta-1)\sum_{r=0}^{M-1}c_r[z^r]C(z)>0.\tag{2}$$
Indeed in $H_z(j)$ the scales $k/j\to x\in(0,\infty)$ give $z_k^j\to e^{-1/x}$ and the limiting integral $\int_0^\infty x^{-\delta}e^{-1/x}dx=\Gamma(\delta-1)$. Uniform domination at small $k/j$ follows from $|z_k|^j\le C\exp[-c j/(1+k)]$ locally in $z$; at large $k/j$ use $\delta>1$. The convergence is locally uniform so Taylor coefficients converge. Finally $H_0(j)>0$ (here the subscript denotes the seed $z=0$) and is harmonic for $j\ge M$. On the finite lower boundary $0\le j<M$, $h(j)>0$, so $h\ge b H_0$ there for some $b>0$. Both functions decay at infinity. The maximum principle extends this inequality to all $j$, proving strict positivity in (2).
