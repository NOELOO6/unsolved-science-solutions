# Step sizes for relaxed greedy approximation

Questions 1 and 2 in García's review ask whether changing the relaxation schedule can improve the Hilbert-space estimate $2/\sqrt m$. For Question 1, every power step $m^{-\alpha}$ with $\alpha>1$ fails to converge on some fixed finite-dimensional example. For Question 2 the schedule **$h(m)=m+1$ gives the stronger bound $1/\sqrt m$ for every $m$**. The exponent $1/2$ is optimal uniformly for any schedule. We also characterize which convex relaxation schedules converge on every admissible input. [García, §3, Questions 1–2](https://doi.org/10.1186/s13660-025-03254-1) · [DeVore on greedy and nonlinear approximation](https://people.math.sc.edu/devore/publications/nlacta.pdf)

## Model and criterion for convergence

Take the paper's real Hilbert space, symmetric unit dictionary $D$ with dense linear span, and $f$ in the closed absolutely convex hull $A_1(D)$. At the first step use the pure greedy projection $T_1=\langle f,d_1\rangle d_1$. For $m\ge2$, let $d_m$ maximize $\langle f-T_{m-1},d\rangle$ and put
$$T_m=(1-\beta_m)T_{m-1}+\beta_m d_m,\qquad 0\le\beta_m\le1.$$
As in the source, maximizers are assumed to exist at the iterates. All bounds allow arbitrary choices at ties. Since $D$ is symmetric and $f\in A_1(D)$, any residual $e$ and a maximizing atom $d$ satisfy $\langle e,f-d\rangle\le0$.

**Theorem.** Convergence $T_m\to f$ for every such $D,f$ and every tie choice holds if and only if $\beta_m\to0$ and $\sum_{m\ge2}\beta_m=\infty$.

For sufficiency write $a_m=\|f-T_m\|^2$. Expanding the residual as $(1-\beta_m)(f-T_{m-1})+\beta_m(f-d_m)$ and using the greedy inner-product inequality gives
$$a_m\le(1-\beta_m)^2 a_{m-1}+4\beta_m^2
\le(1-\beta_m)a_{m-1}+4\beta_m^2.$$
For any $\epsilon>0$ the last term is at most $\epsilon\beta_m$ eventually. Iterating from that point bounds $a_m$ by $\epsilon$ plus an initial constant times $\prod(1-\beta_j)$, which tends to zero because the sum diverges.

For necessity, take $f=0$. If the iterates converge, the recurrence gives $\beta_m=\|T_m-(1-\beta_m)T_{m-1}\|\to0$. Now suppose instead that the sum is finite. Choose $M\ge1$ with $\sum_{m>M}\beta_m<1/2$ and set $N=4M$. Use the signed coordinate dictionary in $\mathbb R^N$ and the fixed input with every coordinate $1/N$. It lies in $A_1(D)$. After $M$ steps at most $M$ coordinates have been selected, so the untouched coordinates carry at least $3/4$ of the target's $\ell^1$ mass. They carry zero mass in the iterate at this time. Each future convex update adds at most $\beta_m$ to their total absolute mass. Hence at every later time the $\ell^1$ error on these coordinates exceeds $1/4$. Cauchy–Schwarz gives a permanent Hilbert-norm error greater than $1/(4\sqrt N)$. This is one fixed input per summable schedule and proves the negative answer to Question 1 even with input-dependent rate constants.

## A sharper explicit bound for $h(m)=m+1$

Put $v_m=(m+1)(f-T_m)$ and $t=\|f\|\le1$. Then $v_m=v_{m-1}+f-d_m$ for $m\ge2$. Subtracting $f$ before taking squared norms gives
$$\|v_m-f\|^2-\|v_{m-1}-f\|^2
=2\langle v_{m-1},f-d_m\rangle+1-t^2\le1-t^2.$$
The source's pure-greedy initialization gives $v_1-f=f-2\langle f,d_1\rangle d_1$, a reflection of $f$ with norm $t$. Summing and using the triangle inequality yields the data-dependent estimate
$$\|f-T_m\|\le\frac{t+\sqrt{(m-1)-(m-2)t^2}}{m+1}.$$
For $m\ge3$ apply Cauchy–Schwarz to $(\sqrt{m-2}\,t,\sqrt{m-1-(m-2)t^2})$ against $(1/\sqrt{m-2},1)$. The numerator is at most $(m-1)/\sqrt{m-2}$. The identity $(m+1)(m-2)-(m-1)^2=m-3\ge0$ now gives the stronger bound $1/\sqrt{m+1}$ at all these steps. At $m=2$ the displayed data-dependent estimate gives $2/3<1/\sqrt2$, and at $m=1$ an orthogonal projection leaves error at most $\|f\|\le1$. This proves the asserted $1/\sqrt m$ for every $m$.

## A sharp obstruction on the exponent

For any $m\ge1$ take $2m$ equal positive coordinates of size $1/(2m)$ in the signed coordinate dictionary of $\ell^2$. Every $m$-step iterate has support of size at most $m$, irrespective of its coefficients, so its squared error is at least $m/(2m)^2=1/(4m)$. This also holds for unrestricted best $m$-term approximation. Keeping any $m$ of the coordinates attains this particular lower bound. Thus a change in $h$ cannot give a uniform $o(m^{-1/2})$ rate on the class. This elementary sparsity bound and the stronger fixed-input obstruction above answer different quantifiers.

The Lean file checks the shifted-residual energy identity in a real inner-product space, its sign under the greedy hypothesis, the initialization by reflection and the scalar inequality used for the tail mass. The convergence criterion, minimax argument and final constant are derived above. [Lean certificate](GreedyEnergy.lean)
