# Directional subgradients, three perturbation metrics, and oscillating Hessians

At one differentiability point of a continuous convex function on real $\ell^2$, **no nonzero direction has a nonempty norm limit of subdifferentials**. For this same function the lower limit is empty on every ray, the upper limit contains zero on every finitely supported nonzero ray, and the upper limit is empty on a residual set of directions. An exact criterion below classifies every other ray. Small perturbations behave differently in uniform distance, in the Lipschitz seminorm, and in the specific inequality (13) asked in the source. We also give a twice Fréchet differentiable strongly convex function whose Hessian fails to converge along every ray, answering the second-order question including in the plane.

The problem uses norm Painlevé–Kuratowski limits, equation (3) of D. Zagrodny (2018). For sets $A_t$, a point belongs to the lower limit when its distance from $A_t$ tends to zero, and to the upper limit when the lower limit of that distance is zero. Equality of two empty sets qualifies as existence in that definition. The source's final question about **unequal** set limits on an open set remains open here, as do the Klee and Alexandrov problems. The earlier registry audit illustrates escape on one ray. It supplies neither the all-ray conclusion nor the simultaneous upper/lower classification below. [Source, §§2–3](https://doi.org/10.1007/s10957-018-1323-4) · [Earlier audit, #3099](https://github.com/Okidoki9903/unsolved-science/pull/3099)

## The escape mechanism

Let $(d_n,b_n)$ be positive, converge to $(0,0)$, have distinct $b_n$, and satisfy $\sum d_n^2=\infty$ and $b_n/d_n\to0$. Use the unit coordinate vectors $e_n$ and set
\[
 F(x)=\max\{0,\ \sup_n (x_n+d_n\|x\|-b_n)\}.
\]
It is convex and $(1+\sup d_n)$-Lipschitz. For fixed $w$, $F(tw)/t\to0$ as $t\downarrow0$. Indeed, each fixed finite head of branches is eventually negative and the tail slopes $w_n+d_n\|w\|$ converge to zero. Applying the same argument to $-w$ gives the Gâteaux derivative zero and $\partial F(0)=\{0\}$.

Fix $w\ne0$. Infinitely many $n$ satisfy $w_n\ge-d_n\|w\|/2$, since the reverse strict inequality eventually would contradict square summability of $w$. Thus $F(tw)>0$ for every $t>0$. At each such point only finitely many branches can be maximal. The tail values tend to zero; uniform Lipschitz bounds for all branches and continuity of $F$ preserve a strict gap in some neighborhood. The local finite maximum rule gives, with $I(t)$ the active indices,
\[
 \partial F(tw)=\operatorname{conv}\{e_n+d_n u:n\in I(t)\},\qquad u=w/\|w\|.
\]
As $t\downarrow0$ all active indices escape every finite set. Every pair of branches on the ray is a pair of lines with distinct intercepts and hence ties at most once. Outside a countable set of $t$, there is just one gradient, whose norm differs from one by at most $\max_{I(t)}d_n\to0$.

Any strong limit $p$ of subgradients at $t_jw\to0$ belongs to $\partial F(0)$ by passing to the limit in the defining subgradient inequality. Consequently zero is the sole candidate. For each convex combination of $k=|I(t)|$ distinct unit coordinate vectors its squared norm is the sum of the squared weights. Its minimum is $1/k$ by Cauchy–Schwarz, attained with equal weights. Adding the corresponding convex average of $d_nu$ changes its norm by at most $D(t)=\max_{I(t)}d_n$. This proves
\[
 \big|d(0,\partial F(tw))-|I(t)|^{-1/2}\big|\le D(t)\to0.
\]
There are unique-branch times arbitrarily close to zero. The norm lower set is therefore empty on **every** nonzero ray. The norm upper set is $\{0\}$ exactly when there are times tending to zero with $|I(t)|\to\infty$; otherwise it is empty. This also distinguishes weak escape from genuine failure of equality in (3).

## One explicit choice and its two dense sets

Write $a_j=2^{-j}$ for $j=1,2,\ldots$. Enumerate in descending first coordinate all vertices $(a_j,a_j^2)$ and, in the open chord from $(a_{j+1},a_{j+1}^2)$ to $(a_j,a_j^2)$, its $4^j$ equally spaced interior points. The resulting points are $(d_n,b_n)$. Their intercepts are strictly decreasing. On chord $j$, $d_n\ge a_j/2$ and $b_n/d_n\le 2a_j$, so each open chord contributes at least $1/4$ to $\sum d_n^2$.

Put $T_j=a_j+a_{j+1}$. On chord $j$, $T_jd-b=a_ja_{j+1}$. At any vertex of abscissa $v$ the gap below that height is $(v-a_j)(v-a_{j+1})$, strictly positive except at the two endpoints. Linearity gives strict gaps at every interior point of every other chord. For a finitely supported $w\ne0$, all sufficiently late chords avoid its support and the finitely many branches on the support are strictly negative for all small $t$. At $t=T_j/\|w\|$ the active set thus has size $4^j+2$ for all large $j$. Its upper limit is $\{0\}$ while its lower limit is empty. Such directions are dense.

For a triple of distinct indices to tie at any time, the ray slopes $w_i+d_i\|w\|$ and their intercepts must satisfy the three-point collinearity equation. Eliminating $t$ gives $L(w)+c\|w\|=0$ for a fixed scalar $c$ and a nonzero continuous linear functional $L$ (a coordinate coefficient is a difference of distinct $b_i$). The zero set is closed with empty interior. For $c=0$ this is a hyperplane. For $c\ne0$, in any putative open ball move its center by a small vector orthogonal to both the center and the Riesz representative of $L$. This preserves $L$ and changes the norm. Outside the countable union of these closed sets no triple ties. There $|I(t)|\le2$ at all times and both norm limits are empty.

## Perturbations

* **Equation (13).** Let $f$ be finite continuous convex on a real normed space, fix $x$, and take a Lipschitz constant $L>0$ on a ball about $x$. Define
  \[
  g(y)=\max\{f(y)-f(x),\,f(2x-y)-f(x),\, L\|y-x\|\}.
  \]
  The function is finite continuous convex with $g(x)=0$. Convexity at the midpoint gives $f(2x-y)-f(x)\ge f(x)-f(y)$, hence $g(y)\ge|f(y)-f(x)|$ globally. This gives (13) with zero error. On the chosen ball $g(y)=L\|y-x\|$. Along every nonzero ray its subdifferential is eventually the fixed set of norming functionals multiplied by $L$, a singleton in Hilbert space. In particular one can keep the prescribed direction itself. This statement concerns the globally finite continuous formulation; extended-valued functions need separate domain conventions in (13).
* **Uniform distance.** For any $\eta>0$ and $p\in\partial f(x)$ take $g(y)=\max\{f(y), f(x)+\eta+\langle p,y-x\rangle\}$. The supporting plane gives $0\le g-f\le\eta$ everywhere, and continuity gives an open ball about $x$ on which $g$ is affine. All directional subdifferentials there converge to $\{p\}$.
* **Lipschitz distance.** For the example above, let $G$ be convex with $G-F$ Lipschitz of constant $\epsilon<1/2$. Every element of $\partial G(0)$ has norm at most $\epsilon$. At any unique-branch time all elements of $\partial G(tw)$ lie within $\epsilon$ of $\nabla F(tw)$. Both facts follow by bounding directional derivatives in every unit direction by those of $F$ plus $\epsilon$. Along unique-branch times the subgradients of $G$ have norm at least $1-\epsilon-o(1)$. Any strong cluster point at the origin must belong to $\partial G(0)$. The strict gap shows that every nonzero ray still has empty lower limit.

## Hessians

On any nonzero real Hilbert space let $r=\|x\|$ and $h(x)=\psi(r)$, where $\psi(0)=\psi'(0)=0$ and $\psi''(s)=2+\sin(1/s)$ for $s>0$ (integrate twice from zero). Substitution $v=1/s$ and integration by parts give $|\int_0^r\sin(1/s)\,ds|\le2r^2$, so $\psi'(r)=2r+O(r^2)$. The gradient equals $\psi'(r)x/r$ away from zero and is zero at the origin. Its Fréchet derivative at zero is $2I$. At $x=ru$, with $P_u$ the orthogonal projection onto the unit vector $u$, the Hessian is
\[
 Hh(ru)=(2+\sin(1/r))P_u+(\psi'(r)/r)(I-P_u).
\]
Both coefficients lie in $[1,3]$, so restriction to each line gives global strong convexity with modulus one and a globally 3-Lipschitz gradient. Along each fixed ray the Hessian applied to $u$ alternates between $3u$ and $u$ at reciprocal radii $\pi/2+2\pi k$ and $3\pi/2+2\pi k$. Even strong-operator convergence fails. This answers the Hessian existence question by an elementary example, including existence of the Hessian at the origin itself.

## Verification

Directional.lean checks the chord support identities, positive gap, the uniform-versus-Lipschitz separation arithmetic, and the midpoint inequality. The standard-library checker uses rational arithmetic to enumerate finite chord envelopes and certify all active points for a finite set of knots. The infinite-dimensional limit, residual-set and Hessian arguments are the proofs above.
