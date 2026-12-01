# Sharp curvature-dependent Hermite–Hadamard and Simpson constants

For a smooth convex function on an interval, Simić asks for the least coefficient $\alpha$ in
$$ I(f)\le N_\alpha(f)= f(c)+\alpha [f(a)+f(b)-2f(c)],\qquad
 I(f)=\frac1{b-a}\int_a^b f,\quad c=(a+b)/2. $$
The unrestricted smooth coefficient $1/4$ is known and was formally checked by Zejzz. We determine what happens with bounded curvature, with concave or convex curvature, and at every fixed polynomial degree. We also obtain the sharp error constant in Simić’s Theorem 2.9. [Original paper, Theorems 2.6–2.9](https://arxiv.org/abs/1611.01905) · [Earlier smooth-class verification](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30188/zejzz-smooth-bullen-sharpness.json)

Two special cases give the size of the refinements. For convex functions with **concave second derivative**, the optimal upper coefficient is $3/16$, improving the $1/4$ in Corollary 2.8. For convex or concave second derivative the sharp coefficient of the second-derivative midpoint gap in the Simpson error is **$4/2187$**, improving $1/324$. For convex polynomials of degree at most $n$, rational symmetric matrix pencils give the exact extremum, and its distance from $1/4$ is of order $1/n$. [Polynomial theorem and proof](POLYNOMIALS.md)

## A curvature quotient

Write $D=f(a)+f(b)-2f(c)$. For nonaffine convex functions $D>0$, so optimal lower and upper coefficients are the infimum and supremum of $(I(f)-f(c))/D$. Affine changes of interval and symmetrization about the midpoint preserve this quotient. Normalize to $[0,1]$. With $u(t)=\min(t,1-t)$, the functions $(x-t)_+$ have midpoint gap $u(t)$ and integral-minus-midpoint $u(t)^2/2$. Integrating against the second derivative represents $f$ up to an affine function. With
$$ g(x)=\tfrac12\{f''(x/2)+f''(1-x/2)\},\qquad 0\le x\le1, $$
where $x=1$ corresponds to the midpoint, we obtain
$$ 4\frac{I(f)-f(c)}D=\frac{\int_0^1 x^2g(x)\,dx}{\int_0^1 xg(x)\,dx}.\tag{1} $$
All extrema below are attained or approached by symmetric functions, obtained by integrating the prescribed curvature twice. Continuous convex or concave piecewise-linear curvature can be smoothed while preserving the shape on the interval: extend its endpoint slopes linearly and convolve with an even positive smooth kernel. For bounded-curvature constraints one can first move the values slightly towards the interior of the permitted range. This preserves limits of the quotients. The box-only step functions can be smoothed by monotone transitions within the box.

## Positive curvature bounded above and below

Suppose $m\le f''\le M$ with $0<m\le M$ and set $\kappa=M/m$. Write $y=4\alpha$. The optimal upper endpoint is the unique root in $(0,1)$ of
$$ 2-3y+(1-1/\kappa)y^3=0, $$
and the optimal lower endpoint is the unique root of
$$ 2-3y-(\kappa-1)y^3=0. $$
Indeed $\int x(x-y)g(x)\,dx$ is maximized by taking $g=m$ below $y$ and $g=M$ above it. Switching those choices minimizes it. Integration gives the two displayed cubics, after multiplication by $6/M$ or $6/m$. Each is strictly decreasing on $(0,1)$ and changes sign. The extremal steps and smooth approximation establish both directions. Constant curvature gives $\alpha=1/6$.

## Additional curvature shape constraints

For a concave nonnegative $f''$, its symmetrization $g$ in (1) is concave and nondecreasing. Weighting the measure $x\,dx$ with a nondecreasing function increases its mean, by integrating $(x-x')(g(x)-g(x'))\ge0$ over two independent copies. Hence the lower coefficient is $1/6$, attained with constant curvature. A convex $f''$ gives a nonincreasing convex $g$, and the same argument gives the optimal upper coefficient $1/6$.

For the other endpoints, when $m<M$ the exact answers are as follows.

| Curvature shape and bound | Sharp coefficient | Equation for $h\in(0,1]$ |
| --- | --- | --- |
| Concave $f''$, optimal upper | $3h/16$ | $8-9h+(1-m/M)h^3=0$ |
| Convex $f''$, optimal lower | $3h/16$ | $8-9h-(M/m-1)h^3=0$ |

To prove the first row, every nondecreasing concave piecewise-linear $g$ in $[m,M]$ is a convex combination of constants $m,M$ and the profiles $m+(M-m)\min(x/h,1)$, $0<h\le1$. Indeed the downward jumps of its slopes give nonnegative coefficients of $\min(x,h)$, the terminal slope supplies the $h=1$ term, and the total increase is $g(1)-g(0)$. The unused mass gives the two constants. Concave continuous profiles are uniform limits of their linear interpolants. A quotient of positive linear functionals on a convex combination is a weighted average of the corresponding quotients.

For a profile set $q=1-m/M$. Its ratio in (1) is $(4-qh^3)/(6-2qh^2)$. The derivative has the sign of $8-9h+qh^3$, positive before its unique zero and negative afterwards. At that zero the ratio is $3h/4$ (use the ratio of numerator and denominator derivatives). By reversing heights, the nonincreasing convex profiles are $m+(M-m)(1-x/h)_+$, whose ratio is $(4+kh^3)/(6+2kh^2)$ with $k=M/m-1$. Its derivative has the sign of $9h-8+kh^3$, giving the second row. The profile argument and smooth approximations prove sharpness. Unbounded contrast follows by letting $m/M\downarrow0$, or adding arbitrarily small positive constant curvature. This gives upper $3/16$ for all concave nonnegative curvatures, and lower zero for convex nonnegative curvatures. For $m=M$ both rows reduce to $1/6$ by the constant-curvature case.

## The exact Simpson-error constant and near equality

Let $E=N_{1/6}(f)-I(f)$. For $f''$ convex and $f$ smooth, set $\mu(dt)=f^{(4)}(t)\,dt\ge0$ on $[0,1]$. Cubics contribute zero both to $E$ and to $D_2=f''(0)+f''(1)-2f''(1/2)$. Representing $f$ modulo cubics by an integral of $(x-t)_+^3/6$ gives
$$ D_2=\int u\,d\mu,\qquad E=\int\frac{u^3(2-3u)}{72}\,d\mu. $$
For $t\ge1/2$ these identities follow by direct endpoint and integral evaluation. Reflection gives the other half since a reflected cubic hinge differs from the opposite hinge by a cubic polynomial. Thus $0\le E\le (4/2187)D_2$. Concave $f''$ gives the reversed signs by applying the result to $-f$. In an arbitrary interval the right side is multiplied by $(b-a)^2$.

More precisely the deficit satisfies the identity
$$ \frac4{2187}D_2-E =
 \int \frac{u(u-4/9)^2(3u+2/3)}{72}\,d\mu. $$
The extremal fourth-derivative mass is located at $t=4/9$ and $5/9$. Positive smooth approximate point masses there show sharpness even for $C^\infty$ convex $f$ with convex second derivative. For concave second derivative add a sufficiently large positive constant to the curvature after changing sign, which leaves both error quantities unchanged. The identity also bounds the weighted mass of near-extremizers away from those locations.

The [Lean certificate](CurvatureConstants.lean) checks the profile algebra and sharp Simpson deficit factorization. The [exact checker](check.py) evaluates curvature profiles, polynomial pencils and the Simpson kernels using rational arithmetic.
