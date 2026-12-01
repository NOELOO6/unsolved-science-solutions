# The maximum characteristic height

Let $P_n$ denote the polynomial with $b_j=-1$ for every $j$. The coefficient expansion in the main manuscript shows that this single word attains the largest absolute coefficient at each degree among all ternary words. Write $\tau_n=\max_k[z^k]P_n(z)$. We obtain the asymptotic in Conjecture 4.22 and determine the oscillation described in Remark 4.23. [Chan et al., §4.2](https://arxiv.org/abs/1907.10677)

## A transfer matrix

The determinant recurrence gives
$$\sum_{n\ge0}P_n(z)x^n=\frac{1-x}{1-(2+z)x+zx^2}.$$
Hence $P_n(1)=F_{2n+1}$ with $F_1=F_2=1$. Put
$$\lambda_\pm(z)=\tfrac12(z+2\pm\sqrt{z^2+4}),\qquad
A(z)=\frac{\lambda_+(z)-1}{\lambda_+(z)-\lambda_-(z)}.$$
Then $P_n=A\lambda_+^n+(1-A)\lambda_-^n$ by the recurrence and the initial polynomials $1,1+z$. The same initial conditions and Cayley–Hamilton give $P_n=(M^n)_{11}$, with
$$M(z)=\begin{pmatrix}1+z&1\\1&1\end{pmatrix}.$$
For $z=e^{i\theta}$ off any fixed neighborhood of $1$, the entrywise absolute matrix has spectral radius uniformly smaller than $\lambda_+(1)$. Indeed its top left entry is $|1+z|<2$, and the larger eigenvalue of the real symmetric matrix is strictly increasing in this entry. Its spectral norm is that eigenvalue. Thus the normalized Fourier integral over the complementary arc is exponentially small.

## Expansion near the mean

Use $K(u)=\log(\lambda_+(e^u)/\lambda_+(1))$ and $L(u)=\log(A(e^u)/A(1))$. They are analytic near zero, and $P_n(e^u)/P_n(1)=\exp(nK(u)+L(u))(1+O(\rho^n))$ uniformly on a small complex disk for some $\rho<1$. Write
$$a=K'(0)=\tfrac12-\tfrac{\sqrt5}{10},\quad v=K''(0)=\tfrac{3\sqrt5}{25},\quad w=K'''(0)=\tfrac{11\sqrt5}{125},\quad q=K''''(0)=-\tfrac{3\sqrt5}{125},$$
$$c=L'(0)=\tfrac{\sqrt5-1}{5},\qquad d=L''(0)=\tfrac{-8+4\sqrt5}{25}.$$
These values follow using $R=z/\sqrt{z^2+4}$, $t=\operatorname{arsinh}(z/2)$ and $S=e^t/(1+e^t)$. In these variables $D=z\,d/dz=R(1-R^2)\partial_R+RS(1-S)\partial_S$, $D\log\lambda_+=RS$, and $D\log A=R-R^2$. Apply $D$ successively and substitute $R=1/\sqrt5$ and $S=(\sqrt5-1)/2$.

Let $p_{n,k}=[z^k]P_n/P_n(1)$, $y=\sqrt{nv}\,\theta$ and $x=(k-na)/\sqrt{nv}$. Fourier inversion gives, uniformly in integer $k$,
$$\sqrt{2\pi nv}\,p_{n,k}=e^{-x^2/2}+O(n^{-1/2}).$$
Indeed, after removal of the linear phase, the rescaled integrand differs from $e^{-y^2/2}$ in integral norm by $O(n^{-1/2})$. On $|y|\le n^{1/20}$ this follows by Taylor expansion of $K,L$ with polynomially weighted Gaussian error. Outside this interval the small arc is dominated by $O(e^{-y^2/4})$, since $v>0$, and the complementary arc has the exponential bound above. A nearest integer to $na$ has limiting normalized mass one, so every mode has $x=o(1)$.

For the first difference insert $e^{-i\theta}-1$ in the same integral. Its leading factor is $-iy/\sqrt{nv}$ and the integrated remainder is $O(n^{-1})$, uniformly in $k$. Differentiating the Gaussian transform yields
$$\sqrt{2\pi nv}(p_{n,k+1}-p_{n,k})=-\frac{x}{\sqrt{nv}}e^{-x^2/2}+O(n^{-1}).$$
At a mode the forward difference is nonpositive and the preceding difference nonnegative. Substitution at $x$ and $x-1/\sqrt{nv}$ gives $|x|=O(n^{-1/2})$. Thus all modal offsets $\delta=k-na$ remain bounded.

For bounded $\delta$ the first terms of the exponent after $-y^2/2$ are
$$\frac{i}{\sqrt n}\left(\frac{(c-\delta)y}{\sqrt v}-\frac{wy^3}{6v^{3/2}}\right)
+\frac1n\left(-\frac{dy^2}{2v}+\frac{qy^4}{24v^2}\right).$$
Expand the exponential through order $n^{-3/2}$ on the central interval. The terms of orders $n^{-1/2}$ and $n^{-3/2}$ are odd and integrate to zero. Taylor remainders integrate to $O(n^{-2})$, bounded by $n^{-2}$ times finitely many Gaussian polynomial moments, uniformly for $\delta$ in a fixed bounded set. The even Gaussian moments $1,3,15$ of orders $2,4,6$ give
$$\sqrt{2\pi nv}\,p_{n,k}=
1+\frac1n\left(\frac{q}{8v^2}-\frac{5w^2}{24v^3}-\frac{d}{2v}
-\frac{(c-\delta)^2}{2v}+\frac{(c-\delta)w}{2v^2}\right)+O(n^{-2}).$$

## Peak and oscillation

Complete the square and put
$$s=c-\frac{w}{2v}=-\frac{17}{30}+\frac{\sqrt5}{5},\qquad
J=\frac{q}{8v^2}-\frac{w^2}{12v^3}-\frac{d}{2v}=-\frac23+\frac{487\sqrt5}{3240}.$$
The preceding coefficient of $1/n$ becomes $J-(\delta-s)^2/(2v)$. Rounding $na+s$ gives a lower bound for the peak. For the upper bound apply the same expansion to a true mode, whose offset is bounded, and minimize the squared distance over integers. With $\|t\|_{\mathbb Z}$ denoting distance to the nearest integer,
$$\tau_n=\frac{F_{2n+1}}{\sqrt{2\pi nv}}\left(1+\frac{J-\|na+s\|_{\mathbb Z}^2/(2v)}n+O(n^{-2})\right).$$
In particular $\tau_n\sim C F_{2n+1}/\sqrt{n+1}$ with $C=\sqrt{5\sqrt5/(6\pi)}$. For the plotted error with this exact constant,
$$(n+1)\left(\frac{C F_{2n+1}}{\sqrt{n+1}\,\tau_n}-1\right)=B+\frac{\|na+s\|_{\mathbb Z}^2}{2v}+O(n^{-1}),\qquad B=-\tfrac12-J.$$
As $a$ is irrational, the fractional parts of $na+s$ are equidistributed. For every nonzero integer frequency the exponential average is a bounded geometric sum divided by its length, so Weyl's criterion applies. The limiting distribution of the displayed error has support $[B,B+1/(8v)]$ and cumulative probability $\sqrt{8v(t-B)}$ there, extended by zero to the left and one to the right. This follows by measuring the two subintervals within distance $\sqrt{2v(t-B)}$ of an integer.
