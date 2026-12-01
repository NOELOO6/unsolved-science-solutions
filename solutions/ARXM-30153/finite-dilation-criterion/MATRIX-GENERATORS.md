# One Lyapunov test and the exact constant for every two-dimensional complex generator

For $p=2$ and $T(t)=e^{-tA}$ on a finite-dimensional Hilbert space, all triangular arrays in the main theorem can be replaced by **one** semidefinite feasibility test for each proposed constant $C\ge1$:
$$I\preceq G\preceq C^2 I,\qquad A^*G+GA\succeq0.$$
A dual test directly in terms of $A$ is
$$\operatorname{tr}(AZ+ZA^*)_-\ \le C^2\operatorname{tr}(AZ+ZA^*)_+
\quad\hbox{for all }Z\succeq0,$$
where the traces are those of the positive and negative spectral parts. The smallest passing $C$ is exactly the least positive isometric dilation norm product. Below we evaluate it in closed form for **every** $2\times2$ complex matrix. Similarity to a contraction and Hilbert dilation are classical, as is the Lyapunov inequality for dissipativity in an equivalent inner product. [Similarity and Hilbert semigroups](https://arxiv.org/abs/2509.01007) · [Dilation characterizations](https://www.sciencedirect.com/science/article/abs/pii/S0022247X23006108)

To see equality of constants, start with the positive isometric group dilation $(U,J,Q)$ of the main result and set $K=\overline{\operatorname{span}}\{U(s)Jx:s\ge0\}$. On $K$, $QU(t)=T(t)Q$ for $t\ge0$, first on generators and then by continuity. The quotient by $K\cap\ker Q$ is a Hilbert space carrying an induced contraction semigroup. Its induced map $S$ to the original space is onto with inverse $x\mapsto[Jx]$ since $QJ=I$, so its similarity condition number is at most $\|Q\|\|J\|$. Conversely a similarity to contractions gives a unitary group dilation by the continuous Sz.-Nagy theorem; the necessary finite tests of the main result followed by the positive isometric construction preserve its norm product. A contraction in the $G$ norm for all $t$ is equivalent to the Lyapunov condition by differentiating $T(t)^*GT(t)$, and scaling $G$ gives the stated interval. For the dual assertion separate the compact convex image of $[I,C^2I]$ under $G\mapsto A^*G+GA$ from the positive cone if they are disjoint. A strict separating functional is some $Z\succeq0$ with negative maximum pairing on the compact image. Cyclicity of trace gives the maximand $\operatorname{tr}(G H)$ with $H=AZ+ZA^*$. Its maximum is $C^2\operatorname{tr}H_+-\operatorname{tr}H_-$, attained by putting eigenvalue $C^2$ on the positive spectral space and $1$ on its orthogonal complement.

## Closed form in dimension two

Take a unitary Schur form
$$ A=\begin{pmatrix}a+i\omega_1&m\\0&b+i\omega_2\end{pmatrix},\qquad m\ge0.$$
A diagonal phase change makes the off-diagonal entry real. If $a<0$ or $b<0$, the semigroup is unbounded, hence the constant is infinite. Otherwise put $\Delta=\omega_2-\omega_1$ and $D=\sqrt{m^2+(b-a)^2+\Delta^2}$. The optimum is $1$ for $m\le2\sqrt{ab}$. In the remaining case let
$$r_* = \frac{m^2-4ab}{mD+2\sqrt{ab}\sqrt{(a+b)^2+\Delta^2}},\qquad
C_* = \sqrt{\frac{1+r_*}{1-r_*}}.$$
Interpret $r_*=1$ as infinity. In particular a nontrivial undamped Jordan block has no dilation, while a repeated eigenvalue with positive damping $a$ gives $C_*=\max(1,m/(2a))$. A nontrivial imaginary frequency split can restore finiteness even if both damping coefficients vanish.

Normalize $G$ to have trace two and write it as $\left(\begin{smallmatrix}1+x&z\\\bar z&1-x\end{smallmatrix}\right)$. Its eigenvalues are $1\pm r$ where $r^2=x^2+|z|^2$. Minimize $r<1$. Direct expansion gives
$$\det(A^*G+GA)=4ab(1-r^2)-\big|m(1+x)+(b-a+i\Delta)z\big|^2.$$
For $a,b\ge0$, the sign condition on this determinant is sufficient for positive semidefiniteness: congruence by $G^{-1/2}$ leaves the determinant sign unchanged and gives a Hermitian matrix of trace $2(a+b)\ge0$. Since $|mx+(b-a+i\Delta)z|\le Dr$, inside $0\le r\le m/D$ the minimum possible modulus on the right is $m-Dr$, attained by $x=-rm/D$ and $z=-r(b-a-i\Delta)/D$. Thus the first admissible radius solves
$$m-Dr\le2\sqrt{ab}\sqrt{1-r^2}.$$
If it holds at zero the answer is one. Otherwise, squaring in this nonnegative range yields a quadratic with positive value at zero and nonpositive value at $m/D$. Its smaller root, rationalized, is exactly $r_*$ above; when $ab=0$ the two roots coincide. If $r_*=1$ no positive definite $G$ exists. This also supplies a minimizing metric whenever the optimum is finite.
