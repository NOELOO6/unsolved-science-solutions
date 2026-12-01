# Exact exchange functional for arbitrary two-site spin densities

For spin halves write $d=m_1-m_2$ and $l=m_1+m_2$, where $m_i=\langle \mathbf S_i\rangle$ has norm at most $1/2$. Every pair in these balls has a joint state (take the product). Write $p$ for its singlet probability. The possible interaction energies are $J(1/4-p)$, so both ferromagnetic and antiferromagnetic density functionals follow from the two endpoints of the interval of possible $p$. Minimizing singlet weight is also the two-qubit quantum optimal transport cost. Earlier authors give semianalytic formulas, including the isospectral minimum and its optimal couplings. Here a single trace-completion criterion gives both endpoints, the antiferromagnetic transition, and explicit attaining density matrices. [Cole et al.](https://arxiv.org/abs/2105.06922) · [Friedland et al.](https://arxiv.org/abs/2102.07787)

Let $|S\rangle$ be the singlet and choose the Cartesian triplet basis $|T_j\rangle=(S_1^j-S_2^j)|S\rangle$. In these coordinates the difference operators connect the singlet to the corresponding triplet with unit matrix element. The total spin acts on a triplet vector $z$ with (unnormalized) expectation $-i\bar z\times z$. These identities follow from the spin commutators and singlet invariance: $[S_1^j+S_2^j,S_1^k-S_2^k]=i\sum_h\varepsilon_{jkh}(S_1^h-S_2^h)$ and interchange parity sends each difference between singlet and triplet. Normalization follows from $(S_1^j-S_2^j)|S\rangle=2S_1^j|S\rangle$.

In the block density matrix with upper-left entry $p>0$, write the lower-left triplet vector as $z=(d+ie)/2$. The remaining triplet block must dominate $zz^*/p$. This rank-one term has spin $d\times e/(2p)$. A positive triplet operator with prescribed spin $q$ needs at least trace $|q|$ by the spectrum of the spin component along $q$. Equality is attained by putting mass $|q|$ on its spin-$+1$ eigendirection, and extra trace can go on the isotropic triplet. Consequently **$p$ is feasible exactly when** some $e\in\mathbb R^3$ satisfies
$$p+(|d|^2+|e|^2)/(4p)+|l-d\times e/(2p)|\le1.$$
This also constructs the joint state, including cases with unequal site polarizations. At $p=0$, positivity forces $d=0$.

If $D=|d|=0$ the interval is $[0,1-|l|]$. Otherwise set $h=|l\cdot d|/D$ and $L=|l-(l\cdot d)d/D^2|$. Substituting $v=d\times e/(2p)$ gives least squared norm $|e|^2=4p^2|v|^2/D^2$, attained at $e=-2p(d\times v)/D^2$. The angle of $v$ is best chosen along the component of $l$ perpendicular to $d$. Thus the minimum trace is
$$G(p)=p+D^2/(4p)+\min_{0\le t\le L}\{pt^2/D^2+\sqrt{h^2+(L-t)^2}\}.$$
Feasible probabilities are precisely those in $(0,1]$ with $G(p)\le1$.

* For $L=0$, the endpoints are $[(1-|l|)\pm\sqrt{(1-|l|)^2-D^2}]/2$.
* For $h,L>0$, put $u=L-t$ and $T=L-u$. The strictly convex inner objective has its minimum in the interior, and its derivative gives $p=D^2u/(2T\sqrt{h^2+u^2})$. This is a strictly increasing bijection from $0<u<L$ to $0<p<\infty$. The two endpoints are the smallest and largest resulting $p\le1$ for which
$$2uT\sqrt{h^2+u^2}=D^2u^2+T^2u^2+(L^2-u^2)(h^2+u^2).$$
Indeed this is $G(p)=1$ after multiplication by a positive denominator. Positive density and linear trace constraints give an interval. At its endpoints equality is necessary by continuity (for $D>0$, $G(1)>1$ and $G(0+)=\infty$). The equation can be squared to a polynomial of degree at most six; retain only roots satisfying the displayed unsquared equality. Its constant term after squaring is nonzero for $h,L>0$. Coincident endpoints are allowed.
* For $h=0$, define $a=\sqrt{1-D^2-L^2}$, real since the two moments have equal length. Then
$$p_{\min}=\frac{D^2}{2(1+a)},\qquad
p_{\max}=\begin{cases}1-L,&L\ge1-a,\\ D^2/[2(1-a)],&L<1-a.\end{cases}$$
For a direct derivation choose axes making the required difference along Cartesian triplet $X$ and the total spin along $Z$. In the singlet, $X$, and rephased $Y$ coordinates, the required real adjacent coherences have magnitudes $D/2$ and $L/2$. Positivity gives $p x\ge D^2/4$, $xy\ge L^2/4$ on the three diagonal masses $p,x,y$. Conversely these inequalities plus $p+x+y\le1$ suffice: choose the unprescribed outer coherence as the product of adjacent coherences divided by $x$, take the Schur complement at $x$, and put leftover trace on $Z$. In this real, rephased three-dimensional block the other spin components vanish. Thus $x$ ranges from $(1-a)/2$ to $(1+a)/2$. Minimize $D^2/(4x)$ or maximize $1-x-L^2/(4x)$ on this interval. The latter is maximized at $x=\max\{L/2,(1-a)/2\}$, giving the formulas above.

## Which noncollinear dimer densities are nondegenerate ground densities?

All pure two-qubit states have the same Schmidt probabilities at both sites. Focus on nonzero, nonsaturated equal-length moments with distinct directions $n_1,n_2$, write $c=n_1\cdot n_2<1$, $m=2|m_1|=2|m_2|$ and $a=\operatorname{sgn}(J)\sqrt{1-m^2}$, $J\ne0$. Such a density is a **unique ground-state density for some fields exactly when**
$$1-3a-(1+a)c>0.$$
In particular every such nonparallel pair is representable for ferromagnetic exchange. For antiferromagnetic exchange the angle condition is essential. The following construction gives all fields, including extremal fields at a level crossing.

Use local frames with $n_1=e_z$, $n_2=(\sin\theta,0,\cos\theta)$, so the second frame is rotated by $\theta$ about $y$. With the natural limiting frame at $\theta=\pi$, write the Schmidt vector $\psi=s|00\rangle+t|11\rangle$ with $s>0$, $s^2-t^2=m$, $2st=a$. Among the pure states with these marginals the relative phase is forced by minimizing exchange, since its $00,11$ matrix element is $J(c-1)/4\ne0$. Let
$$\Delta=J(1-c)/(2a),\quad d_0=J\sin\theta/2,\quad k=d_0/(s-t).$$
Every field making $\psi$ an eigenvector has zero local $y$ components, and
$$ x_1=-x_2=d_0(s+t)/(s-t),\qquad z_1+z_2=m\Delta.$$
For the imaginary equations note that an eigenvector-preserving field difference must commute with each nondegenerate local marginal after taking the partial trace of its commutator with $|\psi\rangle\langle\psi|$. Thus its field on each site is longitudinal in that site's frame. Comparing a solution with its complex conjugate forces the two $y$ components to vanish. The real equations are obtained by projecting onto $01,10$ and $t|00\rangle-s|11\rangle$. The eigenvalue is $E=Jc/4-\Delta/2$.

Put $z=(z_1-z_2)/2$. On the complement in the basis $t|00\rangle-s|11\rangle,01,10$, the shifted matrix $H-EI$ is
$$\begin{pmatrix}
\Delta&k&-k\\
k&\Delta/2-Jc/2-z&J(1+c)/4\\
-k&J(1+c)/4&\Delta/2-Jc/2+z
\end{pmatrix}.$$
Its Schur complement at $\Delta>0$ has diagonals $D_0\mp z$ and off-diagonal $F_0$, where
$$D_0+F_0=\frac{J(1-c)(1+a)}{4a},\qquad
D_0-F_0=\frac{J(1+a)[1-3a-(1+a)c]}{4a(1-a)}.$$
The first is positive. Positivity is strict exactly when the second is positive and $|z|<\sqrt{(D_0+F_0)(D_0-F_0)}$. Closed inequalities give every field retaining $\psi$ as a ground state. This proves both the stated density criterion and the full interval.

For equal nonzero nonsaturated **parallel** moments the exchange matrix element between $00,11$ is zero, so every Schmidt phase has the same energy for every field. One cannot be a unique ground state with that density. If both moments vanish, a unique ground state is possible exactly for antiferromagnetic $J$ and a uniform field of magnitude $<J$. The singlet is then the state; its zero-density energy already attains the lowest possible exchange. For $J<0$ a zero-density full-support triplet mixture has the lowest possible exchange and excludes uniqueness by the variational argument. Finally, pure marginal spins force a product. In a product of two spinors the double-flip matrix element of exchange is proportional to $\langle u^\perp|v\rangle\langle v^\perp|u\rangle$, so a product eigenstate requires alignment. For aligned spins all fields are longitudinal; the one-reversal $2\times2$ block and the double reversal give the exact inequalities $K\succeq0$ and $B_1+B_2\ge0$, with both strict for uniqueness. Here $K_{ii}=B_i-J/2$, $K_{12}=J/2$ in the polarization frame. One pure and one mixed marginal cannot occur for a pure ground state.
