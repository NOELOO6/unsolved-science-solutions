# The sharp power range for the positive-factor modulus determinant comparison

Let $A,B$ be positive definite complex matrices of arbitrary finite order, with $|Z|=(Z^*Z)^{1/2}$. For fixed $k,p>0$ the inequality
\[
 \det(A^k+|AB|^p)\ \ge\ \det(A^k+|BA|^p) \tag{1}
\]
holds for **every** such pair exactly when
\[
                 \frac1k+\frac1p\ \ge\ \frac12 . \tag{2}
\]
The same range is sharp if $A>0$ and $B$ is allowed to be any Hermitian matrix. The two axes give equality. Every point strictly beyond the boundary fails already with positive definite real symmetric matrices of order three. Order two always satisfies (1). In particular $k=p=4$ is admissible, whereas $k=p>4$ is not. Semidefinite positive-exponent cases of the valid range follow by continuity.

Ghabries, Abbas and Mourad proved the squared-base case $k=2$. Ghabries's 2022 thesis §2.5, Conjecture 2.4, asks the arbitrary-base question in the positive-matrix setting. Colbrook and Stepaniants gave and verified an indefinite-$B$ counterexample to the Hermitian formulation. Their report explicitly leaves $B>0$ outside its conclusion. The theorem above settles the positive-factor variant for each pair of exponents. The final section below also treats a region of the **separate** 2020 Conjecture 4.1 on eigenvalues. [2020 source](https://hal.science/hal-03489558/document) · [Thesis](https://theses.hal.science/tel-03936351) · [Earlier indefinite witness and formal verification](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-inequalities-and-norms/MI-29) · [2026 squared-base extension](https://arxiv.org/abs/2607.21163)

## A rational witness

Take $k=7,\ p=6$ and
\[
 A=\operatorname{diag}(1,2,8),\qquad
 B=M/32,\qquad M=\begin{pmatrix}14&6&-1\\6&14&5\\-1&5&4\end{pmatrix}.
\]
The leading principal minors of $M$ are $14,160,216$. Put $P=MA^2M$ and $Q=AM^2A$. Explicitly
\[
 P=\begin{pmatrix}404&100&-150\\100&2420&1554\\-150&1554&1125\end{pmatrix},\qquad
 Q=\begin{pmatrix}233&326&96\\326&1028&1344\\96&1344&2688\end{pmatrix}.
\]
Writing $K=32^6 A^7$, the two integer determinants $\det(K+P^3)$ and $\det(K+Q^3)$ are respectively
\[
436967830149803052126429758472847360,\quad
445336695317366136430718538628464640.
\]
Division by the same positive factor $32^{18}$ gives the determinants in (1). The strict reversal therefore uses ordinary integer arithmetic and Sylvester's criterion.

## Polar reduction and order comparison

Work initially with invertible matrices. For any positive definite $A,C$ write $CA=VS$ in polar form with $S=|CA|$. The positive matrix $B=A^{-1}SA^{-1}$ gives $AB=V^*C$. Consequently $|AB|=C$ and $|BA|=V^*CV$. This realizes all pairs $A,C$. The right determinant of (1) is also $\det(C^p+VA^kV^*)$. Swapping $(A,k)$ with $(C,p)$ replaces $V$ by $V^*$ and preserves both determinants. The parameter range is symmetric.

We prove the stronger log-majorization of singular values
\[
 s(C^{p/2}V A^{-k/2})\prec_{\log} s(C^{p/2} A^{-k/2}). \tag{3}
\]
It suffices to prove the operator norm bound and apply it to every exterior power, since positive powers and polar factors commute with exterior powers. The total products agree because $V$ is unitary. If one proves (3) after exchanging $A,C$, the resulting products are the inverses of those above (or have the same singular values as those inverses). Log-majorization of inverses is equivalent here by equality of the total products. Applying convexity of $x\mapsto\log(1+e^{2x})$ to the log singular values and multiplying by $\det A^k$ proves (1).

Rescale $C$ by a positive scalar to normalize the right norm to one. With $D=C^p,\ E=A^k,\ \alpha=1/p,\ \beta=1/k$, this means $D\le E$. The polar factor is unchanged and $V$ is the polar part of $D^\alpha E^\beta$. Put $S=|D^\alpha E^\beta|$. Taking the adjoint of $V^*D^\alpha E^\beta=S$ gives
\[
                    D^\alpha V=E^{-\beta}S.
\]
Our norm target is $\|D^{1/2}VE^{-1/2}\|\le1$.

**Case 1.** Suppose $\alpha\le1/2$ and $\rho=\alpha+\beta\ge1/2$. By Löwner–Heinz $D^{2\alpha}\le E^{2\alpha}$, so $S^2\le E^{2\rho}$ and $\|S E^{-\rho}\|\le1$. For $0\le h\le\rho$ we have $\|E^{-h} S E^{-(\rho-h)}\|\le1$ by the three-lines theorem on the strip, using the equal adjoint endpoint norms and the unitarity of imaginary powers. Thus both factors of
\[
 D^{1/2}VE^{-1/2}=
 (D^{1/2-\alpha}E^{-(1/2-\alpha)})
 (E^{-(\rho-1/2)} S E^{-1/2})
\]
are contractions. The first uses Löwner–Heinz at exponent $1-2\alpha$. By symmetry this also covers $\beta\le1/2$.

**Case 2.** Suppose $\alpha,\beta>1/2$, and use symmetry to take $\alpha\le\beta$. In the form we need, Furuta's inequality for $E\ge D>0$ gives
\[
 S^{2\gamma/\rho}\ \le\ E^{2\gamma}
 \quad\text{if }0<\gamma\le\rho,\ 2\gamma\le1+2\beta. \tag{4}
\]
Indeed use the sandwich $E^\beta D^{2\alpha}E^\beta$, exponent denominator $q=\rho/\gamma\ge1$, and $(1+2\beta)q\ge2\rho$. Both $\gamma=\alpha$ and $\gamma=\beta$ qualify. Consequently
\[
 D^\alpha V E^{-\alpha}= E^{-\beta} S E^{-\alpha}
 = (E^{-\beta}S^{\beta/\rho})(S^{\alpha/\rho}E^{-\alpha})
\]
is a product of contractions. Interpolate $D^{z\alpha}VE^{-z\alpha}$ on $0\le\Re z\le1$ between this bound and the unitary endpoint. Set $z=1/(2\alpha)$ to obtain the target. Together the cases prove sufficiency everywhere in (2). [Furuta's original order inequality](https://doi.org/10.1090/S0002-9939-1987-0897075-6)

## Allowing an indefinite Hermitian second factor

The sufficiency proof also works for invertible Hermitian $B$. Set $C=|AB|$ and write $AB=V^*C$ with $V$ unitary. Then $V^*CA=ABA=S'$ is self-adjoint and $(S')^2=|CA|^2$. The swap used above still holds for these *signed* factorizations: $CA=VS'$ implies $AC=V^*(VS'V^*)$, with a self-adjoint right factor, and the singular-value products invert as before. In the normalized argument use $S'=V^*D^\alpha E^\beta$; it satisfies $D^\alpha V=E^{-\beta}S'$ and $(S')^2=S^2$. In Case 1 the initial contraction $\|S'E^{-\rho}\|\le1$ follows by squaring, and self-adjointness supplies the other interpolation endpoint. In Case 2 insert $\operatorname{sign}(S')$ between $S^{\beta/\rho}$ and $S^{\alpha/\rho}$ in the displayed factorization. It is unitary and commutes with $S=|S'|$. Exterior powers preserve these signed factorizations as well. A singular Hermitian $B$ follows by approximation. Thus the rational positive witness and the counterexample family below locate the boundary in the larger Hermitian class too.

## Necessity at every point beyond the boundary

If $1/k+1/p<1/2$, then $p,k>2$ and $(k-2)(p-2)>4$. Choose
\[
                2/(p-2)<d<(k-2)/2.
\]
Let $T\to\infty$, $\varepsilon=T^{-1}$, $h=T^{-d}$ and set
\[
 A=\operatorname{diag}(1,T,2T),\quad F=A/T,\quad
 v=(0,1,1)/\sqrt2,\quad w=(1/\sqrt2,1/2,-1/2),\quad
 C=vv^\top+hww^\top .
\]
The vectors are orthonormal. Choose an orthogonal polar extension $V$ of $CF$; an extension always exists for a square matrix, and its values into the null space of $C$ do not affect $V^\top C^pV$. Since $CF=CA/T$, this is the factor in the preceding reduction. That reduction also works in this rank-two case: $B=A^{-1}|CA|A^{-1}$ is positive semidefinite and $AB=V^\top C$.

Put $a=\|Fv\|^2,\ b=\langle Fv,Fw\rangle,\ c=\|Fw\|^2,\ D_0=\sqrt{ac-b^2}$. Then $a=5/2,\ b=-3/(2\sqrt2),\ c=5/4+\varepsilon^2/2$, and $D_0^2=2+5\varepsilon^2/4$. On the span of $v,w$, the matrix of $(CF)(CF)^\top$ is
\[
 J=\begin{pmatrix}a&hb\\hb&h^2c\end{pmatrix}.
\]
The rows of $V$ along $v,w$ equal $J^{-1/2}$ times the rows $(Fv)^\top,h(Fw)^\top$. For a positive two-by-two matrix,
$J^{-1/2}=(I+\sqrt{\det J}\,J^{-1})/\sqrt{\operatorname{tr}J+2\sqrt{\det J}}$ by Cayley–Hamilton. Since $(Fv)_1=0$ this gives
\[
 |v^\top V e_1|=\frac{h\varepsilon |b w_1|}{D_0\sqrt{a+h^2 c+2hD_0}}
                \ge c_0 h\varepsilon
\]
with a fixed $c_0>0$ for all large $T$. On the one hand $\operatorname{tr}(A^{-k}C^p)\le T^{-k}+h^p$. On the other hand
$\operatorname{tr}(A^{-k}V^\top C^pV)\ge |v^\top V e_1|^2\ge c_0^2 h^2 T^{-2}$.
The choice of $d$ makes $k>2+2d$ and $dp>2+2d$, so the second trace strictly exceeds the first for large $T$.

Fix such a $T$. The derivatives at $z=0$ of $\det(A^k+zC^p)$ and $\det(A^k+zV^\top C^p V)$ are the two traces multiplied by $\det A^k$. For all sufficiently small $z>0$ the second determinant is therefore larger. Use $z^{1/p}B$ as the second factor and then add a sufficiently small positive multiple of the identity to it. Continuity preserves strictness and makes both input matrices positive definite. This proves necessity in dimension three for **every fixed pair of real exponents** in the stated region.

## Why order three is needed

Diagonalize a positive two-by-two $A$ as $\operatorname{diag}(a_1,a_2)$ with $a_1\le a_2$. Put $P=BA^2B,\ Q=AB^2A$, with Hermitian $B$. The matrices are isospectral. On their two eigenvalues the function $z^{p/2}$ is an affine function with positive slope $c$ when the eigenvalues differ and $p>0$. Thus $P^{p/2}-Q^{p/2}=c(P-Q)$. With identical eigenvalues the difference vanishes. The two constant determinant terms agree. The remaining difference in (1) is
\[
 c\,(a_2^k-a_1^k)(a_2^2-a_1^2)|B_{12}|^2\ge0
\]
by the two-dimensional determinant expansion. This proof includes indefinite Hermitian $B$ and establishes the minimum dimension for the positive-factor reversal.

## The original paper's separate Conjecture 4.1

Write $s=k/2$ in that conjecture and $0<t\le1$. Its operator-norm form, sufficient by exterior powers, is
\[
 \|B^{t/2} A^{(s-t)/2}\| \le
 \|(B^{1/2}A^{-1}B^{1/2})^{t/2} A^{s/2}\| .
\]
Here is a further region proved by the same argument. For $s>0$ normalize the right side to one by scaling $B$. Put $E=A^{-s}$, $D=(B^{1/2}A^{-1}B^{1/2})^t\le E$, $\alpha=1/(2t)$ and $\beta=1/(2s)$. The positive solution of $H E^{2\beta} H=D^{2\alpha}$ is
\[
 H=B^{1/2}=E^{-\beta} S E^{-\beta},\qquad S=|D^\alpha E^\beta|.
\]
If $\alpha\le\beta+1/2$, (4) gives $\|H E^{\beta-\alpha}\|=\|E^{-\beta} S E^{-\alpha}\|\le1$ by the two-factor argument. Interpolating $H^z E^{z(\beta-\alpha)}$ between $0$ and $1$ yields the target at $z=t$. If $t\le1/2$ a further range follows: under $\alpha\le\beta+1$, Furuta with $q=2$ gives $S\le E^{\alpha+\beta}$ (the exponent condition is $\alpha\le1+\beta$), whence $H\le E^{\alpha-\beta}$ and Löwner–Heinz at exponent $2t$ gives the target.

Feng and Shi give further generalizations in the previously known $k\ge4t$ range. [Feng–Shi 2022](https://doi.org/10.7153/oam-2022-16-16)

Combined with the source's Theorems 4.1 ($s\ge2t$) and 4.2 ($s\ge3t-1$ for $t\ge1/2$), this proves its Conjecture 4.1 for every $s\ge0$ whenever $1/4\le t\le1$. For $0<t<1/4$ it proves the assertion outside the strip $t/(1-2t)<s<2t$. At $s=0$ the inequality follows by three-lines applied to $B^{z/2}A^{-z/2}$ at $z=t$ and by exterior powers; at $t=0$ it is an identity. The small strip concerns this separate eigenvalue conjecture. The determinant criterion (2) has no remaining parameter gap.

## Verification

PowerComparison.lean and the independent integer verifier check the concrete three-dimensional arithmetic. The checker uses rational matrices and the permutation determinant, and also checks the two-variable determinant expansion against independent products. The real-exponent range, limit construction, order-two argument and log-majorizations are analytical proofs above.
