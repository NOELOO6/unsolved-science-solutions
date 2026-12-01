# The product of the distinct nonzero spectral values is always divisible by the field size

Let $L=\mathbb F_q$, $q=p^m$, let $\psi$ be its canonical nontrivial additive character, and let $x\mapsto x^s$ permute $L$. Put $W(a)=\sum_{x\in L}\psi(x^s-ax)$, $S=\{W(a):a\in L\}\setminus\{0\}$. Then
$$\boxed{\displaystyle\prod_{z\in S} z\in q\mathbb Z.}$$
There is **one factor per distinct nonzero value**, even when there are many zero coefficients and the nonzero values are irrational. Since $W(0)=0$, it makes no difference whether the input frequencies run over $L$ or $L^\times$. This answers Katz–Langevin Problem 3.7 for **every** invertible exponent, with no restriction $s\equiv1\pmod{p-1}$. The case $s=1$ gives $S=\{q\}$, showing the universal integer divisor $q$ is sharp. The previously submitted solution for this catalogue record treats the separate Problem 3.1 about arbitrary maps. [Katz–Langevin, §3](https://arxiv.org/html/1412.8530v3) · [Earlier site contribution](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXC-30075/unbowedgod-katz-langevin-problem31-lean4.json)


## Proof by lifting to the graph in the square of the field

Let $P(T)=\prod_{z\in S}(T-z)$. Its coefficients are rational integers. Indeed the values are sums of roots of unity and the Galois automorphism $\zeta_p\mapsto\zeta_p^j$ permutes the values, by the change of variable $y=j^{1/s}x$ for $j\in\mathbb F_p^\times$. Thus the coefficients are rational algebraic integers.

In the integer group ring of the additive group $L^2$, put $D=\sum_{x\in L}[(x,x^s)]$, with group-ring multiplication given by addition of the labels. Evaluating $D$ at the character $(x,y)\mapsto\psi(by-ax)$ gives the following values.

* $q$ at $(a,b)=(0,0)$;
* $0$ if $b=0$ and $a\ne0$;
* $W(ab^{-1/s})$ otherwise.

Consequently $D P(D)$ vanishes at every nontrivial character, including those at which the value of $D$ is zero. Its value at the trivial character is $qP(q)$. Fourier inversion on the group of order $q^2$ gives the **integer group-ring identity**
$$ D P(D)=\frac{P(q)}q\sum_{g\in L^2}[g].\tag{1}$$
All coefficients on the left are integers, hence $q\mid P(q)$. Also $P(q)\equiv P(0)\pmod q$. The claimed product is $(-1)^{|S|}P(0)$. This proof includes the case $q\in S$, when (1) is zero.

The use of both coordinates is essential to this argument. Katz and Langevin's preceding §3 projection on $L$ already proves divisibility when zero is excluded from all nonzero input frequencies. Their Problem 3.7 asks about the product after omitting **all zero values**. Identity (1) gives a uniform result even in their presence.

## An integer counting proof

Let $M_k=\sum_{a\in L} W(a)^k$, $k\ge1$, and $N_k$ count tuples in $L^k$ satisfying $\sum x_j=\sum x_j^s=0$. Character orthogonality in both equations, followed by rescaling for $b\ne0$, yields
$$ q^2N_k=q^k+(q-1)M_k.\tag{2} $$
In particular $M_1=q$. For $k\ge2$, multiplication of all tuple entries by the same nonzero field scalar acts freely on nonzero solution tuples, so $N_k=1+(q-1)u_k$. Likewise $q^{k-2}=1+(q-1)v_k$ with $u_k,v_k\in\mathbb Z$. Hence
$$ M_k=q^2(u_k-v_k)\qquad(k\ge2). $$
If $P(T)=c_0+c_1T+\dots+c_nT^n$, summing $W(a)P(W(a))=0$ gives $0=qc_0+\sum_{j=1}^n c_jM_{j+1}$. Thus $q\mid c_0$. Formula (2) is the homogeneous specialization of the two-equation moment count in the source and in Aubry–Langevin. [Aubry–Langevin, Lemma 1](https://www.i2m.univ-amu.fr/perso/yves.aubry/LNCS_8080_CAI_2013.pdf)

## A broader statement for arbitrary maps

For any map $f:G\to H$ between finite abelian groups of orders $N,M$, form the union of the **distinct nonzero** sums $\sum_{x\in G}\alpha(x)\beta(f(x))$ over all characters $\alpha$ of $G$ and all nontrivial characters $\beta$ of $H$. Let $P$ be their monic root polynomial. Galois automorphisms preserve this set since they act on the two characters. The same proof in $G\times H$ gives $D P(D)=P(N)M^{-1}\sum_{g}[g]$. In particular $M\mid P(N)$ and $\gcd(M,N)\mid P(0)$; whenever $M\mid N$, the product of those distinct nonzero values is divisible by $M$. A common spectrum for output characters reduces this union to one spectrum. Power permutations have exactly that property.

The [graph-projection formalization](GraphProjection.lean) constructs the integer graph kernel, its convolution powers and polynomial, proves their Fourier rules and uses character orthogonality to derive divisibility of the constant coefficient. Its inputs are the character table identities, the graph row sum and the polynomial root condition identified above. The independent [moment formalization](SpectralProduct.lean) derives the integer result from the power sums. The [exact cyclotomic checker](check.py) exercises powers over prime and extension fields, including irrational spectra, and counts tuples independently.
