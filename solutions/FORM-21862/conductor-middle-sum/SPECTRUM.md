# Character decomposition of the fixed-discriminant middle sum

Fix $p$, the prime-to-$p$ factors $f_0,m_0$ of the conductor and content, and $s=v_p(fm)$. For $0\le j\le s$ define
$$
G_j=\mathrm{Pic}(O_{f_0p^j}),\qquad h_j=|G_j|.
$$
Level $j$ has content $m_0p^{s-j}$. Let $H$ be the horizontal adjacency matrix on $G_0$, the sum of the translations by norm-$p$ primes, with repeated entries counted. Let $A$ act on complex test functions by summing the values at all admitted neighbors. Set $b=p-(\Delta/p)$ and define $P_{-1}=0$, $P_0=1$, $P_1=x$, $P_{n+1}=xP_n-pP_{n-1}$ for $n\ge1$. The characteristic polynomial is
$$
\det(xI-A)=
\det\!\left((xP_s-bP_{s-1})I-P_sH\right)
\prod_{r=1}^s P_{s-r+1}^{\,h_r-h_{r-1}} .
$$

Indeed each extension map $G_{j+1}\to G_j$ is onto by the ideal description in [the main proof](README.md), so pullback embeds the character group of $G_j$ into that of $G_{j+1}$. Each character first appearing at level $r$ supplies one basis function at every level from $r$ through $s$. These functions for all characters form a basis, since on level $j$ they are exactly the characters of $G_j$. An up step pulls back the neighboring character with coefficient one. A down step sums that character over one extension fiber, including the unit multiplicity. For a character pulled back from the lower level this gives $b$ times its value at level zero, or $p$ times its value at each positive lower level. For a character nontrivial on the kernel of extension it gives zero by character orthogonality. Thus these level chains are invariant.

For $r>0$ the determinant of $xI$ minus the tridiagonal chain is $P_{s-r+1}$. Expanding from one endpoint gives the displayed recurrence, with off-diagonal product $p$. There are $h_r-h_{r-1}$ such chains. For a root-level character let $\alpha$ be its eigenvalue under $H$. The first diagonal entry of $xI-A$ is $x-\alpha$ and the first off-diagonal product is $b$. Expansion gives $(x-\alpha)P_s-bP_{s-1}$. Multiplying over root-level characters gives the determinant in the formula, including $s=0$. In particular the eigenvalues on each new character chain are $2\sqrt p\cos(k\pi/(s-r+2))$, $1\le k\le s-r+1$, by the elementary sine recurrence. This proof includes nontrivial units and counts proper equivalence classes before quotienting by conjugation.

## Reproduction

Run **python3 check.py** in this directory. The standard-library program enumerates reduced primitive positive definite forms, enumerates all projective lines independently for each such form and reduces the admitted indices by proper unimodular transformations. It checks the number of moves in each direction and the multiplicities of extension fibers. For every enumerated component of at most 20 vertices it evaluates the full adjacency determinant at $\dim A+1$ distinct integers and compares the values to the factorized polynomial. Fraction-free elimination computes the determinants exactly, so these checks certify equality of the whole polynomials in those cases. The run covers 220 level tables, 2,493 input rows, 1,370 determinant evaluations and the two explicit examples.

[MiddleForms.lean](MiddleForms.lean) proves both admission tests over the integers for arbitrary coefficients and scaling, the affine discriminant identity and the two explicit dyadic basis changes. The conductor classification, extension-fiber multiplicity and spectral theorem are proved in writing.
