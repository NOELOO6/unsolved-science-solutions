# Monochromatic symmetric subsets of groups and spheres

We address Questions 4.3, 4.4, 5.4 and 6.3 of Banakh and Protasov. All measures below are probability measures. Given a color class C and an involution s, the largest s-invariant part of C is exactly C ∩ sC. Thus the number ms is the infimum over measurable r-colorings of the supremum of these intersection measures over colors and allowable symmetries. For groups the symmetry at g is s_g(x) = g x⁻¹ g. The sphere has its rotation-invariant surface measure.

| Question | Result proved here |
| --- | --- |
| 4.3 | Every odd-order group satisfies ms(G,r) > 1/r² for every integer r ≥ 2. |
| 4.4 | The infimum of ms(G,2) over finite groups equals 1/8. This refutes the question's universal quantifier. |
| 5.4 | For every r ≥ 2, ms(SO(3),r) = 1/r² and ms(SU(2),r) < 1/r². In particular the requested SO(3) value is 1/4 and the simply connected double cover gives the requested strict example. |
| 6.3 | For every n ≥ 3, orientation-preserving involutions give ms = 1/r². Requiring specifically a line as fixed axis gives a strict deficit in these same dimensions. The two formulations in the question have different answers. |

The proof also yields a two-sided estimate for ms(SU(2),2). The dimension n=2 case of Question 6.3 and the exact value for SU(2) are left open. Section 6 retains Jakeybakeypants's earlier, independent tetrahedral answer to Question 7.4. The analytic arguments below are mathematical proofs. The included programs check the stated finite examples, identities and explicit probability budget.

## 1. Unique midpoints and parity in odd order

Let N=|G| be odd. The power map h ↦ h² is a permutation with inverse h ↦ h^((N+1)/2), by Lagrange's theorem. For any ordered pair x,y, setting g=xh gives s_g(x)=xh². Hence there is exactly one g sending x to y. For k=|C| the integers M(g)=|C ∩ s_g C| satisfy ∑_g M(g)=k².

The unique fixed point of s_g is g, since s_g(x)=x forces h²=1. All other points in an invariant set occur in pairs. Therefore M(g) is odd exactly when g belongs to C. For any nonempty proper C the numbers M(g) take both parities. Their maximum strictly exceeds their average k²/N, and is at least floor(k²/N)+1. A largest color has k≥N/r. A constant coloring has maximum N. Dividing by N proves strictness for every coloring, and there are finitely many colorings. This proves Question 4.3 and the later Question 7.7.

## 2. A sharp, group-independent two-color bound

For f=1_C with density p let (U_h f)(x)=f(xh). The substitution g=xh in the center average gives

    E_g μ(C ∩ s_g C) = E_h ⟨f,U_(h²) f⟩.

Use the right regular unitary representation over the complex numbers. The operator K=E_h U_(h²) is central by conjugation invariance and self-adjoint by inversion invariance. On any irreducible of degree m its eigenvalue is ν/m, where ν=E_h χ(h²). Here is the Frobenius–Schur argument. On V⊗V let J exchange the two factors. Then tr(J(A⊗A))=tr(A²). The Haar average of ρ(h)⊗ρ(h) projects onto its invariant tensors. By Schur's lemma this space has dimension zero or one, and J acts there by +1 or −1. Thus ν is 0 or ±1. A negative sign requires a nonzero alternating invariant tensor and hence m≥2. In particular K≥−I/2. The constant vectors have eigenvalue 1. Decomposing f into p and its mean-zero part yields

    E_g μ(C ∩ s_g C) ≥ p² − (p−p²)/2.

A largest class for two colors has p≥1/2, so some center attains at least 1/8. The published example Q8 is sharp. Color {1,i,j,k} red and their negatives blue. Its only squares are ±1, so s_g(x)∈{x,−x}. An endpoint and its negative have opposite colors. The fixed points are g and −g, and exactly one has each color. This realizes 1/8. Thus ε=1/8 and r=2 already give a negative answer to Question 4.4 (later Question 7.8). The same lower bound applies to compact groups by Haar averaging and the Peter–Weyl decomposition.

Two consequences classify further families. If the smallest degree of a quaternionic irreducible is m, the same computation gives a lower bound p²−(p−p²)/m for every class in a compact group. If there are no quaternionic irreducibles, all the eigenvalues are nonnegative, giving p² itself. The survey's compact connected Lie upper bound therefore gives exact equality ms(G,r)=1/r² for every positive-dimensional compact connected Lie group of the latter kind. This applies to every positive-dimensional quotient of SO(3)^a × T^b: the irreducibles of SO(3) are realized by the real degree-l spherical harmonics on S², a one-dimensional torus character has indicator zero unless it is self-dual, and indicators multiply on tensor products of representations of distinct factors by the product Haar integral. Quotient irreducibles lift with unchanged indicator.

In the opposite direction any continuous surjective homomorphism G → SU(2) between compact groups sends normalized Haar measure to Haar measure and intertwines every point reflection with the reflection at its image. Pulling back the coloring of Section 5 preserves every overlap. Thus all compact groups with this quotient satisfy the strict upper bound there. In particular both behaviors occur for compact connected Lie groups in every dimension at least three, by adjoining a torus to SO(3) or to SU(2).

## 3. Which involutions recover 1/r² on spheres?

Write d=n+1 and let H_l be the spherical harmonics of degree l on the unit sphere in real d-space. We use their orthogonal complete decomposition of L² and their irreducibility under O(d). If an orthogonal matrix A acts by pullback, its trace on H_l has generating function

    ∑_{l≥0} tr(A|H_l)t^l = (1−t²)/det(I−tA)                  (1)

for the involutions used here. Indeed monomials give 1/det(I−tA) on homogeneous polynomials and the harmonic decomposition splits off |x|² times all polynomials two degrees lower. Averaging the self-adjoint action of an involution over its entire O(d)-conjugacy class acts on H_l as the scalar tr(A|H_l)/dim(H_l). This follows from irreducibility applied to the eigenspaces of the average.

Take A with two negative eigenvalues and d−2 positive ones. This is a nonidentity rotation by π in a two-plane, fixing its perpendicular subspace. For d≥4, (1) equals

    1 / [(1−t)^(d−4) (1−t²)].

All coefficients are nonnegative. Constants contribute p² for a class of measure p, and every other orthogonal summand contributes nonnegatively to the average overlap. The average therefore reaches at least p². The overlap depends continuously on A even for measurable C, by continuous approximation in L². Compactness gives a maximizing rotation. Take p≥1/r. The matching upper bound is Banakh and Protasov's Theorem 6.2 for all nonidentity isometries. This proves the first formulation of Question 6.3 for all n≥3.

In the group of unit quaternions, normalized Haar measure is surface measure on S³. For unit q and x, q x̄ q = 2⟨q,x⟩q−x, since q x̄+x q̄=2⟨q,x⟩. Denote this orthogonal line reflection by R_q. Passing through the double cover S³ → SO(3) identifies R_q with the hyperplane reflection −R_q. A lifted color class is antipodally invariant, its overlap has the same measure downstairs, and every hyperplane through the origin is q-perpendicular for some unit q. The sphere hyperplane theorem (survey §6, following Theorem 6.2) and the group upper bound (Theorem 5.2) prove ms(SO(3),r)=1/r².

## 4. A function negatively correlated with every line reflection

Fix d≥4. We construct a real, smooth, mean-zero function F on the sphere for which Q(q)=⟨F,F∘R_q⟩ is uniformly negative for every unit q. For R_q the generating function (1) is (1+t)^(−(d−2)). The trace in odd degree l is −binom(l+d−3,d−3). Let V be the direct sum of degrees 1,3,…,2N−1. Write D=dim(V) and −T=tr(R_q|V). Formula (1) with A=I shows that the dimension in degree l is binom(l+d−1,d−1)−binom(l+d−3,d−1), interpreting a binomial below range as zero. Thus D is of order N^(d−1), T is of order N^(d−2), and 0<T≤D.

Choose F with independent standard real Gaussian coefficients in an L²-orthonormal basis of V. Each reflection is a self-adjoint involution with eigenvalues ±1. In its eigenbasis, Q is a signed sum of independent squares with mean −T. For a standard Gaussian Z, either sign σ and 0≤λ≤1/4,

    log E exp(λσ(Z²−1)) = −λσ − log(1−2λσ)/2 ≤ 2λ².

The bound follows by bounding the absolute Taylor tail by λ²/(1−2λ). Markov's inequality at λ=T/(8D) gives Pr[Q(q)≥−T/2] ≤ exp(−T²/(32D)). For the all-positive sum use λ=1/4 to get Pr[||F||²>2D] ≤ exp(−D/8).

The product of the line reflections at two axes at angle θ is a rotation through 2θ on their span. A plane rotation has weights of absolute value at most l on homogeneous degree-l polynomials, as is seen in the two complex plane coordinates and the remaining fixed coordinates. Therefore the difference between the two reflection operators has norm at most 4Nθ. On ||F||²≤2D the two Q values differ by at most 8NDθ.

Take an angular net of radius θ=T/(32ND). It can have at most (1+8/θ)^d points: a maximal Euclidean θ/2-separated subset covers, disjoint Euclidean θ/4-balls give the volume estimate, and chord distance at most θ/2 gives angular distance at most θ. The probability of a failed norm or net test is at most

    exp(−D/8) + (1+256ND/T)^d exp(−T²/(32D)).              (2)

This tends to zero because T²/D has order N^(d−3) while the net grows polynomially. Choose a passing F. Then Q(q)≤−T/4 everywhere. All degrees are odd so ∫F=0. The sum of squares of an orthonormal basis of V is constant by rotation invariance and integrates to D. Cauchy–Schwarz now gives ||F||∞ ≤ √2 D.

For d=4 the odd degree 2j−1 has dimension 4j² and trace −2j. Choose N=2²⁰, so D=4N(N+1)(2N+1)/6 ≤ 4N³ and T=N(N+1)≥N². The net factor in (2) is at most 2²⁰⁴ and the exponential rate T²/(32D)≥8192. Both summands are strictly below 1/2. The numerical certificate uses only integers and requires no allocation of the harmonic space.

## 5. Rounding to one measurable coloring, uniformly over all axes

Let c=1/[4r(r−1)D], c_i=c for i<r and c_r=−(r−1)c. At point x give color i probability ρ_i(x)=1/r+c_i F(x). These continuous probabilities are positive and sum to one. For every q their product overlaps satisfy

    ∫ρ_i(x)ρ_i(R_q x) dμ(x) = 1/r²+c_i²Q(q) ≤ 1/r²−c²T/4.

Partition the sphere using half-open ambient coordinate cubes of side h, assigning their null boundaries consistently. Choose a point in each nonempty cell and independently color the whole cell according to the probabilities there. Empty or null cells have no effect. Each cell has diameter ≤√d h and mass ≤C_d h^(d−1) by the spherical cap area bound. For x and R_q x in different cells, the expected color-i product is the product of their two cell probabilities, uniformly approximating the desired product by uniform continuity. If they share a cell then 2|x−⟨q,x⟩q|≤√d h. Such x lie in two caps about ±q of total measure O_d(h^(d−1)). Consequently the expected overlap approaches the displayed integral uniformly in q and i.

Changing one cell of mass m changes the actual overlap by at most 2m, since membership can change only on that cell or its inverse image under the isometry. The bounded-differences inequality gives an upper-tail probability ≤exp(−ε²/(2 max m)) for exceeding the expectation by any fixed ε>0. Indeed the sum of squared change bounds is ≤4 max m. This estimate also follows by applying Hoeffding's lemma to the martingale of successive cell reveals.

Cover the axes by an angular h²-net of size O_d(h^(−2d)). The union of the bad events over all colors and this net has probability tending to zero. For q within h² of p, the points R_q x and R_p x are within 4h². They can receive different cell colors only when R_p x is within 4h² in some coordinate of a grid hyperplane. Each coordinate of a uniform sphere point has bounded density proportional to (1−u²)^((d−3)/2); the O_d(1/h) coordinate slices therefore have total measure O_d(h). This deterministic bound extends the net control to every axis. Choosing h small and the concentration tolerance sufficiently small makes the total error less than c²T/8. Thus a Borel r-coloring exists with all overlaps at most 1/r²−c²T/8.

For d=4 the permissible group symmetries of SU(2) are precisely those R_q, proving the strict example in Question 5.4. For arbitrary d≥4 this proves the negative answer to the line-axis formulation of Question 6.3. The space fixed pointwise by a codimension-two rotation has dimension d−2, so it coincides with a line only for d=3.

A quantitative lower bound for SU(2) follows from the same harmonic traces. Averaging R_q on H_l for d=4 has eigenvalue (−1)^l/(l+1). Only H_1 can have eigenvalue below −1/4. The squared norm of the H_1 projection of 1_C is 4|∫_C x|², since the coordinates have L² norm 1/2. In any unit direction the positive first moment is 2/(3π), by integrating u(2/π)√(1−u²) over [0,1]. Thus this projection has squared norm ≤16/(9π²). For the larger of two colors,

    mean overlap ≥ p²−(p−p²)/4−4/(9π²) ≥ 3/16−4/(9π²).

Together the bounds give 3/16−4/(9π²) ≤ ms(SU(2),2) ≤ 1/4−c²T/8 with the explicit parameters above.

## 6. Previously established tetrahedral case and checks

Jakeybakeypants proved ms(T,2)=1/6 for a regular solid tetrahedron. Its 24 equal-volume barycentric-order chambers form free S₄ fibers off a null set. In each four-point orbit of the Klein subgroup of double transpositions at least two unordered pairs share a color. Every pair belongs to a unique double transposition, and contributes two points, so averaging over three symmetries and two colors gives 1/6. For sharpness divide a fundamental chamber into six equal parts indexed by two-element label sets P. In fiber g color by the parity of g plus the indicator that g(0) belongs to P, modulo two. The checker enumerates complete monochromatic orbits for every symmetry and color. This section verifies and credits the existing result. [Prior submission](https://github.com/Okidoki9903/unsolved-science/pull/737)

Run `python3 check.py` for the exact character, group, probability-budget and tetrahedral checks. The Lean file verifies the noncommutative midpoint and involution identities and the scalar estimates used in the spectral, Chernoff and rounding arguments. It covers these lemmas only. The harmonic decomposition, probability estimates, measures and rounding proof are given in Sections 3–5.

The source questions are in [Banakh and Protasov (2009)](https://arxiv.org/abs/0901.3356v2) and their later formulations in [Banakh (2011)](https://arxiv.org/abs/1111.1015). The earlier interval calculations in [submission #1831](https://github.com/Okidoki9903/unsolved-science/pull/1831) address Question 8.2.
