# Conductivity from finitely many temperature snapshots

Alessandrini asks whether a known source and one or more full interior temperature snapshots determine the time-independent scalar conductivity of a planar body, starting from zero temperature with zero boundary temperature. The answer for unrestricted known sources is negative, even for smooth positive sources, known boundary conductivity, and nonconstant radial snapshots. A second construction strengthens the earlier level-surface counterexample to smooth scalar conductivity in dimension two. We use the arXiv numbering 7.1, 7.2 and 2.1, corresponding to 8.1, 8.2 and 3.1 in the journal. [Source preprint](https://arxiv.org/abs/2003.11441) · [Published questions](https://rendiconti.dmi.units.it/volumi/52/031.pdf)

## The finite-snapshot obstruction

Fix T>0 and any finite set of distinct prescribed times 0<t₁,…,t_m≤T. On the unit disk there is a single known smooth source f and a continuum of smooth scalar conductivities a, all equal to one on a common boundary collar and uniformly elliptic with common bounds, having the following properties.

* Every solution starts at zero and has homogeneous Dirichlet boundary data. Both f and the temperature are positive in the interior for t>0 and strictly increasing in t.
* At every prescribed time all the temperatures agree throughout the disk. The common profile is strictly decreasing in radius, with nonzero spatial gradient almost everywhere.
* Throughout the entire time interval the temperatures and boundary heat fluxes agree on the outside collar. Every two different conductivities produce different interior temperature histories between snapshots.

The source depends on the prescribed schedule and is the same for every candidate conductivity. The result also holds for schedules containing the final time. It addresses identification from a given source. Designing a successful experiment is a separate quantifier in Problem 7.2.

### A compensating pair of profiles

Write s=|x|². In two dimensions div(a grad v)=L_a v=4(s a v')' for radial profiles, where primes here denote s derivatives. Set b=1, a=b+d. Choose radial functions satisfying

    ψ=L_d φ,                  d χ' = a ψ'.

It follows that L_d χ=L_a ψ. With time polynomial P define

    v_b=P'φ−Pχ,              v_a=v_b+Pψ.

The difference of their heat residuals is P'(ψ−L_dφ)+P(L_dχ−L_aψ)=0. Both therefore have exactly the same source. Choose P with P(0)=P'(0)=P(t_j)=0 and P'(t_j)=1. One explicit choice is the sum over j of

    (t/t_j)² (t−t_j) ∏_{h≠j} [(t−t_h)/(t_j−t_h)]².

The two perturbations start at zero and have the same nonconstant profile φ at every measurement.

For an entirely polynomial example on the disk take d=(1−s)², φ=(1−s)⁴ and ψ=16(1−s)⁴(6s−1). Then χ'=160a(1−s)(1−3s) is polynomial; set χ(1)=0. All three profiles vanish at the boundary. The polynomial residuals agree identically while Pψ is nonzero between selected observations. This example gives analytic coefficients and source; the positive-source construction follows.

### Strict positivity and a continuum of alternatives

Fix 0<S<1 and radii 0=r₀<r₁<⋯ increasing to S in the s variable. On each interval I_j=(r_{j−1},r_j) let D_j be the product of exp(−1/(s−r_{j−1})) and exp(−1/(r_j−s)), extended by zero. Put d_j=δ_jD_j, with δ_j>0. Take φ'_j=−η_jD_j², with η_j>0 and φ_j zero to the right of I_j. Define ψ_j=L_{d_j}φ_j, a_j=1+d_j, and χ'_j=a_jψ'_j/d_j on I_j, zero elsewhere, with χ_j zero to the right.

These are smooth through both endpoints. In fact s d_j φ'_j is a constant multiple of sD_j³, so its second derivative divided by D_j is D_j² times a rational function with at most pole singularities at the endpoints. Its extension by zero is smooth and flat. Also ψ_j is nonzero: a zero derivative of sD_j³ would force this positive interior function to vanish identically. The gradients of φ_j, χ_j and ψ_j are supported in the closed j-th annulus. The profiles themselves may be constant inside its inner circle.

For any subset E of the positive integers define

    a_E = 1 + Σ_{j∈E} d_j,
    v_E = Σ_j (P'φ_j−Pχ_j) + Σ_{j∈E} Pψ_j.

Products between d_i and gradients from another interval vanish. Thus summing the preceding pairwise identity gives one common heat residual for every E. Smooth convergence can be arranged explicitly by first choosing δ_j small enough that its bump has C^j norm at most 2^(−j) and supremum at most 1. With d_j fixed, the other three profiles are linear in η_j; choose it so each has C^(j+3) norm at most 2^(−j). Every derivative series then converges uniformly, and 1≤a_E≤2. Distinct subsets give distinct conductivities, and the disjoint supports of the ψ_j make their interior temperature histories different whenever P is nonzero.

To make the source strictly positive, let K(s)=0 up to S and K(s)=exp(−1/(s−S)) beyond S. Set H(s)=∫_s^1 K(v)dv and h(t)=t+t². Then H>0 inside the disk, H is a positive constant on [0,S], and L_1H=−4(K+sK')≤0. All conductivities have the same L_a H=L_1H. Set u_E=hH+εv_E. The common unperturbed source h'H−hL_1H and its time derivative h''H−h'L_1H are strictly positive throughout the interior. On the closed support of the perturbations both have a uniform positive lower bound. All perturbation derivatives needed here are uniformly bounded on [0,T], independently of E. One sufficiently small positive ε therefore preserves positivity of f, f_t and (u_E)_t. Zero initial temperature gives u_E>0 for t>0.

At every observation the profile is h(t_j)H+εΣφ_i. Its s derivative is strictly negative on every I_i and on (S,1). The exceptional point and countably many circles have area zero. This also implies strict radial decrease across interval endpoints. Outside s≤S all perturbations vanish for all times, giving identical temperatures and fluxes on the collar. The source and histories are polynomial in time.

## What an additional time derivative determines

Suppose two smooth conductivities with the same source and zero Dirichlet data have identical u and u_t at an interior time. Subtraction of the equations gives div(d grad u)=0 for d=a−b. Almost everywhere the chain rule gives div(|d| grad u)=0 as well, since the distributional first derivative of |d| is sign(d) grad d. Testing against u and using its zero boundary data yields ∫|d||grad u|²=0. Hence a=b wherever the measured gradient is nonzero, and a=b everywhere by continuity if the gradient is nonzero almost everywhere. Equality at an accumulating sequence of times with an interior accumulation point also gives equality of the derivative there. This proves a distinction between finitely many snapshots and a measured first time derivative under the same noncriticality condition.

## A class identified by a single endpoint in the source-free problem

In Problem 7.2 set the initial state and the time-independent boundary trace to the same fixed smooth h. For any uniformly elliptic coefficient, let w be its stationary harmonic extension of the boundary trace. Then u−w solves the homogeneous zero-boundary heat equation, and its squared L² norm dissipates at rate 2∫a|grad(u−w)|². Consequently u(T)=h for some T>0 if and only if h itself is a-harmonic. If the coefficient trace is prescribed and |grad h|>0 almost everywhere, two candidates yielding that endpoint must agree: subtract their stationary equations and test div(|a−b| grad h)=0 against h. The boundary term vanishes because the coefficients agree there.

For example, fix h(x)=x₁ on the disk before the experiment. The endpoint equals x₁ exactly for conductivities independent of x₁. The known boundary values then determine the coefficient on each horizontal chord. This gives unique recovery at every such coefficient among all smooth scalar candidates, at any positive time. The general source-free experiment-design question remains open here. Triki obtains a separate large-time identification result under spectral and initial-state assumptions. [Triki](https://arxiv.org/abs/2005.05193)

## A planar strengthening of the earlier elliptic counterexample

The earlier official solution to Problem 2.1 uses an off-diagonal perturbation in dimension three. We give a two-dimensional smooth tensor, then obtain a planar scalar example by isothermal coordinates. [Earlier construction and priority](https://github.com/Okidoki9903/unsolved-science/pull/1072)

Take Ω=(−2,2)×(−1,1), a nonzero smooth bump φ supported in (0,1), chosen positive at 1/2, and b=−φ''/2. Rescale the bump so that |b|,|b'|≤1/8. Use the symmetric matrix with entries A₁₁=1, A₁₂=A₂₁=b(x), A₂₂=1−yb'(x). The perturbation from the identity has operator norm at most 1/4 on Ω by the row-sum bound. It extends to a smooth globally Lipschitz uniformly elliptic tensor equal to the identity outside a compact set, by a smooth cutoff in y and, if needed, another constant rescaling of the bump. The extension agrees with this formula throughout Ω.

For u=y the divergence is b'−b'=0. For v=xy+φ(x), the x derivative of its first flux component is φ''+xb'+b and the y derivative of its second flux component is b−xb'. The sum vanishes. Thus the zero set of u contains the whole connected line segment y=0, while v vanishes there for x<0 and takes the positive value φ(1/2) elsewhere on it. The coefficient can be taken arbitrarily close to the identity in any prescribed finite smooth norm.

For the compactly supported smooth tensor perturbation, planar isothermal coordinates give a smooth orientation-preserving change F under which the conductivity becomes the scalar (sqrt(det A)) composed with F inverse. Conductivity solutions transform by composition with F inverse, as follows from change of variables in the weak energy identity. The image of the segment is a smooth connected curve. On it the transformed u still vanishes everywhere and the transformed v still vanishes on a relatively open subarc but is nonzero at F(1/2,0). Thus even a smooth scalar conductivity in two dimensions allows this failure on a smooth curve. [Sylvester, Proposition 2.1](https://sites.math.washington.edu/~sylvest/papers/anisotropic.cpam.pdf) · [Astala, Lassas and Päivärinta](https://arxiv.org/abs/math/0401410)

## Verification

Run `python3 check.py` for exact rational-polynomial verification of the radial operator, both full space-time residuals, initial and Dirichlet data, and one- and five-snapshot schedules. Lean verifies the general residual cancellation, the polynomial factors, observation values and the elliptic flux cancellation. The smooth bump construction, energy argument and application of the published isothermal-coordinate theorem are proved in the text.
