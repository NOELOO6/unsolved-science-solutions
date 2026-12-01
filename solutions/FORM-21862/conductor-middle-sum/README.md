# The conductor and content of every term in Walling’s middle sum

Carroll and Willow computed 26 examples for $\mathbb Q(\sqrt{-5})$. Their follow-up determines the vertical factor within the computed scope and explicitly leaves the dyadic admission rule unresolved. We determine every coefficient index and its multiplicity in the unweighted middle sum for **all** imaginary quadratic fields, prime conductors steps including $p=2$, and positive integral contents. We also calculate its characteristic polynomial on every fixed-discriminant component. These are statements on oriented positive-definite index lattices. The merged specification audit points out that Pilotti’s independently named operator requires a precise identification. We give exactly the adapter needed for that comparison in the final section. [Original question](https://doi.org/10.5281/zenodo.24386114) · [Authors’ follow-up, §5–6](https://doi.org/10.5281/zenodo.24450426) · [Official audit](https://github.com/Okidoki9903/unsolved-science/pull/721)

## Coefficient indices

Let $K$ have fundamental discriminant $\Delta<0$, and $O_f=\mathbb Z+fO_K$. Write an integral binary quadratic form as $m q_I$, where $m$ is its positive content and $q_I(x)=N_{K/\mathbb Q}(x)/N_f(I)$ is the primitive norm form of a proper ideal $I$ in the order $O_f$. Here $N_f(I)$ is the covolume of $I$ divided by that of $O_f$. The discriminant of the input is $(mf)^2\Delta$. We use the classical proper form–ideal correspondence and count actual sublattices, retaining multiplicities even when two give the same oriented form class. [Norm form and proper equivalence](https://doi.org/10.1007/s40687-022-00348-w)

For a prime $p$, Walling’s middle sum at this input runs over all index-$p$ sublattices $J\subset I$, rescaling the restricted form by $1/p$. An inadmissible term has coefficient zero. Write $g$ for the conductor of the multiplier order of $J$. Then the rescaled index is exactly
$$
\left.\frac m p q_I\right|_J=\frac{mf}{g}\,q_J . \tag{1}
$$
Indeed $N_g(J)/N_f(I)=[I:J]\,\mathrm{covol}(O_f)/\mathrm{covol}(O_g)=pf/g$. The primitive norm form $q_J$ takes integral values of gcd one. Thus admission is precisely $g\mid mf$. This uses the integer-valued quadratic form, equivalently an even integral bilinear Gram matrix or a half-integral Fourier index. It applies at two with the same rule as at odd primes. [Walling, Theorem 2.1 and conventions](https://people.maths.bris.ac.uk/~malhw/relns-on-coefs-jnt-2.pdf)

Let $\kappa=(\Delta/p)$ be the Kronecker symbol. The following table gives the terms before the weight and character factor outside the sum.

| Move | Condition | New content and primitive class | Number of lines |
|---|---|---|---|
| Up to $O_{f/p}$ | $p\mid f$ | $mp,\ [O_{f/p}I]$ | $1$ |
| Horizontal | $p\nmid f$ | $m,\ [\mathfrak p I]$ for each norm-$p$ prime above $p$ | $1+\kappa$ |
| Down to $O_{pf}$ | $p\mid m$ | $m/p$, all classes extending to $[I]$, each repeated $[O_f^\times:O_{pf}^\times]$ times | $p$ if $p\mid f$, otherwise $p-\kappa$ |

When $p\nmid m$, every down line is discarded. When $p\mid f$ and $p\nmid m$, the entire unweighted sum is therefore the **single** coefficient at $mp\,q_{O_{f/p}I}$, with multiplicity one. This proves the vertical identity observed in the catalog source beyond its tested conductors and fields. In particular at $p=2$ the form $x^2+20y^2$ has one surviving line, $x=0\bmod2$, landing at $2(x^2+5y^2)$. In contrast, the conjugates $(3,\pm2,8)$ of discriminant $-92$ land at the distinct oriented indices $2(2,\mp1,3)$ of the same total discriminant. Extension commutes with inversion, so the two images agree precisely when the image class has order dividing two.

## Local lines and multiplicities

The ascending, horizontal and descending lattice classification is classical in complex multiplication. We recall its argument to track normalization and units. [Sutherland, Lecture 22](https://ocw.mit.edu/courses/18-783-elliptic-curves-fall-2025/mit18_783_f25_lec22.pdf) · [Rosen and Shnidman, lattice conductor changes and path counts](https://doi.org/10.1007/s40993-017-0073-y)

Away from $p$ the multiplier order stays fixed. Locally identify $I_p$ with $R=(O_f)_p$ by an invertible-ideal generator. The sublattices are inverse images of lines in $R/pR$. If $p\mid f$, this algebra is the ring of dual numbers over $\mathbb F_p$, by using the basis $1,f\omega$ for an integral generator $\omega$ of $O_K$. Its only invariant line is the nilpotent ideal, whose inverse image is $p(O_{f/p})_p$. Globally the corresponding sublattice is $pO_{f/p}I$. If $p\nmid f$, the local order is maximal and its reduction is split, ramified, or a field. In these three cases the invariant lines are the norm-$p$ prime ideals modulo $p$, numbering two, one or zero. This description uses the quadratic algebra itself and remains valid in residue characteristic two.

A noninvariant line gives $R J_p=I_p$ after identifying the lattices. The multiplier contains $\mathbb Z_p+p R$, since $p I_p\subset J_p$. It fails to contain $R$, and local quadratic orders form the conductor chain, so it equals $(O_{pf})_p$. Conversely each ideal class of $O_{pf}$ extending to $[I]$ has a representative $J$ with $O_fJ=I$. At $p$, write $J_p=x(O_{pf})_p$, which gives $I_p=xR$ and index $p$. At other primes inclusion is equality. All representatives normalized this way form one orbit under $O_f^\times$, with stabilizer $O_{pf}^\times$. This proves the down multiplicity, including the Gaussian and Eisenstein exceptions. Replacing the sum of actual sublattices by a set of classes would lose that factor.

For an elementary admission test write $q=(a,b,c)$ for $ax^2+bxy+cy^2$. The affine lines $y=rx\bmod p$ have restricted coefficients $(a+br+cr^2,p(b+2cr),p^2c)$ and the vertical line has $(p^2a,pb,c)$. Thus a primitive input admits an affine line exactly when $a+br+cr^2=0\bmod p$, and the vertical line exactly when $c=0\bmod p$. This criterion tests the quadratic values and retains the required diagonal parity even in characteristic two.

## The discriminant-changing terms and the operator comparison

The two outer coefficient indices in Walling’s $T(p)$ formula are the input form multiplied and divided by $p$, with the latter term absent when the result is nonintegral. Their primitive class stays $[I]$. On formal index labels the scale-up component cannot in general factor through $[I]\mapsto[O_{f/p}I]$. For example $(1,0,45)$ and $(5,0,9)$ have the same extension in $O_1$ at $p=3$, as the source verifies. Their scale-ups $3(1,0,45)$ and $3(5,0,9)$ are inequivalent: dividing by the content recovers the first primitive form, which represents $1$, or the second, whose minimum nonzero represented integer is $5$. A test coefficient supported at one scale-up distinguishes the two index maps. The example concerns the maps on labels. Special modular forms may satisfy additional relations among their coefficients. The discriminant label alone records $mf$ up to the field discriminant and forgets this distinction.

To apply the result to a further operator $\Pi_p$, one needs its action on primitive and imprimitive indices, orientation convention, scalar and sublattice weights. If its fixed-discriminant component equals this counted middle sum, the table determines it by linearity. On primitive conductor-divisible inputs it suffices to establish equality on the single term with the weight from the first row. A seminar listing confirms the talk date but gives no formula for such an identification. This submission is a reduction of the catalog question and a complete determination of the specified Walling operator. [Seminar record](https://serin-hong.github.io/main/antseminar.html)

[The characteristic polynomial and verification](SPECTRUM.md) give the action on all imprimitive indices within the same discriminant.
