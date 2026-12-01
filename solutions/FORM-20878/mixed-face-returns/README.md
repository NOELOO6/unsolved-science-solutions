# Mixed tetrahedron subdivisions that return to their starting shape

Lin's Phase 34, Declaration 5.3 (P34-G1), proposes that every infinite face sequence which is not eventually constant \(010\) degenerates at every fixed ratio \(0<\lambda<1,\ \lambda\ne1/2\). The repeating sequence **\(011,010,010\)** refutes the conjecture for every such ratio and every nondegenerate starting tetrahedron. Every six steps the tetrahedron returns exactly to its initial ordered similarity class. Among the 28 alternating pairs of distinct letters, exactly two have a bounded branch away from the midpoint. Both even avoid \(010\). The source's specific \(000/010\) alternation does degenerate. [Versioned source, Definitions 2.1, 2.2, 2.6 and Declaration 5.3](https://doi.org/10.5281/zenodo.22914967) · [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/622)

## The six-step identity

Write \(x=\lambda\) and use six times the source's matrices throughout. This common scaling leaves every shape unchanged. For the two faces \(010\) and \(011\) the scaled matrices are
\[
 A=\begin{pmatrix}1+x&1-2x&4x-2\\-1-x&-1-x&-1-x\\0&3x&0\end{pmatrix},
 \qquad
 B=\begin{pmatrix}1+x&4-5x&1+x\\-1-x&2x-1&2x-1\\0&0&-3x\end{pmatrix}.
\]
Indeed the source lists \(A/6\) in (1). In switching the third antipodal point from \(P_{AD}\) to \(P_{BC}\), the centroid of the six possible points stays fixed. The second and third midpoint columns of \(A\) each acquire \(3(1-x,x,-x)^\top\), which gives \(B\). The vertex-based checker independently constructs all eight matrices this way.

Set \(d=9x(1-x^2)>0,\ e=9x(1-x)(2-x)\). Direct multiplication gives
\[
 A^3=dI,\qquad A^2B=
 \begin{pmatrix}d&e&e\\0&0&-d\\0&-d&0\end{pmatrix},\qquad (A^2B)^2=d^2I .
\]
Equivalently \(A^2B/d\) is an involution. In chronological order the six-letter block is \(BAABAA\). In the unscaled convention it acts on the basis by \(d^2 I/6^6\). Thus the Gram matrix at the end of the block is a positive scalar multiple of its initial value. Along the repeated word there are at most six ordered similarity classes. Its Ciarlet ratio (diameter divided by inradius) stays bounded. These identities also work with the reversed product convention, since the reversed three-letter product is conjugate to the one displayed.

## Aperiodic branches and arbitrarily prescribed excursions

The two six-letter blocks \(AAAAAA\) and \(BAABAA\) act by the same positive scalar. Any infinite concatenation visits only the similarity classes of the finitely many block prefixes. This yields uncountably many uniformly shape-regular sequences, including aperiodic ones with infinitely many occurrences of \(B\). There are \(2^m\) distinct choices through \(6m\) steps.

There is also a return after *any* prescribed finite prefix over \(A,B\). Projectively, \(A^{-1}=A^2\) and \(B^{-1}=A^2BA^2\), by the two displayed identities. Replace the inverse of each letter by its positive word in reverse order to undo the prefix. In particular one can concatenate excursions through every finite binary word, each followed by its return. A single such branch contains every binary factor and visits the starting shape infinitely often. Its Ciarlet ratio has an unbounded subsequence away from the midpoint because it contains excursions starting at the original shape and following \(B^n\) for unbounded \(n\); Phase 34's constant-letter classification proves degeneration on that branch. Uniformly bounded branches and branches with arbitrarily large excursions can therefore both violate the proposed limit.

## Classification of periodic words and of all 28 alternating pairs

For any given nonempty periodic block let \(P\) be its real nonsingular forward matrix product and let \(t,s,d_0\) be its trace, sum of principal minors of order two, and determinant. Write \(r=\sqrt[3]{d_0}\) with the real cube root. The periodic branch is shape-regular exactly when all the eigenvalues of \(P\) have equal moduli and \(P\) is diagonalizable over \(\mathbb C\). To see this, the Ciarlet ratio of linear images of a fixed simplex is comparable to the condition number of the linear map. For example, the diameter is comparable to its largest singular value by norm equivalence on edge vectors; the inradius is comparable to its smallest singular value by sandwiching the simplex between two balls and bounding the minimum width of its image. Fixed prefix maps change condition numbers by bounded factors. For unequal moduli the condition numbers of powers diverge exponentially. For a nontrivial Jordan block with equal moduli the normalized powers grow polynomially while their absolute determinants stay one, so the condition numbers also tend to infinity. The diagonalizable equal-modulus case has uniformly bounded normalized powers and inverses.

The characteristic polynomial is \(z^3-tz^2+sz-d_0\). Equal moduli require \(s=rt\), equivalently \(s^3=d_0t^3\). With this relation it factors as
\[
                 (z-r)(z^2-(t-r)z+r^2).
\]
The remaining two roots have modulus \(|r|\) exactly when \(-1\le t/r\le3\). Interior points give distinct roots. At \(t/r=-1\) require \(P^2=r^2I\); at \(t/r=3\) require \(P=rI\). This gives an exact decision for every periodic input block at a real algebraic subdivision ratio by polynomial arithmetic and sign tests.

For the 28 unordered distinct pairs (cyclic order is immaterial), the complete list away from \(1/2\) is

| Alternating faces | Only bounded ratio | Six-step return in integer scale |
| --- | --- | --- |
| \(001,110\) | \(1/11\) | \(-729000 I\), with each face scaled by \(66\) |
| \(100,101\) | \(1/4\) | \(-35721 I\), with each face scaled by \(24\) |

All other alternating branches degenerate, for all starting shapes. For example the \(000,010\) block has \(t=9x(1-2x),\ s=3(1-x^2)t\) and \(d_0=-243x^3(1-x)(1-x^2)<0\) in the six-times convention. At an off-midpoint ratio \(s/t>0>r\), so it cannot be bounded. In the two exceptional rows the two-step product has trace and second coefficient zero and the indicated determinant. Cayley–Hamilton gives the six-step return.

Here are reproducible details for the finite classification. All entries of a two-step matrix are quadratic, so \(t,s,d_0\) have degree at most \(2,4,6\). The checker recovers them exactly at seven integer nodes from the vertex formula. It evaluates \(s^3-d_0t^3\) and strips the roots \(0,1,1/2,1/4,1/11,3/4\), testing the interior nonmidpoint rational cases directly. Sturm division counts the distinct roots left in \((0,1)\). Exactly seven pairs have such a root, one apiece. Label faces by their three-bit numbers. The following intervals have endpoints \(j/1000,(j+1)/1000\).

| Pair | \(0,1\) | \(1,3\) | \(1,4\) | \(1,7\) | \(3,7\) | \(5,6\) | \(6,7\) |
| --- | --- | --- | --- | --- | --- | --- | --- |
| \(j\) | 85 | 116 | 122 | 183 | 715 | 24 | 985 |

On each interval exact signs exclude \(-1\le t/r\le3\). When \(s>0\) the obstruction is \(t^2>3s\); when \(s<0\) it is \(t^2>-s\). The verifier proves that both the sign of \(s\) and the strict obstruction persist throughout each closed interval, by a second Sturm count. It also checks all 28 mixed length-two and 168 primitive mixed length-three necklaces at \(1/3\). The only bounded necklace at those lengths is \(010,010,011\). Thus three is the shortest possible primitive mixed period that works uniformly at all off-midpoint ratios, and that uniform primitive period is unique up to rotation at length three.

## Verification

FaceReturn.lean proves the six-step scalar identity for arbitrary real \(x\) and arbitrary vectors, positivity of its scale on the admissible interval, and the explicit \(1/4\) counterexample. Run the independent classification with Python 3 and verify.py. It uses exact rational arithmetic and no third-party packages. The geometric interpretation, inverse construction and periodic-matrix criterion are proved above. Every sequence in the proof uses the source's labeled face children.
