# How many planar cosines give specified edge lengths?

In Problem 1 take positive edge lengths $b,c$ adjacent to an angle of integer sine $s\ge1$. In lattice normal form the primitive rays are $(1,0)$ and $(t,s)$, with $t$ a unit residue modulo $s$, and the vertices on them are $(c,0)$ and $(bt,bs)$. The opposite length is $a=\gcd(bt-c,bs)$. The forward formula and the inverse prime-sine example at unit lengths are due to the earlier Unsolved Science solution. We count the full inverse fiber for arbitrary lengths, angle sine and target. [Earlier accepted result](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30028/unbowedgod-integer-cosine-rule.json) · [Karpenkov, Problem 1](https://arxiv.org/abs/1712.01450)

Put $g=\gcd(b,c)$, $B=b/g$, $C=c/g$. Since $\gcd(Bt-C,B)=1$,
$$ a=g\gcd(Bt-C,s). $$
There are no solutions unless $A=a/g$ is an integer dividing $s$. Otherwise the number of ordered cosines $0\le t<s$ is the product over $p^e\parallel s$ of the following factors, with $h=v_p(A)$.

| Local condition | Number of unit residues modulo $p^e$ |
| --- | ---: |
| $p\mid BC$, $h=0$ | $p^{e-1}(p-1)$ |
| $p\mid BC$, $h>0$ | $0$ |
| $p\nmid BC$, $h=0$ | $p^{e-1}(p-2)$ |
| $p\nmid BC$, $0<h<e$ | $p^{e-h-1}(p-1)$ |
| $p\nmid BC$, $h=e$ | $1$ |

For $p\mid BC$, coprimality of $B,C$ and the unit condition on $t$ make $Bt-C$ a unit. Otherwise set $r=C/B\bmod p^e$. At valuation zero, remove the $p^{e-1}$ unit residues equal to $r\bmod p$. At a positive valuation below $e$, subtract the counts equal to $r$ at two successive powers. At exponent $e$ the unique possibility is $t=r$. The Chinese remainder theorem multiplies the independent counts and constructs all cosines by combining their residue classes. For $s=1$ the empty product is one if $a=g$. In the earlier unit-length prime-sine case the answer for $a=1$ is $p-2$, realized by residues $2,\ldots,p-1$.
