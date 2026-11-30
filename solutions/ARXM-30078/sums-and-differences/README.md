# Interval partners and a central Cantor difference with gaps at zero

Problems 11 and 12 of Głąb and Prus-Wiśniowski each ask for two kinds of achievable Cantorval partner. The interval partner always exists. The Cantorval-sum partner can fail in **both** problems. Problem 14 asks whether interior in a central Cantor difference must extend to zero. A two-term base-nine example gives an explicit interval in the difference and explicit gaps tending to zero. An additional tail estimate gives a direct counterexample for Problem 5 and the optimal constant in Problem 13. [Survey, §§1, 3](https://arxiv.org/html/2512.17285v1)

For a positive summable sequence $x$, write $E(x)$ for all its subsums. Combining two sequences realizes the Minkowski sum of their achievement sets. We use the real-line classification: an infinite achievement set is a Cantor set, a finite union of closed intervals, or a Cantorval. In particular, interior together with infinitely many gaps implies a Cantorval. A decreasing sequence fills an interval if each term is at most its tail. This follows by choosing successive digits while keeping the remainder in the tail interval. If the inequality holds eventually the set is a finite union of translates of a tail interval. A term larger than its tail produces the genuine gap between the tail and the term, since every earlier term is at least as large. [Survey, §1](https://arxiv.org/html/2512.17285v1)

## Problem 14. A central Cantor difference with interior away from zero

Take the positive series whose successive blocks are $(7,3)9^{-j}$, $j=1,2,\ldots$, and let $C$ be its achievement set. In block units the later blocks have total $R=10/8=5/4$. Both $3>R$ and $7>3+R$, so at every step the two tail cylinders are disjoint with a central gap. Thus $C$ is a central Cantor set. Multiplication by $4/5$ normalizes its convex hull to $[0,1]$ if desired. We give coordinates before normalization. The signed digits for $K=C-C$ are

$$
D=\{0,\ \pm 3,\ \pm 4,\ \pm 7,\ \pm 10\},\qquad K=\Big\{\sum_{j\ge1}d_j9^{-j}:d_j\in D\Big\}.
$$

Every residue modulo 9 occurs. Inductively the length-$m$ integer digit polynomials give every residue modulo $9^m$: choose the last digit in the required residue class, subtract it, divide by nine, and repeat. Appending zeros shows that the image of $K$ modulo one contains all the $9$-adic grid points. By compactness it is the whole circle.

In fact $[30/81,31/81]\subset K$. Given $t\in[0,1]$, there is an integer $c$ with $t+c\in K$, necessarily $c\in\{-2,-1,0,1\}$ since $K\subset[-5/4,5/4]$. For these four offsets, respectively, choose signed digits $(e,d)=(4,-4),(3,4),(3,3),(4,-7)$. In each case $9e+d+c=30$. Prepending $e,d$ to the expansion of $t+c$ proves $(30+t)/81\in K$.

For every $j\ge1$, $K$ misses the open interval
$$
9^{-j}(5/4,7/4).
$$
If the first nonzero digit occurs by position $j$, the absolute value is at least $9^{-j}(3-R)$ by the reverse triangle inequality. If all of those digits vanish, the absolute value is at most $9^{-j}R$. This proves $0\notin\operatorname{int}(C-C)$ despite its explicit interior. The survey prints $C$ in the conclusion; its discussion and the underlying difference-set question concern $C-C$. This example addresses that stronger interpretation. Earlier papers give sufficient conditions for difference Cantorvals. [Filipczak and Nowakowski](https://doi.org/10.1007/s00025-023-01940-4) · [Part II](https://arxiv.org/abs/2307.08102)

## Problems 11 and 12. The interval partner exists

In fact let $X=E(x)$ be *any* infinite achievement set of a positive summable sequence. Extract positive terms $w_1,w_2,\ldots$ with $w_{j+1}\le w_j/16$. Construct a new sequence in blocks, the $j$th block consisting of one $3w_j$ and $b_j/2$ copies of $2w_j$. For $j\ge2$ take $b_j$ to be the least even integer at least $w_{j-1}/w_j+2$. Choose any even $b_1\ge6$ large enough that $(b_1+4)w_1\ge\sum x_i$. Write $V$ for its achievement set. Its finite block digits, in units of $w_j$, are exactly
$$
0,\quad 2,3,\ldots,b_j+1,\quad b_j+3 .
$$

The central consecutive digits alone produce a translated interval. After subtracting their first digit, each level has digits $0,\ldots,b_j-1$, and $(b_{j+1}-1)w_{j+1}\ge w_j$. In general such grids fill their hull if the remaining full digit span is at least the current mesh: the consecutive translates of the tail hull overlap, and the diameters of the successive tail hulls tend to zero. The block series converges, since $(b_j+3)w_j\le w_{j-1}+7w_j$ for $j\ge2$.

There are infinitely many gaps. The remaining mass after block $j$ is at most $w_j+8\sum_{i>j}w_i\le (1+8/15)w_j<2w_j$. Every term of that block and every preceding block is at least $2w_j$. Hence $V$ is an achievable Cantorval. Adding the selected $x$-term $w_j$ to each block fills *all* digits from zero through $b_j+4$. The augmented blocks therefore fill an interval $[0,L]$, and $L\ge\sum x_i$ by construction. The unselected $x$-terms have total $S\le L$. Their achievement set contains both $0$ and $S$ and lies between them, so adding it gives exactly $[0,L+S]$. This proves the interval-partner assertion for both problems.

## Why the other partner can fail

For a sequence $z$, put $F_z(t)=\sum_{z_i<t}z_i$. Suppose a sequence $x$ satisfies
$$
F_x(t)\ge t-\exp[-1/(4t^2)]
$$
for all sufficiently small positive $t$. Then $E(x)+E(y)$ is a finite union of intervals for **every achievable partner $E(y)$ of positive Hausdorff dimension**.

Indeed, choose $0<d<\dim_H E(y)$ and $S=\sum y_i$. There are at most $S/t$ terms at least $t$. Their prefix choices give at most $2^{S/t}$ intervals of length $F_y(t)$ covering $E(y)$. The diameter tends to zero, and for sufficiently small diameters every cover of $E(y)$ has sum of $d$th powers at least one. It follows that $F_y(t)\ge 2^{-S/(dt)}$. This eventually exceeds $\exp[-1/(4t^2)]$. The combined sequence therefore has mass at least $t$ strictly below every sufficiently small term of size $t$. The eventual interval-filling criterion applies. For partners containing an interval the same proof needs only ordinary length in place of Hausdorff measure.

Here is a convenient test for the hypothesis. Sort $x$ in decreasing order and let $r_n$ be its tail. If eventually
$$
x_n-r_n\le\exp[-1/x_n^2],
$$
then $r_n\ge x_n/2$ eventually. Take the last $n$ with $x_n\ge t$, so that $F_x(t)=r_n$. If $r_n<t$, then $x_n<2t$ and $t-r_n\le x_n-r_n\le\exp[-1/(4t^2)]$, as required.

**A Cantor example for Problem 11.** Start with remaining mass $R=1$. At each step choose $\epsilon=(R/100)\exp(-100/R^2)$, emit $x=(R+\epsilon)/2$, and continue with $R'=R-x$. The new remaining mass is positive and less than $R/2$, so these are the actual tails. The terms decrease. At each step $x-R'=\epsilon>0$ and $\epsilon\le\exp(-1/x^2)$. All cylinders split with a strict central gap, giving an achievable Cantor set. Its sum with every achievable Cantorval is a finite union of intervals.

**A Cantorval example for Problem 12.** Again start with $R=1$ and choose the same $\epsilon$. Put $w=(R+\epsilon)/13$. Emit the block $(3,2,2,2,2)w$ of total $11w$, and continue with $R'=R-11w=2w-\epsilon$. These positive remainders decrease geometrically. The blocks are in decreasing term order because the next $3w'$ is smaller than $2w$. The final $2w$ exceeds its tail by precisely $\epsilon\le\exp[-1/(2w)^2]$ (use $2w\ge2R/13$). Every earlier term of the block is covered by its tail. Thus this sequence passes the test and has infinitely many gaps. It also has interior: its digits include $2,3,\ldots,9$ in every block. The span available from later central digits is $7R'/11\ge w$ because $100\epsilon\le R$. The translated consecutive grids therefore fill an interval by the overlap argument above. This supplies the required Cantorval with no achievable Cantorval-sum partner.

These two conclusions concern partners that are themselves Cantorvals. The earlier theorem constructs *Cantor-set* partners for a given Cantorval, and the earlier examples where repeated sums stay Cantorvals need a different base set. [Marchwicki, Nowakowski and Prus-Wiśniowski](https://arxiv.org/abs/2309.01589)

## Two other tail bounds

**Problem 5.** Set $r_n=2^{-n}-4^{-n}/4$ for $n\ge0$ and $x_n=r_{n-1}-r_n$ for $n\ge1$. Writing $u=2^{-n}$ gives $x_n=u-3u^2/4$ and $r_n-x_n=u^2/2>0$. The terms are positive and decreasing. After omitting $h_n$ of the first $n$ terms, the subsums of the retained sequence are covered by at most $2^{n-h_n}$ intervals of length $r_n$, of total length at most $2^{-h_n}$. Infinitely many omissions therefore give a null set, whereas finitely many omissions leave an interval-filling tail. No subsequence gives a Cantorval. This proof applies more generally whenever $\sup_n 2^n r_n<\infty$ and the original tail fills an interval term by term. Cavalcante has posted a separate negative answer for the more restrictive geometric-subsequence Question 6; the nongeometric example here uses only elementary length estimates. [Cavalcante's preprint](https://doi.org/10.5281/zenodo.21726480)

**Problem 13.** The constant three is optimal. For the normalized middle-thirds set the terms are $2/3^n$, the tails are $3^{-n}$, and the double sum fills $[0,2]$ by ternary expansion with digits $0,1,2$ scaled by two. Replacing three by any smaller positive base would give the hypothesis and a false nullity conclusion. For the $h$-fold sum the sharp analogous constant is $h+1$: use at most $(h+1)^n$ tail intervals of length $h r_n$, and use ordinary base-$(h+1)$ expansion for sharpness.

## Verification

[Subsums.lean](Subsums.lean) checks all nine residues, separation of nonzero signed digits, the explicit interval certificate, and the algebra of the two partner constructions. [check.py](check.py) verifies the finite digit sets, lifts all residues through four levels, checks the explicit carry table and tests the scale and tail inequalities with exact rational arithmetic. The compactness, covering and infinite-series arguments are given in the proofs above.

## Cumulative catalog coverage

Brean0 proved the earlier counterexamples for Problems 9, 24 and 32. This cumulative submission incorporates those three results by reference and adds the five numbered questions proved above, bringing coverage from three to eight. We reran the earlier contribution’s exact verifier successfully for all three. Authorship of its proofs remains with its original contributor. [Original proofs and verifier](https://github.com/Okidoki9903/unsolved-science/tree/main/submissions/solutions/ARXM-30078/artifacts/brean0-disproofs-p9-p24-p32-achievement-sets)
