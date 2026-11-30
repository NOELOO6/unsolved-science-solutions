# Odd inversions at rank 19 and the first non-Eulerian residue family

For a permutation on $N$ positions, count inversions $(i,j)$ with $j-i\equiv h\pmod k$. Brenti's Conjecture 2.2 concerns $(k,h)=(2,1)$. Chapelier-Laget and Fromentin disproved it at $N=12$. Their Remark 2.1 suggests Coxeter rank 19 as the next possible failure. **The rank-19 distribution is unimodal.** Its coefficients at degrees 49, 50 and 51 are $117841872557091264$, $118378506417588276$ and $117841872557091264$. Two independent integer computations agree at all 101 degrees and account for all $20!$ permutations. This settles their specific finite prediction. Their question about infinitely many failures remains open. The site had already recorded the $S_{12}$ refutation in a specification audit. [Brenti's survey](https://arxiv.org/abs/2410.09897) · [Chapelier-Laget and Fromentin, Remark 2.1](https://arxiv.org/html/2412.19593v1) · [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/665)

## Exact computation with two different state spaces

Colour position $i$ by its parity. For any surviving colour word $s$, let $P_s$ count bijective assignments of the ranks $1,\ldots,|s|$ by their number of inversions between opposite colours. Place the largest rank at $i$. Its new inversions number $g(i,s)$, the positions of the other colour to its right. Consequently

$$P_\varnothing=1,\qquad P_s(q)=\sum_i q^{g(i,s)} P_{s\setminus i}(q).$$

Deletion retains the colours of the original positions. Swapping both colours leaves the answer invariant. Deletions anywhere in a monochromatic run have the same weight and successor, so one term times the length of the run suffices. Each assignment occurs once, grouped by the location of its largest rank. Starting with the alternating word gives the required polynomial.

For an independent check split the labelled positions into a set $A$ occupied by the smallest $\lfloor N/2\rfloor$ values and its complement $B$. The cross inversions have fixed count $c(A,B)$, the oppositely coloured pairs with the $B$ position first. Sum $q^{c(A,B)} P_A P_B$ over $A$. Here a separate labelled-bitmask recurrence places the *smallest* value and counts opposite colours to its left. Neither implementation uses fitted coefficients. Each polynomial can be evaluated at a power of two strictly larger than $N!$. Reading successive base digits recovers its coefficients because each coefficient is at most $N!$, including partial sums.

Value reversal complements every eligible comparison, so row symmetry is necessary. We also check the degree $\lfloor N/2\rfloor\lceil N/2\rceil$, total mass $N!$, and direct permutation enumeration through $S_8$. The full archived coefficient vectors show that every row from $S_{13}$ through $S_{28}$ is unimodal, extending the range $S_{13}$ through $S_{18}$ reported by the authors. The known $S_{12}$ valley is an independent control. [All 17 rows](https://github.com/NOELOO6/unsolved-science-solutions/blob/main/solutions/ARXM-30063/residue-inversions/odd-length.json) · [Hosted extended enumeration](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46433003360) [Hosted independent enumeration](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46432832655)

## Unimodality for every $k=N-2\ge3$

In Brenti and Carnevale's Conjecture 6.3 with $h=1$, gaps congruent to one are just the adjacent gaps when $k\ge N-1$. The first extra eligible edge appears at $k=N-2$. It connects the first and last positions and gives the statistic $D+[w_1>w_N]$, where $D$ counts ordinary descents. We prove unimodality for this entire first non-Eulerian family. [Brenti and Carnevale, §6](https://angelacarnevale.github.io/papers/desclassn.pdf)

Write $E_{r,i}$ for the Eulerian number on $r$ letters with $i$ descents and extend it by zero outside its range. In a cyclic rotation class, let $c$ count cyclic descents. There are $E_{N-1,c-1}$ such classes, since the unique representative ending at the maximum has one cyclic boundary descent. The $c$ cuts at a descent contribute exponent $c-1$ and the other $N-c$ cuts contribute $c+1$. Therefore the coefficient at $j$ is

$$f_j=(j+1)A_j+(N-j+1)A_{j-2},\qquad A_j=E_{N-1,j}.$$

Value reversal gives $f_j=f_{N-j}$. On the increasing half of the $A$ row,

$$f_j-f_{j-1}=(j+1)(A_j-A_{j-1})+(A_{j-1}-A_{j-3})+(N-j+1)(A_{j-2}-A_{j-3})\ge0.$$

This covers the entire first half for odd $N$, including the equality of the central Eulerian pair. For $N=2m$, only $f_m-f_{m-1}$ remains. Set $B_j=E_{2m-2,j}$ and $(u,v,w)=(B_{m-2},B_{m-3},B_{m-4})$. The Eulerian insertion recurrence $E_{r,i}=(i+1)E_{r-1,i}+(r-i)E_{r-1,i-1}$ and symmetry give

$$f_m-f_{m-1}=(m+2)^2(v-w)-2(u-v).$$

Two bounds control this difference for $m\ge3$. First, Eulerian gamma-positivity writes the $B$ row as a nonnegative sum of $q^a(1+q)^{2m-3-2a}$. In each summand contributing at $m-3$, the ratio of the preceding coefficient to that one is $(m-3-a)/(m+1-a)\le(m-3)/(m+1)$. A summand zero at that index also vanishes at the preceding index. Hence $(m+1)(v-w)\ge4v$. The gamma expansion also directly implies the ordinary Eulerian unimodality used above. [Eulerian gamma expansion](https://www.sciencedirect.com/science/article/pii/S0097316521000443)

Second, put $C_i=E_{2m-3,i}$ and let $d$ be a central value of row $2m-4$. Its two central values agree. The same recurrence gives $C_{m-2}=2(m-1)d$, $C_{m-3}\ge(m-2)d$, $u=(m-1)C_{m-2}+m C_{m-3}$ and $v\ge(m-2)C_{m-3}>0$. Consequently

$$u/v\le 2\left(1+\frac1{m-2}\right)^2+1+\frac2{m-2}\le11.$$

Now $(m+2)^2>5(m+1)$ for $m\ge3$. It follows that $(m+2)^2(v-w)>20v\ge2(u-v)$. Thus the middle step is strictly increasing. This proves the theorem for all $N\ge5$. The excluded $N=4$ row is $(1,8,6,8,1)$.

## A parabolic formula and its precise range

Chapelier-Laget and Fromentin also ask for parabolic formulas for the residue statistic in Questions 1.1 and 4.1. In type $A$ let $S$ be the $N-1$ gaps and write $w=w^I w_I$ for the right parabolic decomposition. Sorting each contiguous $I$-block erases its internal inversions and leaves the number of external inversions unchanged. Thus $\ell(w_I)=\ell(w)-\ell(w^I)$ counts the inversions whose entire gap interval lies in $I$. Independently selecting each gap with formal weight $x$ gives the polynomial identity

$$\sum_{I\subseteq S} x^{|I|}(1-x)^{|S|-|I|}\big(\ell(w)-\ell(w^I)\big)=\sum_{i<j,\ w_i>w_j}x^{j-i}.$$

For an inversion with gap $d$, summing over the unrestricted gaps contributes $(x+1-x)^{|S|-d}=1$. Reducing the polynomial modulo $x^k-1$ and taking the residue-$h$ coefficient therefore gives the requested statistic for **every** modulus and residue. Use $w^{-1}$ to exchange position and value conventions.

More generally, for a finite reduced Weyl root system, a root-weighted inversion statistic is a linear combination of standard parabolic factor lengths precisely when its weight is constant on each class of positive roots having the same simple support. Fix the right inversion convention $w(\alpha)<0$. The length of $w_I$ counts inverted roots supported in $I$, since $w^I$ sends the positive roots of the subsystem to positive roots and its negatives to negatives. Consequently a linear combination weights a root only by its support. To see that distinct root weights define distinct statistics, follow a path of simple left multiplications from identity to the longest element along a reduced expression. Each step adds exactly one right inversion, since a simple reflection flips the sign of only its simple root among positive roots. Each positive root is added once, so differences of the statistic recover its individual weight. For sufficiency extend the desired support weights $b(J)$ by zero to unused supports and take $c_I=\sum_{J\supseteq I}(-1)^{|J|-|I|}b(J)$. Then $\sum_{I\supseteq K}c_I=b(K)$ by Boolean inversion. Passing to $w^{-1}$ gives the left convention used in the paper's §4. [Coxeter inversion sets](https://doi.org/10.1112/plms.12624)

For example, the $B_2$ positive roots include $\alpha+\beta$ and $\alpha+2\beta$ with the same support and different heights, with $\beta$ the short simple root. The height class $2\bmod 3$ distinguishes them. No linear combination of standard parabolic quotient lengths on that side can represent that class, even allowing coefficients depending on the entire subset. Here quotient and factor lengths span the same space once full length is included. The criterion concerns this specific linear form of the question.

Run `python3 count.py` for the lightweight checks or `python3 count.py --large --output odd-length.json` for the full tables. `Residues.lean` proves the maximal-entry insertion step, the central coefficient identity and the decisive central inequality. Run `python3 parabolic.py` to check the entire parabolic polynomial on every permutation through six letters by independent block sorting. The cyclic enumeration, gamma argument and parabolic-support proof are written above.

[Hosted Lean compilation and axiom audit](https://github.com/NOELOO6/unsolved-science-solutions/actions/runs/46433087924)
