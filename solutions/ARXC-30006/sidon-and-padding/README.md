# Counting, recognizing and unfolding Costas arrays

We answer the rate question in Problem 4, give a symmetry and an exact recognition criterion for Problem 22, compute the minimum padding in Problem 26, and prove a range of Problem 12 on common differences. The problem numbers refer to [Drakakis's catalog](https://arxiv.org/abs/1102.5727).

## 4. The leading logarithmic rate of the density

Let C(n) count order-n Costas permutations. Their graphs have unique directed nonzero differences. This is equivalent to being Sidon, allowing equal summands: a collision a+b=c+d with a different unordered pair is equivalent to a−c=d−b with a≠c, and the converse follows by rearrangement. Each permutation is determined by its graph, so C(n) is bounded by the number of Sidon subsets of the n-by-n grid. Sang June Lee's counting theorem in dimension two gives **C(n) ≤ exp(O(n))**. Alternatively encode each point as 2nx+y. Two sums in this encoding agree precisely when their two coordinate sums agree, since both y-sums lie in [0,2n−2]. The one-dimensional Sidon counting theorem in an interval of length 2n² gives the same bound. These are applications of published counting theorems. [Lee, Theorem 1.2](https://arxiv.org/abs/1405.4227) · [Kohayakawa, Lee, Rödl and Samotij](https://www.math.tau.ac.il/~samotij/papers/Sidon.pdf)

At every order with C(n)>0, one therefore has log(n!)−O(n) ≤ −log(C(n)/n!) ≤ log(n!). Stirling's formula gives **−log(C(n)/n!) = n log n + O(n)** along all such orders. Equivalently the liminf over all orders of the ratio to n log n equals 1, assigning an infinite negative log to density zero. Welch arrays supply infinitely many nonempty orders. This sharpens the exponent scale in the exponential density bound of Warnke, Correll and Swanson. Existence at every order and monotonicity between consecutive orders remain separate questions. [Warnke, Correll and Swanson](https://mathweb.ucsd.edu/~lwarnke/CostasArrayExponentialDecay.pdf)

## 22. A binary reciprocal symmetry and an exact recognition certificate

Write q=2^m, m≥2, M=q−1. Indices and values are the nonzero residues modulo M in their standard representatives. A Golomb G2 permutation satisfies β^{f(i)}=1+α^i for primitive α,β. Let k=f(1)−f(−1) modulo M. Then

    f(i)−f(−i) = ki (mod M),       f(2i) = 2f(i) (mod M),       gcd(k,M)=1.

Indeed, (1+α^i)/(1+α^(−i))=α^i. Taking logarithms to base β identifies the slope at i=1 as k=log_β α. Squaring gives the second identity. Thus the full reciprocal difference profile is determined by two array entries. These identities use the standard Zech logarithm for finite-field addition. [Zech representation](https://flintlib.org/doc/fq_zech.html)

One can also recognize the family exactly and recover the primitive defining polynomial. For any candidate permutation first require gcd(k,M)=1. Over F₂ form the gcd D of the cyclotomic polynomial Φ_M(X) and all polynomials 1+X^{ki mod M}+X^{f(i)}. The array is G2 **if and only if D has positive degree**. Every root β of Φ_M has exact order M because M is odd, and belongs to F_q. A root of D produces the primitive pair (β^k,β) satisfying every required equation. Conversely every realizing β is a root. In the positive case D is one irreducible polynomial of degree m. Indeed for two such roots β,γ the map carrying β^j to γ^j and zero to zero is multiplicative. It preserves 1+β^h for every residue h by the defining equations and invertibility of k (for h=0 the sum is zero). Scaling this rule gives preservation of every sum. Hence it is a finite-field automorphism and γ is a Frobenius conjugate of β. All m conjugates occur, and Φ_M is squarefree. This also recovers the number φ(M)²/m of distinct arrays from the primitive pairs.

## 26. Exact minimum column height for arbitrary Golomb rectangles

For w columns and h rows, send (x,y) to Hx+y with H≥h. For each horizontal lag j let V_j contain vertical differences for the pairs oriented to the right. Include positive vertical differences at j=0. Distinct planar differences ensure one occurrence per member of V_j. A collision of positive ruler distances from different lags has H times the lag difference equal to a difference of two vertical differences of absolute value at most 2h−2. Consequently the lags are adjacent. Exactly the heights H=v−u with v in V_j and u in V_{j+1} are excluded. The single-height test is the folding criterion of Drakakis and Rickard. [Drakakis and Rickard, Theorem 1 and Remark 3](https://www.m-hikari.com/ces/ces2010/ces5-8-2010/drakakiskCES5-8-2010.pdf)

To obtain *all* counts together, set P_j=Σ_{v in V_j} X^{h−1+v} and Q_j=Σ_{u in V_j} X^{h−1−u}. In Σ_j P_j Q_{j+1} the coefficient at 2h−2+H counts height-H collisions. The first zero for h≤H≤2h−1 is the minimum admissible height; subtract h for the minimum blank-row count. The last height is always admissible. For t marks the procedure uses O(t²) pair insertions and O(w) polynomial multiplications of degree O(h), hence soft-O(t²+wh) bit operations with fast multiplication, including logarithmic index and coefficient costs. The executable packs the coefficients into exact integers with enough space to preclude carries. In reverse, for any proposed H the quotient and remainder of each ruler mark give its grid coordinates. Equal vector differences would imply equal ruler differences. Testing distinct rows and columns and coverage decides whether the result is a permutation array. Translation fixes the chosen origin.

### A strict improvement for both basic finite-field families

Every exponential Welch W1 array, its transpose, and every Golomb G2 array, of order n≥3, admits a height **strictly below 2n−2**. For n≥5 one of 2n−3, 2n−4, 2n−5 works. Transposition of G2 interchanges its two generators. The earlier unfolding paper reports empirical evidence for reducing padding in algebraic families. Here the field orders are unbounded; the theorem is for the basic families specified above.

Index rows and columns from 1 and write x(y) for the column of row y. At H=2n−k, a collision uses two adjacent horizontal lags. Write their initial and final rows respectively as (b,n+1−a) and (n+1−d,c). All offsets are positive. Subtracting both vertical differences gives a+b+c+d=k+2, and the adjacent horizontal lags force

    x(c)−x(n+1−d)−x(n+1−a)+x(b)=1.                  (*)

For an exponential Welch array n=p−1, x(y) is log_g(y) plus a constant modulo p−1, for primitive g. Exponentiating (*) forces g=bc/(ad) in F_p. For k=3 the possible values are 2 and 1/2. For k=4 they are 1,3,1/3,4,1/4. The lists are disjoint modulo every prime p≥11, so one of the first two heights works.

For the transposed Welch array x(y)=s g^y modulo p for a nonzero scale s. Then (*) forces 1/s=g^b+g^c−g^{1−a}−g^{1−d}. For G2, let n=q−2 and α^{x(y)}=1−β^y. Exponentiating (*) yields

    α = β^{a+d} [b]_β [c]_β / ([a]_β [d]_β),      [j]_X=1+X+⋯+X^{j−1}.

All denominators are nonzero for primitive order above seven. Simultaneous failure at the three heights would require one rational form from each k=3,4,5 to have a common value. The supplied integer certificate checks all 80 distinct triples in each family. For each triple it cross-multiplies two equalities, removes powers of X and monic factors dividing X^j−1 for 1≤j≤7, and computes a nonzero integer resultant or a nonzero constant polynomial. The removed monic factors divide those same polynomials after reduction, so cannot eliminate a root of order above seven. Every possible characteristic divides one of the integers obtained. They leave only characteristic 2 for transposed Welch, and 2 or 7 for G2. Direct polynomial gcds in each exceptional characteristic, again stripping small-order roots, exclude every triple, including over extensions. For small primitive orders the fields yielding n≥3 are q=5,7,8 (p=5,7 for W1); direct tests cover all generators and shifts. They also check the three-height assertion when n≥5.

## 12. Many common short vectors at unequal orders

Take arbitrary Costas arrays of orders n≤N. For any integer t≥1 put Q={0,…,t−1}² and w(d)=(t−|d₁|)_+(t−|d₂|)_+. With r_A(d) counting directed pair differences, the total coincidence count of the n t² sums A+Q is Σ_d r_A(d)w(d). Their support has at most (n+t−1)² points. Cauchy–Schwarz bounds the nonzero part below by n²t⁴/(n+t−1)²−nt². Each r_A(d) for d≠0 is zero or one. Repeating for the other array and subtracting the total nonzero weight t⁴−t² gives a lower bound for the sum of w over their common nonzero differences:

    t⁴ [(n/(n+t−1))² + (N/(N+t−1))² − 1] − (n+N−1)t².

If N=o(n²), choose √N ≪ t ≪ n. The arrays then share (1−o(1)) of the entire difference weight. More explicitly if n≤N≤n²/200, take t=ceil(n/4). Each squared ratio is at least 16/25, and (n+N)/t²≤32/200. The common weight is at least (3/25)t⁴, hence at least (3/25)t² different directed vectors satisfy |d₁|,|d₂|<t. This extends the comparable-order conclusion to orders separated by unbounded factors. The unrestricted disparity question remains open. [Equal and adjacent orders](https://doi.org/10.1155/2008/456034) · [Earlier algebraic-family results](https://doi.org/10.3934/amc.2009.3.35)

## Verification

Run `python3 recognize.py`, `python3 fold.py`, and `python3 eliminate.py` with standard Python. Recognition is compared with independent field arithmetic on every permutation at q=4,8 and all generated arrays at q=16,32. The padding checker compares every candidate height with direct integer ruler differences for all small-family arrays and 312 small Golomb rectangles. The elimination proof is exact over the integers and prime fields. `Costas.lean` checks the displacement–Sidon equivalence, adjacent-lag and boundary arithmetic, and weighted inclusion–exclusion. The published counting theorem, field recognition proof, and energy estimate are justified in the text.
