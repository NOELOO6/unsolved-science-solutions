# A seven-symbol, exponentially mixing queue input with maximal total-variation gap

For a two-server FCFS queue we construct bounded, positive, stationary input taking only seven distinct service/interarrival pairs. Its absolute regularity coefficients decay exponentially, its load is strictly subcritical, and its empty-start workload is at **total-variation distance one** from the minimal stationary law at every finite arrival. For any prescribed rate tending to zero, the example can simultaneously converge more slowly in first Wasserstein distance. The seven input values and the exponential input-mixing bound can be fixed independently of the prescribed rate.

Foss’s §1.1 asks about total-variation convergence with stationary ergodic input. An earlier catalogue counterexample by unbowedgod used an irrational rotation, a continuum of input values and a total-variation lower bound of $1/2$. We use its two-arrival maximum operation to obtain the finite-alphabet and mixing conclusions. We also give the complementary positive result for input on a common lattice and a rational-valued counterexample with a uniformly ergodic driving Markov chain. [Foss, §1.1](https://arxiv.org/abs/0909.0462) · [Earlier counterexample](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30039/unbowedgod-fcfs-two-server-tv-gap-lean4.json) · [Common-lattice and rational cases](LATTICE.md)

For the separate join-the-shortest-queue question in §2, we construct one exponentially mixing rational input with continuum many ergodic stationary queue-count laws, attaining the largest possible cardinality. A finite rational alphabet suffices for continuum many distinct workload laws. [Two-server routing construction](JSQ.md)

## A finite set of queue operations

Observe the sorted workloads just before each arrival. A service/interarrival pair $(\sigma,t)$ takes $(w_1,w_2)$ to the sorted pair $((w_1+\sigma-t)_+,(w_2-t)_+)$. Put $e=2$, $\alpha=\sqrt2-1$, $\xi=\sqrt3-1$, and $A=\mathbb Z+\mathbb Z\sqrt2$. Then $\xi\notin A$. Indeed, if $\sqrt3=r+s\sqrt2$ with integral $r,s$, squaring forces $rs=0$ by irrationality of $\sqrt2$; neither $r^2=3$ nor $2s^2=3$ is possible.

For $s\in\{0,\alpha,\alpha-1,-\alpha,1-\alpha\}$ put $d=e-s$. A two-arrival operation first uses $(d+4,d)$ and then $(7,5)$. Optionally place $(1,1)$ between them. For the states we use the exact updates are
$$
 (0,b)\ \longmapsto\ ((b-d)_+,4)
 \ \longmapsto\ (0,e+(b-d)_+).
$$
The optional step preserves the first coordinate and changes $4$ to $3$. Thus the memory operation is $b\mapsto\max(e,b+s)$. These formulas hold for $0\le b\le e+1$, since $1<d<3$ and the small coordinate stays below $3$. Every input is in $A^2$ and strictly positive. Over a two-arrival operation the sum of $\sigma-2t$ is $-1+s$; insertion of the optional step subtracts one more.

## Stationary driving sequence

On the integer arrival-time line take independent fair bits $Z_t$. Start a block at time $t$ whenever $Z_{t-1}Z_t=01$. These cuts have probability $1/4$, are at least two apart, and have unbounded gaps. The probability of seeing no cut in an interval of length $k$ is at most $(3/4)^{\lfloor(k-1)/2\rfloor}$ by testing disjoint pairs. Every sufficiently large specified gap length occurs with positive probability, and there are arbitrarily long blocks in the past almost surely by ergodicity.

In a block with $L$ arrivals, let $m=\lfloor L/2\rfloor$. Choose a nondecreasing unbounded depth function $j(L)\le\lfloor m/2\rfloor$. In its first $j$ operations follow the partial sums
$$ S_i=\{\xi+i\alpha\}-\xi,\qquad 0\le i\le j, $$
where $j=j(L)$ and braces denote fractional part. Each increment is $\alpha$ or $\alpha-1$. Retrace that path in the next $j$ operations and fill the remaining $m-2j$ operations with zero increments. When $L$ is odd, lengthen the first operation by its optional step. This fills the block exactly. At every operation boundary the partial sum is one of the $S_i$, and the final one is zero. Since $\xi\notin A$, $0<\xi+S_i<1$ for every $i$. The sequence of fractional parts is dense by irrationality of $\alpha$.

This shift-equivariant coding of the bits is stationary. It is also exponentially absolutely regular, uniformly over the depth function. For a gap of length $k$, split the underlying iid bits at $\lfloor k/2\rfloor$. Compute a copy of the entire output past up to time zero using only the left-hand bits, filling the missing right tail with deterministic alternating bits. Compute a copy of the entire output future from $k$ using only the right-hand bits and an alternating left tail. The copies are independent. If there is a cut strictly between $0$ and the split on the left, and another between the split and $k$ on the right, the copies agree with the actual half-lines. Each failure probability decays exponentially by the preceding gap bound. Coupling the joint law to the independent copies, and coupling their marginal product to that of the actual marginals, gives $\beta(k)\le C\exp(-ck)$ with absolute $C,c>0$.

Every complete block has $\sum(\sigma-2t)=-m-\mathbf1_{L\text{ odd}}\le-L/2$. The same mean inequality holds for the stationary sequence. For example sum complete blocks in a long interval and bound the two incomplete ends using bounded inputs and the exponentially decaying distribution of the length of the block containing any given time. Dividing expectations by interval length gives $\mathbb E\sigma-2\mathbb E t\le-1/2$.

## Stationary law and finite-time separation

At each block boundary take ideal memory $b=e+\xi$. In an operation whose starting and ending partial sums are $S,S'$, the ideal memory moves from $e+\xi+S$ to $e+\xi+S'$. At the intermediate arrival its small coordinate is $\xi+S'\in(0,1)$ and its other coordinate is $4$ or $3$. This defines a bounded stationary workload $V$ over all arrivals.

To see minimality, start empty at an earlier cut. The composition of $b\mapsto\max(e,b+s)$ over a whole block with zero total increment is
$$ b\longmapsto\max\big(b,\ e-\min_{1\le i\le m}S^{\rm block}_i\big), $$
where $S^{\rm block}_i$ are the partial sums after each operation, including the final zero. Hence the memory at a cut after several completed blocks is a running maximum. The past contains blocks of arbitrarily large depth and $\inf_i S_i=-\xi$. This backward maximum tends to $e+\xi$. Monotonicity of the queue updates and continuity across the finitely many remaining arrivals extend the convergence to every stationary arrival time. The backward trajectory from empty is monotone as its horizon increases; its cut subsequence reaches $V$. Thus $V$ has the minimal stationary workload law.

Finite-time workloads from empty lie in the countable set $A^2$: additions, positive parts and sorting preserve this set. Every ideal workload has one coordinate in $\xi+A$, which is disjoint from $A$. The fixed Borel event $\mathbb R^2\setminus A^2$ therefore has probabilities zero and one under the two laws, respectively, for each finite horizon. This yields the exact total-variation distance.

## Arbitrarily slow first Wasserstein convergence

Use the $\ell^1$ workload distance. The stationary and empty-start workloads driven by the same input are coordinatewise ordered. Their expected coordinate-sum difference is both the cost of this coupling and a lower bound for any coupling, since coordinate sum is 1-Lipschitz. Thus it equals the first Wasserstein distance. It tends to zero by stationarity of the driving sequence and bounded convergence of the monotone backward trajectories.

Fix any deterministic $r_n\to0$. Put $g_j=\min_{0\le i\le j}\{\xi+i\alpha\}>0$. Choose increasing $N_j$ so that $r_n\le g_j/8$ for all $n\ge N_j$. Choose increasing, finite gates $H_j\ge4j+2$ so that
$$ (N_{j+1}+1)\Pr\{\text{block containing time 0 has length }\ge H_{j+1}\}\le1/8. $$
This is possible because the two distances from time zero to its bounding cuts have exponential tails. Set $j(L)=\max(\{j:H_j\le L\}\cup\{0\})$ with positive gate indices. This preserves the required bound on depth and yields unbounded depths.

For $N_j\le n\le N_{j+1}$, the probability of a cut at $n$ and of every block containing one of $0,1,\ldots,n$ having length below $H_{j+1}$ is at least $1/4-1/8=1/8$. No independence between these events is needed. On this event the ideal memory at $n$ is $e+\xi$, while the finite one is at most $e+\xi-g_j$ by the whole-block maximum formula. If time zero lies inside a block, starting empty at its left cut dominates the trajectory newly started empty at zero and suffices for the upper bound. Nonnegativity of the coordinate-sum gap everywhere now gives $W_1\ge g_j/8\ge r_n$. The delay can therefore be imposed at every sufficiently large horizon, with the input alphabet, load slack bound and input mixing envelope held fixed.

The [Lean certificate](QueueMemory.lean) checks the workload updates, composition of their running maxima and the block slack inequality. The [exact checker](check.py) evaluates finite blocks in the additive group generated by $1,\sqrt2,\sqrt3$, checks the rational example, and simulates FIFO routing for both join-the-shortest-queue schedules.
