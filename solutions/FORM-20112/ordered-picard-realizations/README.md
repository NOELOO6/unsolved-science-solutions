# Closed orders and complete contracting metrics for Rus's Problem 7

Rus's Problem 7 asks how to choose convergence and order so that a Bessaga operator becomes an increasing Picard operator and its fixed point is the best upper bound for lower fixed points. Let \(A:X\to X\) have a fixed point \(p\). Say it is Bessaga when \(p\) is the only periodic point. Fix any contraction factor \(0<q<1\). An ordered realization below means a complete metric, a closed order relation in its product topology, and an order-preserving \(q\)-contraction \(A\). The convergence is metric convergence. The order can be required to be linear.

* Every Bessaga map has such a linear realization. It admits one with \(p\) greatest exactly when either all points reach \(p\) after finitely many steps or no point other than \(p\) does. In the mixed case the two kinds of nonfixed points must lie on opposite sides in every linear realization.
* With a **prescribed linear order**, the precise test is that every orbit eventually passes every strict cut on its way to \(p\), as stated below.
* With a **prescribed partial order and bounded metric**, the precise test is eventual avoidance of each incompatible principal cut by the full image \(A^nX\). If the test holds, there is a largest admissible distance function of diameter at most one.
* With a **freely chosen linear order and bounded metric**, a different obstruction appears: the finite hitting times must be uniformly bounded, and the integer height must be bounded below in each component disjoint from \(p\). The lower bounds may depend on the component.

Bessaga's classical converse supplies a complete contracting metric without an order requirement. Jachymski characterizes the bounded unordered case by the nested images. Szigeti and Nagy prove the algebraic monotonicity-preserving order extension theorem. The results here concern simultaneous metric convergence, closed comparisons and the position of the fixed point. [Rus, §8](https://doi.org/10.32219/isms.70.2_221) · [Bessaga](https://doi.org/10.4064/cm-7-1-41-43) · [Jachymski](https://doi.org/10.12775/TMNA.2000.014) · [Szigeti and Nagy](https://real.mtak.hu/13995/) · [Earlier catalog audit](https://github.com/Okidoki9903/unsolved-science/pull/814)

## A prescribed linear order

Assume \(A\) is nondecreasing for the given order and \(Ap=p\). A realization exists if and only if

\[
 \begin{split}
 x<p,\ y<p&\ \Longrightarrow\ A^n x>y\text{ eventually},\\
 x>p,\ y>p&\ \Longrightarrow\ A^n x<y\text{ eventually}.
 \end{split} \tag{1}
\]
Necessity follows because the orbit converges to \(p\) and each closed ray excluding \(p\) has open complement. These cuts also force \(x<Ax\le p\) on the lower side and \(p\le Ax<x\) on the upper side. For instance \(Ax\le x<p\) would keep every subsequent iterate at most \(x\).

On one side there cannot be both an \(x\) reaching \(p\) at time \(m\) and a \(y\) never reaching it. On the lower side (1) puts some \(A^n y\) above \(x\). Monotonicity then forces \(A^{m+n}y\ge A^mx=p\); all terms lie at most \(p\). Reverse inequalities on the upper side.

Here is an explicit metric proving sufficiency. Use the lower-side construction on each side, reversing its order on the upper side. If all points of that side hit \(p\), define \(h(x)=-\min\{n:A^nx=p\}\). If none hit, choose one \(u<p\) there. The strictly increasing sequence \(u_j=A^ju\) is cofinal by (1). For \(x\ge u\), set \(h(x)=\max\{j:u_j\le x\}\); for \(x<u\), set \(h(x)=-\min\{j:A^jx\ge u\}\). All the extrema exist. The height is nondecreasing toward \(p\); if \(Ax\ne p\), then \(h(Ax)\ge h(x)+1\). The last assertion follows by applying \(A\) to \(u_j\le x\), or by counting down the first crossing of \(u\). Define \(w(p)=0,\ w(x)=q^{h(x)}\) otherwise and set
\[
 d(x,x)=0,\qquad d(x,y)=\max(w(x),w(y))\quad(x\ne y). \tag{2}
\]
This is an ultrametric: the right side for two distinct endpoints is bounded by the maximum of the two distances through any third point. Every point except \(p\) is isolated. A Cauchy sequence either stabilizes or its radii go to zero, in which case it converges to \(p\). Indeed, arbitrarily late points of radius at least \(\epsilon>0\) force the entire Cauchy tail to coincide with one of them. The height increment gives \(d(Ax,Ay)\le qd(x,y)\).

To check closedness, only limits at \(p\) need attention. All points below a fixed \(y<p\) have height at most \(h(y)\), hence radius at least \(w(y)>0\); the upper-side argument is the reverse. Thus a pair of convergent comparable sequences cannot limit to an incomparable or reversed pair. This proves (1).

## Choosing the order and locating the fixed point

Call \(x,y\) equivalent when \(A^i x=A^j y\) for some \(i,j\ge0\). The component of \(p\) is the finite-hitting basin. On a component disjoint from \(p\), choose a reference \(v\) and put \(h(x)=j-i\) when \(A^ix=A^jv\). Different choices of \(i,j\) give the same value: two unequal time offsets would create a periodic tail. Heights go up by exactly one under \(A\). A change of reference adds a componentwise constant.

Place all finite-hitting nonfixed points below \(p\) and all nonhitting points above it. Use hitting height \(-\tau\) on the first side and synchronized integer heights on the second. Require that a higher height means closer to \(p\) in order on that side; leave equal-height ties incomparable except for equality. This preliminary partial order is preserved by \(A\). The Szigeti–Nagy extension theorem for acyclic unary maps refines it to a linear order still preserved by \(A\). The motion to larger heights ensures the strict cuts in (1). Alternatively (2) directly gives a complete metric and closedness for every such refinement. Exchanging the sides is allowed. If one kind is absent the whole space may be placed below \(p\). Conversely, the same-side obstruction proved above forbids a greatest \(p\) when both kinds are present; in the mixed case each kind must occupy exactly one side.

If a partial order is sufficient, \(p\) can always be greatest. Declare \(x\preceq y\) precisely when \(y=p\) or \(y=A^nx\) for some \(n\ge0\). Absence of other cycles gives antisymmetry, and \(A\) preserves the relation. Use (2) with the component heights just constructed. For fixed \(y\ne p\), every predecessor below \(y\) has radius at least \(w(y)\), so the lower ray is closed at \(p\); all upper rays contain \(p\). The relation is closed.

In all these realizations, \(x\le Ax\) implies \(x\le A^nx\) for every \(n\), hence \(x\le p\) by closedness. Since \(p\) itself is a lower fixed point, it is the **greatest lower fixed point** and the sharp upper bound requested by Rus. The order-dual statement holds for upper fixed points. Conversely a strict contraction with fixed point \(p\) cannot have any other periodic point.

## A bounded metric for a prescribed partial order

Suppose \(A\) preserves the given partial order and \(Ap=p\). Put \(I_n=A^nX\), so \(I_{n+1}\subseteq I_n\). There exists a bounded realization exactly if both of these tests hold for every \(y\):
\[
 p\not\le y\ \Rightarrow\ I_n\cap\downarrow y=\varnothing\text{ for some }n,\qquad
 y\not\le p\ \Rightarrow\ I_n\cap\uparrow y=\varnothing\text{ for some }n. \tag{3}
\]
For necessity, a bounded contractive metric puts the entire \(I_n\) into the ball about \(p\) of radius \(q^n\operatorname{diam}X\). The excluded principal rays are closed and omit \(p\).

For sufficiency, any \(y\ne p\) fails at least one of the comparisons with \(p\), so (3) implies \(b(y)=\max\{n:y\in I_n\}<\infty\). Set \(w(p)=0,\ w(y)=q^{b(y)}\) and use (2). The bound \(b(Ay)\ge b(y)+1\) whenever \(Ay\ne p\) proves contraction. Closedness follows from (3): near \(p\), the points of radius \(\le q^n\) are exactly \(I_n\), and all other points are isolated. If both coordinates limit to \(p\), reflexivity suffices. This proves the equivalence. With a linear order, (3) simply makes both cut crossings uniform over all starts.

Moreover this is the **pointwise greatest metric** among all \(q\)-contracting metrics of diameter at most one on this set. For \(x\ne y\) both belong to \(I_j\), where \(j\) is the smaller image depth (take \(b(p)=+\infty\)). Take any two \(j\)-step preimages. Their distance is at most one, so the distance of \(x,y\) is at most \(q^j=d(x,y)\). This comparison requires neither closedness nor completeness for the competing metric. The underlying unordered image-depth construction corresponds to Jachymski's bounded converse; (3) is the additional order test.

## A bounded metric with a freely chosen linear order

Precisely two conditions are needed, besides the Bessaga assumption:

1. All finite hitting times on the component of \(p\) have a common finite bound.
2. On each component away from \(p\), the synchronized integer height has a lower bound.

To prove necessity, first note that any side of \(p\) is preserved up to visits to \(p\). The iterates of each nonfixed point strictly approach \(p\) in order, by (1). If the finite hitting times were unbounded, they would be unbounded on at least one side. Choose there a penultimate point \(y\) with \(Ay=p\). Uniform crossing of its strict cut in (3) makes every starting point on this side reach \(p\) in at most one more step after the uniform crossing time. This is a contradiction.

Each nonhitting component lies entirely on one side because orbits in it meet. Within it, different heights force their order of proximity to \(p\). Indeed, after a common sufficiently long time both points are on the same reference tail, with the higher one strictly farther forward; reversing this order beforehand would contradict monotonicity. If its heights were unbounded below, fix \(y\) in the component and for every \(n\) pick \(x_n\) of height \(<h(y)-n\). Then \(A^nx_n\in I_n\) is still strictly farther from \(p\) in order than \(y\), contradicting (3).

Conversely, add a componentwise constant to make each nonhitting height nonnegative. On the finite basin take the common hitting-time bound minus the hitting time. Now choose and refine the same two-sided preliminary order as before. Formula (2) has diameter at most one and gives the realization. If \(X=\{p\}\) all statements hold directly.

For a concrete distinction, attach to \(p\) disjoint finite chains of lengths \(1,2,3,\ldots\), every chain ending at \(p\). Each nonfixed point has finite image depth, so there is a bounded complete contraction metric and even a compatible closed **partial** order by using the reachability order with the bounded image-depth metric. A bounded closed **linear** realization is impossible by condition 1. For the reachability order the predecessors of a fixed nonroot point form a finite segment of its own chain, verifying (3) directly.

## Verification

OrderedPicard.lean proves the ultrametric and contraction inequalities for general radius functions, the obstruction to mixing hitting and nonhitting points on one side, and the uniform-capture argument. The order extension, completeness and infinite-component classifications have the proofs above. The exact finite verifier constructs linear realizations for all 1,442 rooted labeled maps with the root fixed at label zero through six points and checks 1,365 fixed-point/order cases for prescribed finite chains.
