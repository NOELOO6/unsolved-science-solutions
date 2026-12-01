# Recovering the reflector lengths from the isotropic survival curve

For $n\ge3$ define $B_{n,L}(d)=(d-|L-(n-1)d|)_+$. For all sufficiently large $t$, the distributional second derivative of (1) has the following continuous, nonnegative density, with terms taken only when $t>nh$:
$$
 P''(t)=\frac{2}{\pi A}\sum_{n,L}
 \frac{n^2h}{t^2\sqrt{t^2-n^2h^2}}\,
 B_{n,L}\!\left(\frac{\sqrt{t^2-n^2h^2}}n\right).\tag{3}
$$
Repeated lengths are included with multiplicity. There is no singular term at $t=nh$ since all $L>0$. On compact late-time intervals the sum is finite.

For a fixed direction, the conditional length in (1) linearly interpolates the sequence $f_n=(L-(n-1)d)_+$ at integer $z$. Its distributional second derivative in $z$ is the sum of atoms of weights $f_{n-1}-2f_n+f_{n+1}=B_{n,L}(d)$ at the integers. Scaling $z=t v/h$ gives an atom of weight $(v/h)B_{n,L}$ at $t=nh/v$. Test against a smooth compactly supported time function and integrate over $\theta$. The inverse map has derivative $v/(t\sin\theta)$, so the resulting density is (3). Directions outside the fixed small-angle cutoff cannot contribute for large $t$: on the support of a pulse $d\le L/(n-2)$ and $n$ tends to infinity for angles inside the cutoff. Conversely if $n\ge3$ is bounded, its formal pulse in (3) has bounded $t$, and if $n$ grows all pulses eventually lie inside the cutoff.

For one fixed $n,L$, the open support in $t$ has lower endpoint, interior corner and upper endpoint respectively
$$
\sqrt{(nh)^2+L^2},\qquad
\sqrt{(nh)^2+(nL/(n-1))^2},\qquad
\sqrt{(nh)^2+(nL/(n-2))^2}.\tag{4}
$$
This follows by solving $(n-2)d<L<nd$ and $L=(n-1)d$. In particular the entire $n$-th cluster of pulses is at $nh+O(1/n)$. Different large $n$ produce disjoint clusters. For fixed unequal lengths $L<L'$, eventually $nL/(n-2)<L'$, so their pulses within the cluster are also disjoint. A repeated length contributes by multiplying the density on its pulse.

From the support alone, list the successive connected components of $\{P''>0\}$ after any late time. The limsup of the distances between consecutive left endpoints is $h$: intra-cluster distances tend to zero and once per cluster a distance tends to $h$. With $h$ known each sufficiently late left endpoint $a$ identifies $n$ by rounding $a/h$ and then gives $L=\sqrt{a^2-(nh)^2}$ **exactly**. From the value of the density at the interior corner, (3) recovers the multiplicity of $L$ divided by $A$, since the individual positive factor depends only on the now known $n,h,L$. This quotient covers the case of unknown width as well.

Therefore two tables in this class have identical sufficiently late normalized survival curves if and only if their heights and their finite length measures $A^{-1}\sum_i\delta_{L_i}$ agree. Necessity follows from (3)–(4) and sufficiency from (1), using a common angular cutoff (the integrand outside the smaller cutoff vanishes for sufficiently late times). For a known width the complete multiset is determined. The horizontal positions and the order of the intervals are genuinely invisible to these data.
