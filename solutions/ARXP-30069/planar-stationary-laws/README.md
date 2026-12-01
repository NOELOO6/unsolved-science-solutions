# Stationary laws for the two-dimensional FA-1f spin system

For every vacancy parameter $0<q<1$, **every** stationary law of the nearest-neighbor Fredrickson–Andersen one-spin-facilitated model on $\mathbb Z^2$ has the form
$$\theta\,\pi_q+(1-\theta)\,\delta_{\mathbf1},\qquad 0\le\theta\le1.$$
Here $\pi_q$ is the product law with vacancy probability $q$, and $\mathbf1$ is completely occupied. The result requires no spatial invariance. It answers the stationary-measure question (Conjecture 3) for the planar FA-1f model. Martinelli–Shapira–Toninelli prove the non-translation-invariant detailed-balance theorem in dimension one, and discuss the two-dimensional boundary term in §2.1. Their classification in higher dimensions applies to translation-invariant FA-1f laws. Jahnel–Köppl treat reversible spin systems with positive rates under their assumption R3; kinetic constraints here can turn rates off altogether. [Martinelli–Shapira–Toninelli](https://arxiv.org/abs/2510.20461) · [Jahnel–Köppl](https://arxiv.org/abs/2303.10640) · [Martinelli, ICM survey](https://doi.org/10.1137/25M180425X)

We prove more. For any finite-range, bounded, nonnegative binary heat-bath constraint $c_x$ independent of the spin at $x$, every stationary law in dimensions one and two satisfies detailed balance. The constraints may vary with $x$. For arbitrary initial laws the time-averaged squared local currents vanish with explicit rates. This rules out nonconstant time-periodic laws. The arguments concern lattice spins in a glass model; a vacancy is a zero spin.

## A boundary estimate without a logarithmic loss

Put $p=1-q$. The rates of $0\to1$ and $1\to0$ are $pc_x$ and $qc_x$. Rescale time so $c_x\le1$. Write $\nu_t$ for the current law and mix it with the stationary $\pi_q$ with any small weight $\delta>0$. This gives another trajectory, with strictly positive finite marginals. Until taking a limit, use this regularized law. For a finite box $V$, a site $x\in V$ and a fixed pattern on $V\setminus\{x\}$, let $u=p\nu_t(0,\mathrm{pattern})$, $v=q\nu_t(1,\mathrm{pattern})$. Let $A,B$ be the corresponding flows with $c_x$ inserted inside the expectations. Thus $0\le A\le u$, $0\le B\le v$. Define
$$\alpha_V(x)=\sum_{\mathrm{patterns}}(A-B)\log(A/B),$$
with zero contribution when both flows vanish. Regularization ensures that whenever the constraint is possible both flows are positive. Log-sum gives $\alpha_V(x)\le\alpha_W(x)$ for $V\subseteq W$.

Differentiating $H_V(t)=H(\nu_{t,V}\mid\pi_{q,V})$ gives the contribution $(B-A)\log(u/v)$ from the pair. If the entire constraint is visible in $V$, this equals $-(A-B)\log(A/B)$. Otherwise keep only positive contributions. If $u\ge v$ a positive contribution requires $B>A$, so $A+B\le2v$; when $v\ge u$ the reverse argument gives $A+B\le2u$. Consequently on the contributing pairs
$$ (A+B)|\log(u/v)|^2\le2\min(u,v)|\log(u/v)|^2\le2\max(u,v),$$
where $z^2e^{-z}\le4/e^2<1$ for $z\ge0$. Summing the maxima costs at most $\sum(u+v)\le1$. Since $(A-B)\log(A/B)\ge2(A-B)^2/(A+B)$, Cauchy–Schwarz bounds the sum of positive contributions **at one boundary site** by $\sqrt{\alpha_V(x)}$. There is also the absolute bound 1 there: $|A-B|\le\min(u,v)$ on that sign and $ze^{-z}\le1$. The argument uses the sign of the entropy influx before estimating the logarithm.

## Nested boxes and a reciprocal sum

Let $V_n=[-rn,rn]^d\cap\mathbb Z^d$, with $r\ge1$ covering the interaction range. Put $s_n=|V_n\setminus V_{n-1}|$, $D_n(t)=\sum_{x\in V_{n-1}}\alpha_{V_n}(x)$. For stationary laws write $d_n=D_n$. More generally let $d_n=T^{-1}\int_0^T D_n(t)dt$. The sequence is nondecreasing. All boundary-site $\alpha_{V_n}$ sum to at most $D_{n+1}-D_n$ by log-sum monotonicity. Hence
$$ d_n\le E_n+\sqrt{s_n(d_{n+1}-d_n)},\qquad d_n\le E_n+s_n.\tag{1}$$
Here $E_n=0$ under stationarity and otherwise one can take $E_n=|V_n|\log(1/\min(p,q))/T$. Indeed the integrated entropy derivative costs at most $H_{V_n}(0)/T$, and Cauchy–Schwarz applies across sites and time.

Take a common bound $E\ge E_n$ up to $R$ and put $a_n=(d_n-E)_+$. Whenever $a_n>0$, (1) gives $a_n\le s_n$ and $a_{n+1}\ge a_n+a_n^2/s_n$. Taking reciprocals yields
$$ \frac1{a_n}-\frac1{a_{n+1}}\ge\frac1{s_n+a_n}\ge\frac1{2s_n}.$$
It follows for $m<R$ that
$$d_m\le E+2\Big(\sum_{n=m}^{R-1}1/s_n\Big)^{-1}.\tag{2}$$
For stationary laws in $d=1,2$, $s_n=O(n^{d-1})$. The reciprocal sum diverges, giving $D_m=0$ for every $m$. Thus in every finite cylinder containing the constraint the two flows agree, also after $\delta\downarrow0$. This is precisely detailed balance; reversibility follows on the cylinder core by pairing the two directions of each flip.

For arbitrary initial laws, fix $m$. In one dimension choose $R\asymp T^{1/2}$ in (2), obtaining $d_m=O_m(T^{-1/2})$. In dimension two take $R\asymp T^{1/4}$, obtaining $d_m=O_m(1/\log(2+T))$ for large $T$. Lower semicontinuity of the nonnegative pair divergence and Fatou's lemma remove regularization, uniformly in the initial law. In particular (by Cauchy–Schwarz and $\sum(A+B)\le1$), the time average of the squared sum of the absolute currents at a fixed site in a fixed cylinder obeys these same rate bounds. A periodic continuous trajectory has therefore zero current everywhere at every time and is constant.

In the weak topology, for any neighborhood of the closed set of reversible laws the proportion of time outside that neighborhood tends to zero. Indeed each nonreversible law has a nonzero continuous finite-cylinder current, and finitely many strictly positive thresholds for such currents cover the compact complement. This statement concerns the proportion of times. The universal pointwise local-convergence and exponential-rate conjectures in the source remain open.

## Identifying the reversible laws for planar FA-1f

Detailed balance equates the ratio $\nu(\eta_V)/\pi_q(\eta_V)$ across any legal single flip in $V$ that is facilitated by a vacancy **inside** $V$. This holds even on the boundary of $V$: sum the identities on an enlarged box, since that interior neighbor forces the constraint to equal one in all extensions. In a connected finite square every nonempty vacancy set can be grown to the whole square, adding neighboring sites, and the same paths can be reversed. All non-fully-occupied patterns on $V$ therefore have the same ratio to $\pi_{q,V}$. Their total mass is $1-\nu(V\text{ full})$, so the common ratio is $(1-\nu(V\text{ full}))/(1-p^{|V|})$. As the squares exhaust the plane this tends to $1-\nu(\{\mathbf1\})$. For every fixed finite pattern, summing over extensions and keeping the all-occupied case separate gives the mixture in the theorem. Both components are stationary. The same argument applies to the biased annihilating branching process, whose boundary facilitation is not always one: first use detailed balance on an enlarged box and cancel the known positive constraint separately in every extension before summing.

For the planar two-spin-facilitated model FA-2f, Theorem 2.10 of the source now applies to any stationary law on the component whose bootstrap closure is completely vacant. Thus on that component the Bernoulli product is the unique stationary law, again with no spatial-invariance hypothesis. More generally the same corollary holds for the planar models satisfying the internal-spanning hypothesis of that theorem.

The hosted [Lean certificate](ShellBalance.lean) checks the favorable-flow bound, reciprocal step, telescoping inequality and finite weight cancellation. The [exact finite checker](check.py) exercises entropy bounds, detailed-balance transitions and shell estimates. The infinite-volume and classification arguments are given above.

A complementary finite-seed result for §6 is proved in [GROWTH.md](GROWTH.md).
