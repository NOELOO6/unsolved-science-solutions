# Strong limit points of shifted ratios for pretentious multiplicative functions

Let $f$ be completely multiplicative of modulus one, and fix $h\ge1$. Write $R_h(n)=f(n+h)\overline{f(n)}$. De Koninck, Kátai and Phong's Conjecture 2 asks whether, for $h=1$, the existence of a strong logarithmic limit point implies the existence of a strong ordinary limit point. “Strong” means convergence along one set of positive lower density of the indicated kind. For every fixed positive shift, the ordinary and logarithmic strong points coincide. They exist exactly when some integral power of the function agrees with an archimedean twist outside a prime set of finite reciprocal sum. The final section proves the ordinary-density direction using moving logarithmic windows. [Original paper, Conjecture 2](https://ac.inf.elte.hu/Vol_049_2019/doi/425_49.pdf)

## Prime criterion

Suppose there exist a Dirichlet character $\chi$ modulo $q$ and real $t$ such that
$$
 \sum_{p\nmid q}\frac{1-\Re(f(p)\overline{\chi(p)}p^{-it})}{p}<\infty.
$$
This is the usual finite pretentious distance to a character twist. Let $S$ contain exactly the primes $p\nmid q$ for which $f(p)\ne\chi(p)p^{it}$. Then the following are equivalent for **every** fixed shift $h$:

1. $R_h$ has a strong ordinary limit point.
2. $R_h$ has a strong logarithmic limit point.
3. $\sum_{p\in S}1/p<\infty$.

The two weighted empirical laws converge to the same probability on the circle. In the summable case it is purely atomic, and its atoms are precisely the strong points for both densities. The mass of an atom equals the maximum lower density obtainable by a convergent subsequence of this kind, for either density. In the divergent case the law has no atoms. In particular very small nonzero errors at all primes can destroy every strong point even at finite pretentious distance.

## The common law

Lift $\chi$ to a unit-modulus completely multiplicative function $\chi^*$ by assigning 1 at primes dividing $q$ and keeping its values at all other primes. At primes outside $q$ take $\theta_p\in(-\pi,\pi]$ with $e^{i\theta_p}=f(p)\overline{\chi(p)}p^{-it}$. The hypothesis is equivalent to $\sum \theta_p^2/p<\infty$. Write the residual real additive function as $A(n)=\sum_{p\nmid q}\theta_p v_p(n)$. The factor $((n+h)/n)^{it}$ tends to one. The character ratio and the exceptional primes dividing $q$ give a factor $U(n)$ determined by $q$-adic data. More explicitly it uses the valuations at $p\mid q$ of $n,n+h$ and the residues modulo $q$ of their $q$-free parts. After bounding those finitely many valuations it is periodic to arbitrary accuracy in density, since the excluded prime-power divisibilities have arbitrarily small density.

On the probability side take independent Haar-uniform $p$-adic integers $N_p$. Put $D_p=v_p(N_p+h)-v_p(N_p)$ and $b=v_p(h)$. Their individual laws are
$$
 \Pr(D_p=0)=1-2p^{-b-1},\qquad
 \Pr(D_p=+j)=\Pr(D_p=-j)=p^{-b}(1-1/p)p^{-j}\quad(j\ge1).
$$
Indeed, if $p^b$ does not divide $N_p$ the valuations agree. Conditioned on divisibility, divide by $p^b$ to obtain two residues differing by a unit. At most one is divisible by $p$, and its exact valuation has the indicated geometric mass. In particular $E D_p=0$ and $E D_p^2\ll1/p$ with an absolute constant uniform in $h,p$. The series $Z=\sum_{p\nmid q}\theta_pD_p$ converges in mean square and almost surely by the independent mean-zero finite-variance-sum theorem. The limiting circle law is the law of $Ue^{iZ}$, where $U$ is the factor just described evaluated on the independent coordinates at $p\mid q$.

For a finite prime cutoff this follows by CRT, first truncating valuations and then letting the truncation grow. To pass to all primes let $B$ be the additive tail restricted to $p>Y$, $p\nmid q$. The Turán–Kubilius inequality at $X=x+h$ gives one center $m_X$ with
$$
 \frac1X\sum_{n\le X}|B(n)-m_X|^2
 \ll\sum_{p>Y}\theta_p^2\sum_{j\ge1}j^2/p^j
 \ll\sum_{p>Y}\theta_p^2/p .
$$
Here and below tail-prime sums omit divisors of $q$. Subtract that same center in both terms of $B(n+h)-B(n)$ and bound its square by twice the sum of their squared deviations. Thus its upper mean square tends to zero as $Y\to\infty$, for each fixed $h$. Bounded Lipschitz test functions now give the ordinary weak limit. Partial summation gives the identical logarithmic limit. This argument uses a classical additive-function inequality; existing correlation formulas also treat pretentious multiplicative functions. [Elliott, Turán–Kubilius inequality](https://www.cambridge.org/core/journals/canadian-journal-of-mathematics/article/highpower-analogues-of-the-turankubilius-inequality-and-an-application-to-number-theory/C37775409012A89187EDFE7D2951C844) · [Klurman, correlations](https://arxiv.org/abs/1603.08453)

## Detecting and attaining atoms

If the reciprocal sum diverges, then infinitely many active primes in $S$ have $D_p\ne0$ almost surely. This follows by independence and Borel–Cantelli, since only finitely many primes divide $h$. Condition on the absolute jump sizes. The signs of the nonzero real summands are independent fair signs. For any $m$, fix all signs except the first $m$ active signs in increasing prime order. A prescribed real sum can occur for at most $\binom{m}{\lfloor m/2\rfloor}$ of the $2^m$ choices. Indeed equal signed sums of positive magnitudes correspond to an antichain of subsets. Letting $m$ tend to infinity proves that $Z$ is atomless. The circle map has countable fibers, and the factor $U$ is independent, so the circle law is atomless too. Any subsequence converging to $w$ has upper density at most the limiting law's mass at $w$, by enclosing it eventually in each closed ball around $w$. The same argument applies to logarithmic density. [Erdős, signed-sum bound](https://www.renyi.hu/~p_erdos/1945-04.pdf)

If the reciprocal sum converges, only finitely many nonzero jumps occur almost surely. The values of $U$ form a countable set, since its valuations are integers and its character values belong to a finite group. The resulting product law is purely atomic. More strongly the de-twisted arithmetic ratio has an actual level set of natural density equal to each atom mass. For a finite prime cutoff and finite cap on local valuations this is the CRT statement. Omitting larger exceptional primes affects only integers where such a prime divides $n$ or $n+h$. The upper density of this union is at most $2\sum_{p\in S, p>Y}1/p$: count the two sets of multiples up to $x+h$ and use the exact bound $\lfloor(x+h)/p\rfloor\le(x+h)/p$. The same truncation error holds on the probability side. Therefore the exact level frequencies converge uniformly over levels, even if different local configurations yield the same phase. Along each such level the archimedean ratio tends to one. Partial summation and the closed-ball bound prove the claimed maximum densities.

## Unconditional characterization of the logarithmic class

For any unit-modulus completely multiplicative $f$, and each fixed $h\ge1$, the following are equivalent:

* $R_h$ has a strong logarithmic limit point.
* For some integer $K\ge1$ and real $u$, the set $\{p:f(p)^K\ne p^{iu}\}$ has finite reciprocal sum.
* $f(n)=n^{iv}b(n)a(n)$ with $b$ completely multiplicative of bounded finite order and $a$ completely multiplicative supported on a reciprocal-summable set of primes (its values there are arbitrary).

The equivalence of the last two descriptions follows prime by prime, with $v=u/K$. No common exceptional phase is required. The description shows that membership of the logarithmic class is independent of the positive shift.

**Necessity.** Let $w$ be a strong logarithmic limit with witnessing lower density $\delta>0$. Write $\mu_x$ for the harmonic empirical probability measure of $R_h$ through $x$, normalized by the harmonic sum. Fix $M>8/\delta$. The nonnegative trigonometric polynomial
$$
 J_M(z)=M^{-2}|1+z+\cdots+z^{M-1}|^2
$$
has $J_M(1)=1$, Haar mean $1/M$ and nonnegative Fourier coefficients summing to one. In a sufficiently small fixed arc about $w$, $J_M(z\bar w)>1/2$. For all sufficiently large $x$ the arc has $\mu_x$-mass at least $\delta/2$, so the polynomial has integral at least $\delta/4$. Subtracting its constant term shows that some $1\le k(x)<M$ has $|\widehat\mu_x(k(x))|\ge\delta/8$. The frequency may depend on $x$.

Apply the contrapositive of Tao's quantitative two-linear-form correlation theorem with window from 1 to $x$ and fixed forms $n,n+h$. For every sufficiently large integer $x$ there are a character $\chi_x$ of bounded modulus and $|t_x|\ll x$ such that $\mathbb D(f^{k(x)},\chi_x n^{it_x};x)\ll1$. The constants may depend on $h,\delta$ only. Put $L=M!$, taking $M$ integral. Raising each model to the power $L/k(x)$ gives, by the distance triangle inequality, a bounded-distance character-twist model for the **same** function $f^L$ at **every** large integer $x$. Moduli stay bounded and frequencies stay $O_{h,\delta}(x)$ because $M$ was fixed. Klurman–Mangerel's Lemma 2.5 applies to this sequence of integer scales: there is one fixed $\chi,t$ with $\mathbb D(f^L,\chi n^{it};\infty)<\infty$. The witnessed strong point powers to $w^L$, so the prime criterion above forces exact equality to that twist outside a reciprocal-summable set. Raising once more to the order of $\chi$ removes the character, absorbing its finite set of bad primes. [Tao, Theorem 1.3](https://doi.org/10.1017/fmp.2016.6) · [Klurman and Mangerel, Lemma 2.5](https://arxiv.org/abs/1707.07817)

**Sufficiency.** Suppose $f^K$ meets the prime criterion. Its ratio has a purely atomic limiting law. The logarithmic law for $f$ itself exists. Indeed its Fourier coefficient at each nonzero integer $j$ is the logarithmic self-correlation of $f^j$ on the two forms (or its conjugate). A pretentious $f^j$ has a limiting ratio law by the argument above. A nonpretentious $f^j$ has a pretentious power, namely $(f^K)^j$, so is strongly aperiodic by Charamaras–Mountakis–Tsinas, Corollary 2.7. Its coefficient tends to zero by Tao's theorem. Compactness and uniqueness of Fourier coefficients yield one weak logarithmic limit $\mu$. Under $z\mapsto z^K$ its image is the purely atomic law of $f^K$. Since the map has finite fibers, $\mu$ is purely atomic as well. [Charamaras, Mountakis and Tsinas, Corollary 2.7](https://doi.org/10.1112/jlms.70292)

For completeness, each atom $w$ of mass $m>0$ is strong, with an actual witnessing logarithmic density $m$. Take nested open balls $B_j$ shrinking to $w$. Choose increasing cutoffs $N_j$ so that at every $x\ge N_j$ the harmonic frequency of $B_j$ is at least $m-1/j$ (Portmanteau). Keep $n$ in block $[N_j,N_{j+1})$ when $R_h(n)\in B_j$. By nesting, up to each $x$ in block $j$ this set contains all hits to $B_j$ after $N_1$. Its lower density is at least $m$, and the closed-ball upper bound gives the reverse inequality. This proves sufficiency without assuming natural convergence of the unweighted correlations of finite-order multiplicative functions.

## Passing from logarithmic to ordinary strong points

In fact the reverse implication in Conjecture 2 holds for the entire class just characterized. More precisely, every logarithmic strong point is also an ordinary strong point, for every fixed positive shift. The argument uses the moving-window form of the correlation theorem and the finite-level approximation available after removing the archimedean factor.

Take the representation $f(n)=n^{iv}b(n)a(n)$ above, and write $V(n)=R_h(n)((n+h)/n)^{-iv}$. Fix any sequence of windows $(x/\omega,x]$ with $\omega\to\infty$ and $x/\omega\to\infty$, normalized by their harmonic mass $\log\omega+o(1)$. The empirical laws of $V$ on these windows converge weakly to the same $\mu$. To see this, repeat the Fourier proof for each fixed $j$. For strongly aperiodic powers, Tao's Theorem 1.3 explicitly allows every such $\omega$. For pretentious powers the ordinary prefix mean has a limit. If a bounded sequence has partial sums $Ly+o(y)$, partial summation on the window gives normalized harmonic mean $L+o(1)$: the error is bounded by the supremum of the relative prefix error past $x/\omega$ times $1+O(1/\log\omega)$. Removing the archimedean ratio changes test functions uniformly by $o(1)$ on the window. [Tao, Theorem 1.3, full window range](https://arxiv.org/abs/1509.05422)

The laws of $V$ are tight **on finite sets of exact values**. Given $\epsilon>0$, discard indices at which a prime in the exceptional tail divides $n(n+h)$, and indices with a valuation beyond a fixed cap at any of the remaining finitely many exceptional primes. As in the prime criterion, the ordinary upper density of this discarded set is less than $\epsilon$. At every remaining index $V$ belongs to a fixed finite set $F_\epsilon$, because $b$ has bounded order. The upper harmonic frequency of the discarded set is at most $\epsilon$ along every diverging window under consideration: apply partial summation to its prefix count bounded above by $(\epsilon+o(1))y$, dropping the negative lower boundary term.

Let $w$ be an atom of mass $m>0$ and choose $\epsilon<m/2$. Take an open ball around $w$ omitting every element of $F_\epsilon$ other than $w$. Weak convergence makes the lower window frequency of this ball at least $m$. Therefore the exact level set $E=\{n:V(n)=w\}$ has lower window frequency at least $m-\epsilon>0$ along **every** such sequence of windows.

If $E$ had lower ordinary density zero, choose $x_j\to\infty$ with $d_j=|E\cap[1,x_j]|/x_j\to0$. Take $\omega_j=\min(\sqrt{x_j},1/\sqrt{d_j})$, with the second entry infinite if $d_j=0$. Both $\omega_j$ and $x_j/\omega_j$ tend to infinity. The entire harmonic mass of $E$ on this window is at most $(\omega_j/x_j)|E\cap[1,x_j]|=\omega_jd_j\to0$, a contradiction. Thus $E$ has positive lower ordinary density, and $R_h(n)\to w$ along $E$. Conversely, an ordinarily strong witnessing set is logarithmically strong by partial summation. The two sets of strong points coincide. This proves the 2019 Conjecture 2 in its original shift-one form and the stated fixed-shift extension. It does not assert an ordinary asymptotic frequency for the individual finite-order ratio levels.

The limiting-distribution problem for real additive differences has classical antecedents. [Hildebrand, *An Erdős–Wintner theorem for differences of additive functions*](https://doi.org/10.1090/S0002-9947-1988-0937247-0)

The previous official result refutes the common-phase descriptions in Conjectures 1 and 3. Its two-prime example is consistent with the criterion above, which permits independent phases at different exceptional primes. [Earlier contribution](https://github.com/Okidoki9903/unsolved-science/pull/712)

Run `python3 verify.py` for direct prime-power residue enumeration, exact rational CRT checks, and signed sums. `RatioAtoms.lean` verifies the centered-shift inequality, the local mass identities and strict sign flips under subset inclusion. The distributional and density conclusions use the written proof and its analytic inputs.
