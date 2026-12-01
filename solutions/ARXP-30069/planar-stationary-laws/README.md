# Stationary Laws for the Two-Dimensional Fredrickson–Andersen (FA-1f) Spin System

## Abstract

We prove that for every vacancy parameter $q \in (0, 1)$, **every** stationary probability measure of the nearest-neighbor Fredrickson–Andersen one-spin-facilitated (FA-1f) model on $\mathbb{Z}^2$ is a convex combination

$$\nu = \theta\,\pi_q + (1 - \theta)\,\delta_{\mathbf{1}}, \qquad \theta \in [0, 1],$$

where $\pi_q$ is the product Bernoulli measure with vacancy probability $q$ and $\delta_{\mathbf{1}}$ is the Dirac mass on the completely occupied configuration $\mathbf{1}$. No spatial-invariance assumption is imposed, resolving the planar stationary-measure problem (Conjecture 3 of Martinelli–Shapira–Toninelli, [arXiv:2510.20461](https://arxiv.org/abs/2510.20461)) for FA-1f.

The proof establishes a much more general reversibility theorem: for **any** nonnegative, uniformly bounded, finite-range binary heat-bath constraint $c_x$ independent of the spin at $x$ (allowing arbitrary spatial inhomogeneity and vanishing flip rates), every stationary law in dimensions $d \in \{1, 2\}$ satisfies detailed balance. The key analytic ingredient is a sign-sensitive boundary relative-entropy influx estimate that avoids any logarithmic loss in box volume or regularization weight, bounding each boundary site's positive entropy influx simultaneously by $1$ and by $\sqrt{\alpha_V(x)}$. Coupled with log-sum monotonicity across nested boxes $V_n = [-rn, rn]^d \cap \mathbb{Z}^d$, this yields a reciprocal shell inequality whose divergence in $d = 1, 2$ forces vanishing local currents.

For arbitrary initial laws, the same telescoping inequality yields uniform quantitative time-averaged decay rates for local entropy production and squared local currents: $O(T^{-1/2})$ in $d = 1$ and $O(1/\log(2 + T))$ in $d = 2$. In particular, no nonconstant time-periodic laws exist, and the fraction of time spent outside any weak neighborhood of the reversible laws tends to zero. As corollaries, we obtain the same classification for the planar biased annihilating branching process (BABP) and remove the spatial-invariance hypothesis from the uniqueness theorem for planar FA-2f on the completely-vacant bootstrap-closure component. A complementary result proving almost-sure linear continuous-time growth of vacancy cardinality from any finite seed in $d = 1$ (and order $t/\log(2+t)$ in $d \ge 2$) is documented in [GROWTH.md](GROWTH.md). Core algebraic inequalities are formalized in Lean 4 ([ShellBalance.lean](ShellBalance.lean)), and exact finite-volume rational checks pass in under $0.1$ seconds ([check.py](check.py)).

---

## 1. Introduction, Context, and Main Results

Kinetically constrained models (KCMs) are reversible lattice Glauber dynamics modeling glassy relaxation, in which a spin at site $x \in \mathbb{Z}^d$ is permitted to update toward the product Bernoulli equilibrium $\pi_q$ only when a local neighborhood constraint $c_x(\eta)$ is satisfied. Because $c_x(\eta)$ may vanish identically on blocked configurations, standard positivity assumptions for reversible spin systems fail, creating frozen configurations (such as the all-occupied state $\mathbf{1}$) and making the classification of *all* stationary laws—without assuming translation invariance—delicate even in low dimensions.

For a vacancy parameter $q \in (0, 1)$ and $p := 1 - q$, let $\Omega = \{0, 1\}^{\mathbb{Z}^d}$, where $\eta(x) = 0$ denotes a **vacancy** and $\eta(x) = 1$ denotes an **occupied** site. Let $\pi_q$ be the product Bernoulli measure on $\Omega$ with $\pi_q(\eta(x) = 0) = q$ and $\pi_q(\eta(x) = 1) = p$. Given nonnegative, uniformly bounded, finite-range kinetic constraints $\{c_x\}_{x \in \mathbb{Z}^d}$ such that $c_x(\eta)$ depends only on $\{\eta(y) : 0 < \|y - x\|_\infty \le r\}$ for a fixed range $r \ge 1$ (and is therefore independent of $\eta(x)$), the single-site heat-bath generator on local cylinder functions $f : \Omega \to \mathbb{R}$ is

$$(\mathcal{L}f)(\eta) = \sum_{x \in \mathbb{Z}^d} c_x(\eta)\big[p\,\mathbf{1}_{\{\eta(x)=0\}} + q\,\mathbf{1}_{\{\eta(x)=1\}}\big]\big(f(\eta^x) - f(\eta)\big),$$

where $\eta^x$ denotes $\eta$ with the spin at $x$ flipped. In the nearest-neighbor **Fredrickson–Andersen $k$-spin-facilitated model** (FA-$k$f, $r = 1$), $c_x(\eta) = 1$ if $x$ has at least $k$ vacant nearest neighbors and $c_x(\eta) = 0$ otherwise. In the nearest-neighbor **biased annihilating branching process** (BABP), $c_x(\eta)$ is proportional to the number of vacant nearest neighbors of $x$.

| Setting | Hypotheses | Known status & attribution |
| --- | --- | --- |
| General positive-rate reversible spin systems | Positive flip rates (assumption R3) | Reversibility of stationary laws in $d \le 2$ proved by Jahnel–Köppl ([arXiv:2303.10640](https://arxiv.org/abs/2303.10640)); does not apply when kinetic constraints turn rates off. |
| KCMs in $d = 1$ | Degenerate kinetic constraints, no translation invariance | Non-translation-invariant detailed balance proved by Martinelli–Shapira–Toninelli ([arXiv:2510.20461](https://arxiv.org/abs/2510.20461); see also Martinelli's ICM survey [DOI:10.1137/25M180425X](https://doi.org/10.1137/25M180425X)). |
| FA-1f in $d \ge 2$ | Translation-invariant stationary laws | Classification proved by Martinelli–Shapira–Toninelli ([arXiv:2510.20461](https://arxiv.org/abs/2510.20461)); the non-translation-invariant $d = 2$ boundary term was discussed in §2.1 and left open (Conjecture 3). |
| **General finite-range KCMs in $d \in \{1, 2\}$** | **Arbitrary bounded nonnegative $c_x$ (spatially inhomogeneous, possibly zero); no translation invariance** | **Theorem 1 (this work)**: detailed balance for every stationary law; uniform $O(T^{-1/2})$ ($d=1$) and $O(1/\log(2+T))$ ($d=2$) time-averaged current decay; no nonconstant periodic laws. |
| **Planar FA-1f and BABP ($d = 2$)** | **No spatial-invariance assumption** | **Theorem 2 (this work)**: every stationary law is $\theta\pi_q + (1-\theta)\delta_{\mathbf{1}}$ ($\theta \in [0, 1]$), resolving Conjecture 3 in $d = 2$. |
| **Planar FA-2f and internal-spanning KCMs ($d = 2$)** | **No spatial-invariance assumption** | **Corollary 1 (this work)**: $\pi_q$ is the unique stationary law supported on the completely-vacant bootstrap-closure component (combining Theorem 1 with [arXiv:2510.20461](https://arxiv.org/abs/2510.20461), Theorem 2.10). |
| **FA-1f finite-seed cardinality growth** | **Any nonempty finite initial vacancy set $A$** | **Complementary theorem ([GROWTH.md](GROWTH.md))**: linear a.s. continuous-time growth of vacancy count in $d = 1$ and $t/\log(2+t)$ lower bound in $d \ge 2$ (§6 of [arXiv:2510.20461](https://arxiv.org/abs/2510.20461)). |
| Pointwise convergence, exponential rates, and $d \ge 3$ non-TI laws | — | **Open**: universal pointwise convergence $\nu_t \to \pi_q$, exponential convergence rates, and non-translation-invariant stationary laws in $d \ge 3$ (where $\sum s_n^{-1} < \infty$) remain open. |

*Upstream status:* Submitted as [PR #3066](https://github.com/Okidoki9903/unsolved-science/pull/3066) on `Okidoki9903/unsolved-science` (currently open; no competing resolution of Conjecture 3 exists on `main`).

### Main Theorems

**Theorem 1 (Detailed Balance and Quantitative Current Decay in $d = 1, 2$).** *Let $d \in \{1, 2\}$, $q \in (0, 1)$, and let $\{c_x\}_{x \in \mathbb{Z}^d}$ be any uniformly bounded, nonnegative, finite-range family of binary heat-bath constraints (range $\le r$, $c_x$ independent of $\eta(x)$, not necessarily translation invariant). Then:*

**(a)** *Every stationary probability measure $\nu$ satisfies detailed balance at every site $x \in \mathbb{Z}^d$ on every finite box $V$ containing the constraint support of $x$, and is therefore reversible on local cylinder functions.*

**(b)** *For every initial probability measure $\nu_0$, with $\nu_t = \nu_0 P_t$, every fixed $m \ge 1$, and every $x \in V_{m-1} = [-r(m-1), r(m-1)]^d \cap \mathbb{Z}^d$, the time-averaged local entropy production $d_m = T^{-1}\int_0^T D_m(t)\,dt$ and the time-averaged squared total local current $T^{-1}\int_0^T J_{V_m}(x; \nu_t)^2\,dt$ obey uniform bounds independent of $\nu_0$:*

$$\frac{1}{T}\int_0^T J_{V_m}(x; \nu_t)^2\,dt \le \frac{1}{2T}\int_0^T D_m(t)\,dt \le \begin{cases} O_m(T^{-1/2}), & d = 1, \\ O_m\!\left(1/\log(2+T)\right), & d = 2, \end{cases}$$

*for all sufficiently large $T$.*

**(c)** *Every weakly continuous time-periodic trajectory $t \mapsto \nu_t$ has zero local current everywhere at all times and is constant. Moreover, for every open neighborhood $\mathcal{U}$ of the closed set $\mathcal{R}$ of reversible measures in the weak topology on $\mathcal{P}(\Omega)$,*

$$\lim_{T \to \infty} \frac{1}{T}\int_0^T \mathbf{1}_{\{\nu_t \notin \mathcal{U}\}}\,dt = 0.$$

**Theorem 2 (Complete Classification of Stationary Laws for Planar FA-1f).** *For every $q \in (0, 1)$, every stationary probability measure $\nu$ of the nearest-neighbor FA-1f spin system on $\mathbb{Z}^2$ (without any spatial-invariance hypothesis) has the form*

$$\nu = \theta\,\pi_q + (1 - \theta)\,\delta_{\mathbf{1}} \qquad \text{for some } \theta \in [0, 1].$$

*The identical classification holds for the nearest-neighbor biased annihilating branching process (BABP) on $\mathbb{Z}^2$, and more generally for any bounded nearest-neighbor kinetic constraint on $\mathbb{Z}^2$ that vanishes when all four neighbors are occupied and is strictly positive whenever at least one neighbor is vacant.*

**Corollary 1 (Planar FA-2f and Internal-Spanning KCMs).** *For the nearest-neighbor planar FA-2f model (and any planar KCM satisfying the internal-spanning hypothesis of Theorem 2.10 of Martinelli–Shapira–Toninelli [1]), $\pi_q$ is the unique stationary probability measure supported on the set of configurations whose bootstrap-percolation closure is completely vacant, with no spatial-invariance hypothesis.*

---

## 2. Regularization and Boundary Entropy Influx Without Logarithmic Loss

By uniformly rescaling time, assume without loss of generality that $0 \le c_x(\eta) \le 1$ for all $x \in \mathbb{Z}^d$ and $\eta \in \Omega$. Fix an initial law $\nu_0$ and let $\nu_t = \nu_0 P_t$ be the evolved law at time $t \ge 0$.

### Regularization

Because $\pi_q$ is stationary for the semigroup $(P_t)_{t \ge 0}$, for any $\delta \in (0, 1)$ the convex mixture

$$\nu_t^{(\delta)} := (1 - \delta)\nu_t + \delta\,\pi_q = \nu_0^{(\delta)} P_t$$

is again a trajectory of the same Markov process. Every finite-volume marginal $\nu_{t,V}^{(\delta)}$ assigns strictly positive mass at least $\delta \min(p, q)^{|V|} > 0$ to every pattern $\eta_V \in \{0, 1\}^V$. Until passing to the limit $\delta \downarrow 0$ in Section 3, we work with $\nu_t^{(\delta)}$ and drop the superscript $(\delta)$ from the notation.

### Local Flows and Entropy Production

For a finite box $V \subset \mathbb{Z}^d$, a site $x \in V$, and a pattern $\sigma \in \{0, 1\}^{V \setminus \{x\}}$, write $\sigma^0 = (0, \sigma)$ and $\sigma^1 = (1, \sigma)$ for the two configurations on $V$ agreeing with $\sigma$ off $x$. Define the marginal weights and forward/backward probability flows across the flip at $x$:

$$u_\sigma := p\,\nu_{t,V}(\sigma^0), \qquad v_\sigma := q\,\nu_{t,V}(\sigma^1),$$

$$A_\sigma := p\,\mathbb{E}_{\nu_t}\big[c_x(\eta)\,\mathbf{1}_{\{\eta(x)=0,\;\eta_{V\setminus\{x\}}=\sigma\}}\big], \qquad B_\sigma := q\,\mathbb{E}_{\nu_t}\big[c_x(\eta)\,\mathbf{1}_{\{\eta(x)=1,\;\eta_{V\setminus\{x\}}=\sigma\}}\big].$$

Because $0 \le c_x \le 1$, we have $0 \le A_\sigma \le u_\sigma$ and $0 \le B_\sigma \le v_\sigma$. Moreover, under the $\delta$-regularization, $c_x$ has finite range and $\pi_q$ assigns strictly positive weight to every finite extension of $\sigma$ regardless of $\eta(x)$, so $A_\sigma = 0$ if and only if $B_\sigma = 0$ (which occurs if and only if $c_x \equiv 0$ on the cylinder $\{\eta_{V\setminus\{x\}} = \sigma\}$); otherwise both $A_\sigma > 0$ and $B_\sigma > 0$.

Define the symmetrized local divergence functional $\phi : [0, \infty)^2 \to [0, \infty]$ by $\phi(a, b) := (a - b)\log(a/b)$ for $a, b > 0$, $\phi(0, 0) := 0$, and $\phi(a, b) := +\infty$ if exactly one of $a, b$ is zero. Define the local entropy production at site $x$ in $V$ by

$$\alpha_V(x) = \alpha_V(x; \nu_t) := \sum_{\sigma \in \{0,1\}^{V \setminus \{x\}}} \phi(A_\sigma, B_\sigma) = \sum_{\sigma :\, A_\sigma, B_\sigma > 0} (A_\sigma - B_\sigma)\log\frac{A_\sigma}{B_\sigma} \ge 0.$$

### Lemma 1 (Log-Sum Monotonicity and Lower Semicontinuity)

*For every finite $V \subseteq W \subset \mathbb{Z}^d$ and every $x \in V$,*

$$\alpha_V(x) \le \alpha_W(x).$$

*Moreover, $\nu \mapsto \alpha_V(x; \nu)$ is lower semicontinuous in the weak topology on $\mathcal{P}(\Omega)$.*

**Proof.** Each pattern $\sigma \in \{0, 1\}^{V \setminus \{x\}}$ decomposes into its extensions $\tau \in \{0, 1\}^{W \setminus \{x\}}$ satisfying $\tau|_{V \setminus \{x\}} = \sigma$, and by linearity of expectation $A_\sigma = \sum_\tau A_\tau$ and $B_\sigma = \sum_\tau B_\tau$. By the classical log-sum inequality for nonnegative numbers $(a_k), (b_k)$,

$$\left(\sum_k a_k\right)\log\frac{\sum_k a_k}{\sum_k b_k} \le \sum_k a_k \log\frac{a_k}{b_k}, \qquad \left(\sum_k b_k\right)\log\frac{\sum_k b_k}{\sum_k a_k} \le \sum_k b_k \log\frac{b_k}{a_k}.$$

Adding these two inequalities gives $\phi(\sum_k a_k, \sum_k b_k) \le \sum_k \phi(a_k, b_k)$. Summing over $\sigma \in \{0, 1\}^{V \setminus \{x\}}$ yields $\alpha_V(x) \le \alpha_W(x)$. Finally, $\phi(a, b)$ is lower semicontinuous on $[0, \infty)^2$ and each flow $A_\sigma(\nu), B_\sigma(\nu)$ is a continuous linear functional of $\nu$ in the weak topology (since $c_x$ is a finite-range cylinder function), so $\nu \mapsto \alpha_V(x; \nu)$ is lower semicontinuous. $\square$

### Lemma 2 (Finite-Volume Relative Entropy Derivative)

*Let $H_V(t) := H(\nu_{t,V} \mid \pi_{q,V}) = \sum_{\eta_V} \nu_{t,V}(\eta_V)\log\frac{\nu_{t,V}(\eta_V)}{\pi_{q,V}(\eta_V)}$. For every finite box $V \subset \mathbb{Z}^d$,*

$$\frac{d}{dt} H_V(t) = \sum_{x \in V} I_V(x), \qquad I_V(x) := \sum_{\sigma \in \{0,1\}^{V \setminus \{x\}}} (B_\sigma - A_\sigma)\log\frac{u_\sigma}{v_\sigma}.$$

*If the constraint neighborhood $\{y : 0 < \|y - x\|_\infty \le r\}$ of $x$ is contained in $V$, then $I_V(x) = -\alpha_V(x) \le 0$.*

**Proof.** Differentiating $H_V(t)$ and using $\sum_{\eta_V} \frac{d}{dt}\nu_{t,V}(\eta_V) = 0$ gives

$$\frac{d}{dt} H_V(t) = \sum_{\eta_V \in \{0,1\}^V} \left(\frac{d}{dt}\nu_{t,V}(\eta_V)\right)\log\frac{\nu_{t,V}(\eta_V)}{\pi_{q,V}(\eta_V)}.$$

By the forward Kolmogorov equation, the net contribution of site $x \in V$ and pattern $\sigma \in \{0, 1\}^{V \setminus \{x\}}$ is $+(B_\sigma - A_\sigma)$ to $\frac{d}{dt}\nu_{t,V}(\sigma^0)$ and $+(A_\sigma - B_\sigma)$ to $\frac{d}{dt}\nu_{t,V}(\sigma^1)$. Since $\pi_{q,V}(\sigma^0)/\pi_{q,V}(\sigma^1) = q/p$, we have

$$\frac{\nu_{t,V}(\sigma^0)/\pi_{q,V}(\sigma^0)}{\nu_{t,V}(\sigma^1)/\pi_{q,V}(\sigma^1)} = \frac{p\,\nu_{t,V}(\sigma^0)}{q\,\nu_{t,V}(\sigma^1)} = \frac{u_\sigma}{v_\sigma},$$

so pairing $\sigma^0$ and $\sigma^1$ contributes $(B_\sigma - A_\sigma)\log(u_\sigma / v_\sigma)$. If the support of $c_x$ lies inside $V$, then $c_x(\eta) = c_x(\sigma)$ is constant on $\{\eta_{V\setminus\{x\}} = \sigma\}$, whence $A_\sigma = c_x(\sigma)u_\sigma$ and $B_\sigma = c_x(\sigma)v_\sigma$. Wherever $c_x(\sigma) > 0$ we obtain $u_\sigma / v_\sigma = A_\sigma / B_\sigma$, so $(B_\sigma - A_\sigma)\log(u_\sigma / v_\sigma) = -(A_\sigma - B_\sigma)\log(A_\sigma / B_\sigma)$; wherever $c_x(\sigma) = 0$ both expressions vanish. Summing over $\sigma$ yields $I_V(x) = -\alpha_V(x)$. $\square$

### Lemma 3 (Log-Loss-Free Boundary Influx Estimate)

*For every finite $V \subset \mathbb{Z}^d$ and every site $x \in V$,*

$$I_V(x) \le \sqrt{\alpha_V(x)} \qquad \text{and} \qquad I_V(x) \le 1.$$

**Proof.** Retain only the subset $\mathcal{P}_+ \subseteq \{0, 1\}^{V \setminus \{x\}}$ of patterns giving a strictly positive contribution $(B_\sigma - A_\sigma)\log(u_\sigma / v_\sigma) > 0$. For every $\sigma \in \mathcal{P}_+$:

- If $u_\sigma > v_\sigma$, then $\log(u_\sigma / v_\sigma) > 0$ forces $B_\sigma > A_\sigma$, hence $0 \le A_\sigma < B_\sigma \le v_\sigma = \min(u_\sigma, v_\sigma)$.
- If $v_\sigma > u_\sigma$, then $\log(u_\sigma / v_\sigma) < 0$ forces $A_\sigma > B_\sigma$, hence $0 \le B_\sigma < A_\sigma \le u_\sigma = \min(u_\sigma, v_\sigma)$.

In both cases, exploiting the sign of the entropy influx *before* bounding the logarithm yields (verified in Lean 4 as `PlanarSpinBalance.favorable_flow` in [ShellBalance.lean](ShellBalance.lean)):

$$A_\sigma + B_\sigma \le 2\min(u_\sigma, v_\sigma), \qquad |A_\sigma - B_\sigma| \le \min(u_\sigma, v_\sigma).$$

Write $z_\sigma := |\log(u_\sigma / v_\sigma)| = \log\big(\max(u_\sigma, v_\sigma) / \min(u_\sigma, v_\sigma)\big) > 0$, so $\min(u_\sigma, v_\sigma) = e^{-z_\sigma}\max(u_\sigma, v_\sigma)$. Using the elementary maxima $\sup_{z \ge 0} z e^{-z} = e^{-1} < 1$ and $\sup_{z \ge 0} z^2 e^{-z} = 4e^{-2} < 1$, we obtain for every $\sigma \in \mathcal{P}_+$:

$$|A_\sigma - B_\sigma|\,|\log(u_\sigma / v_\sigma)| \le \min(u_\sigma, v_\sigma)\,z_\sigma \le \max(u_\sigma, v_\sigma),$$

$$(A_\sigma + B_\sigma)|\log(u_\sigma / v_\sigma)|^2 \le 2\min(u_\sigma, v_\sigma)\,z_\sigma^2 \le 2\max(u_\sigma, v_\sigma).$$

Note that

$$\sum_{\sigma \in \{0,1\}^{V \setminus \{x\}}} \max(u_\sigma, v_\sigma) \le \sum_{\sigma} (u_\sigma + v_\sigma) = \sum_{\sigma} \big(p\,\nu_{t,V}(\sigma^0) + q\,\nu_{t,V}(\sigma^1)\big) \le \sum_{\sigma} \big(\nu_{t,V}(\sigma^0) + \nu_{t,V}(\sigma^1)\big) = 1.$$

Summing the first pointwise bound over $\sigma \in \mathcal{P}_+$ immediately gives $I_V(x) \le 1$.

For the quadratic bound, observe that for all $a, b > 0$, writing $s = (a - b)/(a + b) \in (-1, 1)$ gives $(a - b)\log(a/b) = (a - b)\cdot 2\sum_{k=0}^\infty s^{2k+1}/(2k+1) \ge 2(a - b)s = 2(a - b)^2/(a + b)$. Since $A_\sigma \neq B_\sigma$ on $\mathcal{P}_+$ (hence $A_\sigma, B_\sigma > 0$ under regularization), Cauchy–Schwarz yields

$$I_V(x) \le \sum_{\sigma \in \mathcal{P}_+} \left(\frac{\sqrt{2}\,|A_\sigma - B_\sigma|}{\sqrt{A_\sigma + B_\sigma}}\right)\left(\sqrt{\frac{A_\sigma + B_\sigma}{2}}\,|\log(u_\sigma / v_\sigma)|\right) \le \left(\sum_{\sigma \in \mathcal{P}_+} \frac{2(A_\sigma - B_\sigma)^2}{A_\sigma + B_\sigma}\right)^{1/2} \left(\sum_{\sigma \in \mathcal{P}_+} \max(u_\sigma, v_\sigma)\right)^{1/2} \le \sqrt{\alpha_V(x)}.$$

Both inequalities hold with constants $1$ independent of $|V|$, $q$, and $\delta$. $\square$

---

## 3. Nested Boxes, Reciprocal Shell Divergence, and Proof of Theorem 1

For each integer $n \ge 0$, define the nested cubic boxes and boundary shells

$$V_n := [-rn, rn]^d \cap \mathbb{Z}^d, \qquad S_n := V_n \setminus V_{n-1}, \qquad s_n := |S_n| \qquad (n \ge 1).$$

Every site $x \in V_{n-1}$ satisfies $\{y \in \mathbb{Z}^d : \|y - x\|_\infty \le r\} \subseteq V_n$, so its entire constraint neighborhood is visible inside $V_n$. Define the interior entropy production

$$D_n(t) := \sum_{x \in V_{n-1}} \alpha_{V_n}(x; \nu_t) \qquad (n \ge 1).$$

Because $V_{n-1} \subset V_n \subset V_{n+1}$, Lemma 1 ($\alpha_{V_n}(x) \le \alpha_{V_{n+1}}(x)$) and nonnegativity of $\alpha$ imply that $D_n(t)$ is nondecreasing in $n$ and dominates the boundary-shell production:

$$D_{n+1}(t) - D_n(t) = \sum_{x \in V_{n-1}} \big(\alpha_{V_{n+1}}(x) - \alpha_{V_n}(x)\big) + \sum_{x \in S_n} \alpha_{V_{n+1}}(x) \ge \sum_{x \in S_n} \alpha_{V_n}(x).$$

### Step 1: Shell Differential-Difference Inequalities

Applying Lemma 2 and Lemma 3 on $V_n$ (splitting $V_n = V_{n-1} \sqcup S_n$), we obtain at every $t \ge 0$:

$$D_n(t) = -\frac{d}{dt} H_{V_n}(t) + \sum_{x \in S_n} I_{V_n}(x; \nu_t) \le -\frac{d}{dt} H_{V_n}(t) + s_n,$$

and by Cauchy–Schwarz across the $s_n$ sites of $S_n$,

$$\sum_{x \in S_n} I_{V_n}(x; \nu_t) \le \sum_{x \in S_n} \sqrt{\alpha_{V_n}(x; \nu_t)} \le \sqrt{s_n \sum_{x \in S_n} \alpha_{V_n}(x; \nu_t)} \le \sqrt{s_n\big(D_{n+1}(t) - D_n(t)\big)}.$$

For a stationary law $\nu$, set $d_n := D_n$ and $E_n := 0$ (since $\frac{d}{dt}H_{V_n} = 0$). For a general trajectory $\nu_t$ on $[0, T]$ ($T > 0$), set

$$d_n := \frac{1}{T}\int_0^T D_n(t)\,dt, \qquad E_n := \frac{|V_n|\log\big(1/\min(p, q)\big)}{T}.$$

Since $H_{V_n}(T) \ge 0$ and $H_{V_n}(0) = \sum_{\eta} \nu_{0,V_n}(\eta)\log\nu_{0,V_n}(\eta) + \sum_{\eta}\nu_{0,V_n}(\eta)\log(1/\pi_{q,V_n}(\eta)) \le |V_n|\log(1/\min(p, q))$ uniformly in the initial law $\nu_0$, integrating over $[0, T]$, dividing by $T$, and applying Jensen's inequality (Cauchy–Schwarz in time) to the square root yields

$$d_n \le E_n + \sqrt{s_n(d_{n+1} - d_n)}, \qquad d_n \le E_n + s_n \qquad (n \ge 1). \tag{1}$$

### Step 2: Reciprocal Shell Step and Telescoping Bound

Fix integers $1 \le m < R$, let $E \ge \max_{m \le n \le R} E_n$ (so $E = 0$ under stationarity, and $E = E_R$ in general), and put $a_n := (d_n - E)_+$. Since $d_n$ is nondecreasing, $a_n$ is nondecreasing.

Suppose $a_m > 0$; then $0 < a_m \le a_n \le a_{n+1}$ for all $m \le n \le R - 1$. Because $d_n > E \ge E_n$, equation (1) gives $a_n \le d_n - E_n \le s_n$ and $a_n^2 \le (d_n - E_n)^2 \le s_n(d_{n+1} - d_n) = s_n(a_{n+1} - a_n)$. Consequently,

$$\frac{1}{a_n} - \frac{1}{a_{n+1}} = \frac{a_{n+1} - a_n}{a_n a_{n+1}} \ge \frac{1}{s_n + a_n} \ge \frac{1}{2s_n}$$

(equivalently $2s_n(a_{n+1} - a_n) - a_n a_{n+1} = (s_n - a_n)(a_{n+1} - a_n) + s_n(a_{n+1} - a_n) - a_n^2 \ge 0$; formalized as `PlanarSpinBalance.reciprocal_shell` in [ShellBalance.lean](ShellBalance.lean)). Summing from $n = m$ to $R - 1$ (`PlanarSpinBalance.sum_shells`) yields

$$\frac{1}{a_m} \ge \frac{1}{a_m} - \frac{1}{a_R} = \sum_{n=m}^{R-1}\left(\frac{1}{a_n} - \frac{1}{a_{n+1}}\right) \ge \frac{1}{2}\sum_{n=m}^{R-1} \frac{1}{s_n}.$$

Inverting (and noting that the bound holds trivially when $a_m = 0$) gives, for every $1 \le m < R$,

$$d_m \le E + 2\left(\sum_{n=m}^{R-1} \frac{1}{s_n}\right)^{-1}. \tag{2}$$

### Step 3: Removing Regularization and Evaluating $d = 1, 2$

The right-hand side of (2) depends neither on the regularization parameter $\delta > 0$ nor on the initial law $\nu_0$. Because $\nu \mapsto \alpha_{V_m}(x; \nu)$ is nonnegative and lower semicontinuous (Lemma 1) and $\nu_t^{(\delta)} \to \nu_t$ weakly as $\delta \downarrow 0$ for every $t \ge 0$, Fatou's lemma gives the exact same bound (2) for the unregularized trajectory $\nu_t$ (and for unregularized stationary laws $\nu$).

We now evaluate the shell sizes $s_n$ in dimensions one and two:

- **Dimension $d = 1$:** $|V_n| = 2rn + 1$ and $s_n = 2r$ for all $n \ge 1$.
  - *Stationary laws ($E = 0$):* $\sum_{n=m}^{R-1} s_n^{-1} = (R - m)/(2r) \to \infty$ as $R \to \infty$, forcing $D_m(\nu) = 0$ for every $m \ge 1$.
  - *Arbitrary initial laws:* Choosing $R = m + \lceil T^{1/2} \rceil$ in (2) gives $E_R = O_m(T^{-1/2})$ and $2(\sum_{n=m}^{R-1} s_n^{-1})^{-1} = 4r/(R - m) \le 4r\,T^{-1/2}$, hence $d_m = O_m(T^{-1/2})$ uniformly in $\nu_0$.
- **Dimension $d = 2$:** $|V_n| = (2rn + 1)^2$ and $s_n = (2rn + 1)^2 - (2r(n-1) + 1)^2 = 8r^2 n - 4r(r - 1) \le 8r^2 n$ for all $n \ge 1$.
  - *Stationary laws ($E = 0$):* $\sum_{n=m}^{R-1} s_n^{-1} \ge \frac{1}{8r^2}\sum_{n=m}^{R-1} \frac{1}{n} \to \infty$ as $R \to \infty$, forcing $D_m(\nu) = 0$ for every $m \ge 1$.
  - *Arbitrary initial laws:* Choosing $R = m + \lceil T^{1/4} \rceil$ in (2) gives $E_R = O_m(T^{-1/2})$ and $\sum_{n=m}^{R-1} s_n^{-1} \ge \frac{1}{8r^2}\log(R/m)$, hence $d_m = O_m\big(1/\log(2 + T)\big)$ for all sufficiently large $T$, uniformly in $\nu_0$.

*(Remark on $d \ge 3$: For $d \ge 3$, $s_n \asymp n^{d-1}$ has a convergent reciprocal series $\sum_{n=1}^\infty s_n^{-1} < \infty$, which explains precisely why the telescoping method succeeds in $d = 1, 2$ and leaves non-translation-invariant stationary laws in $d \ge 3$ open.)*

### Step 4: Detailed Balance, Reversibility, Periodic Laws, and Weak Concentration

**Detailed balance and reversibility.** For any stationary law $\nu$ in $d \in \{1, 2\}$, $D_m(\nu) = 0$ for every $m \ge 1$. Since $\phi(a, b) = 0$ if and only if $a = b$, every site $x \in V_{m-1}$ and every pattern $\sigma \in \{0, 1\}^{V_m \setminus \{x\}}$ satisfy $A_\sigma(\nu) = B_\sigma(\nu)$. Because the constraint support of $x$ lies inside $V_m$, this reads

$$c_x(\sigma)\,p\,\nu(\eta(x) = 0, \eta_{V_m \setminus \{x\}} = \sigma) = c_x(\sigma)\,q\,\nu(\eta(x) = 1, \eta_{V_m \setminus \{x\}} = \sigma).$$

For any local functions $f, g$ supported in $V_{m-1}$, pairing each $\sigma^0$ with $\sigma^1$ in $\int f\,\mathcal{L}g\,d\nu$ gives the symmetric Dirichlet form

$$\int f\,\mathcal{L}g\,d\nu = -\frac{1}{2}\sum_{x \in V_{m-1}} \sum_{\sigma \in \{0,1\}^{V_m \setminus \{x\}}} c_x(\sigma)\,p\,\nu(\sigma^0)\big(f(\sigma^1) - f(\sigma^0)\big)\big(g(\sigma^1) - g(\sigma^0)\big),$$

proving reversibility of $\nu$ on the cylinder core.

**Squared local currents and exclusion of nonconstant time-periodic laws.** For any fixed $m \ge 1$ and $x \in V_{m-1}$, define the total absolute local current $J_{V_m}(x; \nu_t) := \sum_{\sigma \in \{0,1\}^{V_m\setminus\{x\}}} |A_\sigma(t) - B_\sigma(t)|$. Using $\phi(a, b) \ge 2(a - b)^2/(a + b)$ (which remains valid as $2a \le +\infty$ when one argument vanishes and $0 \le 0$ when both vanish), Cauchy–Schwarz and $\sum_\sigma (A_\sigma + B_\sigma) \le \sum_\sigma (u_\sigma + v_\sigma) \le 1$ give

$$J_{V_m}(x; \nu_t)^2 \le \left(\sum_{\sigma} \frac{(A_\sigma - B_\sigma)^2}{A_\sigma + B_\sigma}\right)\left(\sum_{\sigma} (A_\sigma + B_\sigma)\right) \le \frac{1}{2}\alpha_{V_m}(x; \nu_t) \le \frac{1}{2} D_m(t).$$

Averaging over $[0, T]$ gives the claimed $O_m(T^{-1/2})$ ($d=1$) and $O_m(1/\log(2+T))$ ($d=2$) bounds on $T^{-1}\int_0^T J_{V_m}(x; \nu_t)^2\,dt$. If $t \mapsto \nu_t$ is a weakly continuous $\tau$-periodic trajectory ($\tau > 0$), then $t \mapsto J_{V_m}(x; \nu_t)^2$ is continuous and $\tau$-periodic, so taking $T = k\tau \to \infty$ forces $J_{V_m}(x; \nu_t) = 0$ for every $t \ge 0$, every $m$, and every $x \in V_{m-1}$. Hence $\frac{d}{dt}\nu_t(f) = \nu_t(\mathcal{L}f) = 0$ for every local function $f$, and $\nu_t \equiv \nu_0$ is constant.

**Weak-topology Cesàro concentration.** The set $\mathcal{R} = \{\mu \in \mathcal{P}(\Omega) : J_{V_m}(x; \mu) = 0 \ \forall m \ge 1,\ x \in V_{m-1}\}$ of reversible measures is closed in the compact weak topology because each $\mu \mapsto J_{V_m}(x; \mu)$ is continuous. Given any open neighborhood $\mathcal{U} \supseteq \mathcal{R}$, its complement $K = \mathcal{P}(\Omega) \setminus \mathcal{U}$ is compact and covered by the open sets $\{\mu : J_{V_m}(x; \mu) > \varepsilon\}$ over all $m, x, \varepsilon > 0$. Extracting a finite subcover $\{(m_j, x_j, \varepsilon_j)\}_{j=1}^L$ and applying Markov's inequality gives

$$\frac{1}{T}\int_0^T \mathbf{1}_{\{\nu_t \notin \mathcal{U}\}}\,dt \le \sum_{j=1}^L \frac{1}{\varepsilon_j^2}\cdot\frac{1}{T}\int_0^T J_{V_{m_j}}(x_j; \nu_t)^2\,dt \xrightarrow[T \to \infty]{} 0.$$

This completes the proof of Theorem 1. $\square$

*(Scope note: This proves Cesàro concentration of the proportion of time spent near $\mathcal{R}$. The stronger universal pointwise local-convergence and exponential-rate conjectures in Martinelli–Shapira–Toninelli [1] remain open.)*

---

## 4. Classification of Stationary Laws for Planar FA-1f, BABP, and FA-2f

### Proof of Theorem 2

Let $\nu$ be any stationary probability measure for nearest-neighbor FA-1f on $\mathbb{Z}^2$ (so $r = 1$). By Theorem 1, $\nu$ satisfies detailed balance on every finite box.

Fix an integer $L \ge 1$, let $V := [-L, L]^2 \cap \mathbb{Z}^2$, and let $W := [-(L+1), L+1]^2 \cap \mathbb{Z}^2$ be the $1$-thickened square containing the nearest-neighbor set of every $x \in V$. Suppose $\eta_V \in \{0, 1\}^V$ and $x \in V$ are such that $x$ has a vacant nearest neighbor $y \in V$ (i.e., $y \sim x$, $y \in V$, and $\eta_V(y) = 0$). Even if $x$ lies on the boundary $\partial V$, every extension $\tau \in \{0, 1\}^{W \setminus \{x\}}$ agreeing with $\eta_V|_{V \setminus \{x\}}$ inherits the interior vacancy $\tau(y) = 0$, which forces $c_x(\tau) = 1$ in FA-1f. By detailed balance on $W$,

$$p\,\nu\big(\eta(x) = 0,\; \eta_{W \setminus \{x\}} = \tau\big) = q\,\nu\big(\eta(x) = 1,\; \eta_{W \setminus \{x\}} = \tau\big)$$

for every extension $\tau$. Summing over all exterior configurations on $W \setminus V$ yields

$$p\,\nu(\eta_V|_{x=0}) = q\,\nu(\eta_V|_{x=1}) \iff \frac{\nu(\eta_V|_{x=0})}{\pi_{q,V}(\eta_V|_{x=0})} = \frac{\nu(\eta_V|_{x=1})}{\pi_{q,V}(\eta_V|_{x=1})}.$$

*(Extension to BABP and general positive-when-vacant nearest-neighbor constraints: When $c_x(\tau)$ is strictly positive on every extension $\tau$ containing an interior vacant neighbor $y \in V$, rather than identically equal to $1$, cancel the known positive scalar $c_x(\tau)$ from $c_x(\tau)p\,\nu(0, \tau) = c_x(\tau)q\,\nu(1, \tau)$ in each individual extension $\tau$ before summing over $W \setminus V$; the resulting ratio identity on $V$ is identical.)*

Now consider the set $\Omega_V^* := \{0, 1\}^V \setminus \{\mathbf{1}_V\}$ of configurations on $V$ having at least one vacancy. Because $V$ is a connected finite square, any $\eta_V \in \Omega_V^*$ contains some vacant site $y_0 \in V$. Ordering the remaining sites of $V$ by nondecreasing graph distance from $y_0$ and flipping each occupied site to $0$ in turn produces a sequence of legal single-site flips, each facilitated by an already-vacant neighbor inside $V$, leading to the all-vacant configuration $\mathbf{0}_V$. Since every step is reversible, all configurations in $\Omega_V^*$ lie in a single connected component of the interior-facilitated transition graph.

Therefore the ratio $\nu(\eta_V) / \pi_{q,V}(\eta_V)$ takes a single constant value $C_V$ across all $\eta_V \in \Omega_V^*$. Summing $\nu(\eta_V) = C_V \pi_{q,V}(\eta_V)$ over $\eta_V \in \Omega_V^*$ gives

$$1 - \nu(\eta_V = \mathbf{1}_V) = C_V\big(1 - \pi_{q,V}(\mathbf{1}_V)\big) = C_V\big(1 - p^{|V|}\big) \implies C_V = \frac{1 - \nu(\eta_V = \mathbf{1}_V)}{1 - p^{|V|}}.$$

Letting $V = V_L = [-L, L]^2 \cap \mathbb{Z}^2$ with $L \to \infty$, the decreasing events $\{\eta_{V_L} = \mathbf{1}_{V_L}\}$ converge to $\{\mathbf{1}\}$ while $p^{|V_L|} \to 0$, so

$$\lim_{L \to \infty} C_{V_L} = 1 - \nu(\{\mathbf{1}\}) =: \theta \in [0, 1].$$

Finally, fix any finite subset $\Lambda \subset \mathbb{Z}^2$ and any pattern $\sigma \in \{0, 1\}^\Lambda$, and take $L$ large enough that $\Lambda \subset V_L$. If $\sigma \neq \mathbf{1}_\Lambda$, then every extension of $\sigma$ to $V_L$ lies in $\Omega_{V_L}^*$, so

$$\nu(\eta_\Lambda = \sigma) = \sum_{\substack{\eta_{V_L} \in \Omega_{V_L}^* \\ \eta_{V_L}|_\Lambda = \sigma}} C_{V_L}\,\pi_{q,V_L}(\eta_{V_L}) = C_{V_L}\,\pi_{q,\Lambda}(\sigma) \xrightarrow[L \to \infty]{} \theta\,\pi_{q,\Lambda}(\sigma).$$

For the remaining all-occupied pattern $\sigma = \mathbf{1}_\Lambda$, subtracting from $1$ gives

$$\nu(\eta_\Lambda = \mathbf{1}_\Lambda) = 1 - \sum_{\sigma \neq \mathbf{1}_\Lambda} \theta\,\pi_{q,\Lambda}(\sigma) = \theta\,\pi_{q,\Lambda}(\mathbf{1}_\Lambda) + (1 - \theta).$$

Because cylinder probabilities uniquely determine a Borel probability measure on $\Omega$, we conclude that $\nu = \theta\,\pi_q + (1 - \theta)\,\delta_{\mathbf{1}}$. Conversely, both $\pi_q$ and $\delta_{\mathbf{1}}$ are stationary, so every convex mixture is stationary. $\square$

### Proof of Corollary 1 (Planar FA-2f and Internal-Spanning KCMs)

By Theorem 1, every stationary probability measure $\nu$ of planar FA-2f (or any bounded finite-range planar KCM) is reversible, without assuming spatial invariance. Theorem 2.10 of Martinelli–Shapira–Toninelli [1] proves that any reversible measure supported on the component whose bootstrap-percolation closure is completely vacant must equal $\pi_q$ whenever the model satisfies the internal-spanning hypothesis (in particular for planar FA-2f). Combining the two removes the spatial-invariance hypothesis completely. $\square$

---

## 5. Complementary Finite-Seed Vacancy-Count Growth ([GROWTH.md](GROWTH.md))

In addition to the planar stationary-measure classification, [GROWTH.md](GROWTH.md) resolves a complementary finite-seed question from §6 of Martinelli–Shapira–Toninelli ([arXiv:2510.20461, §6](https://arxiv.org/html/2510.20461v1#S6)) concerning the **cardinality** $|A_t|$ of the vacancy set at time $t$ for FA-1f started from a nonempty finite seed $A \subset \mathbb{Z}^d$ (whereas Theorem 6.2 of [1] established linear growth of the *radius* and *diameter* of $A_t$ for FA-1f, and Remark 6.3 treated cardinality separately for BABP).

**Almost-sure linear growth in $d = 1$.** For every $q \in (0, 1)$ and nonempty finite seed $A \subset \mathbb{Z}$, there exist $c, C, b > 0$ depending on $q$ and $A$ such that for all sufficiently large $t$,

$$\Pr_A\big\{\exists s \in [t, t + 1] : |A_s| < cs \text{ or } |A_s| > Cs\big\} \le C e^{-bt}.$$

In particular, $|A_t|$ grows linearly in $t$ almost surely, uniformly in continuous time. (The endpoint $q = 1$ in $d = 1$ follows separately by pure nearest-neighbor growth once the finite gaps in $A$ fill.)

**Sublinear lower bound in $d \ge 2$.** The same method yields a continuous-time almost-sure lower bound on $|A_t|$ of order $t / \log(2 + t)$ in every fixed dimension $d \ge 2$.

**Proof mechanism (see [GROWTH.md](GROWTH.md) for full details):**

1. *Unnormalized spectral-gap bound:* Putting $z = q/(1 - q)$ and $w(F) = \sum_{B \in F} z^{|B|}$, restricting FA-1f to large rectangular boxes $V$ (whose Dirichlet form dominates that of a spanning Hamiltonian nearest-neighbor path, inheriting the uniform 1D spectral gap $\gamma = \gamma(q) > 0$) and letting $V \uparrow \mathbb{Z}^d$ cancels the normalization factor (checked in Lean 4 as `PlanarSpinBalance.finite_weight_ratio`) to give $P_A(A_t \in F) \le e^{-\gamma t}\sqrt{w(F) / z^{|A|}}$.
2. *Sparse-configuration counting in the propagation cone:* A path-union bound confines $A_s$ ($s \in [t, t+1]$) to a box $Q_t$ of size $M = O_d((t+1)^d)$ outside an event of probability $Ce^{-bt}$. Bounding $w(\{B \subseteq Q_t : 1 \le |B| \le k\}) \le (k+1)(eM\max(1,z)/k)^k$ with $k = \lfloor a t \rfloor + 2$ ($d = 1$) or $k = \lfloor a t / \log(2+t) \rfloor + 2$ ($d \ge 2$), and upgrading from fixed times to the full unit interval $[t, t+1]$ by integrating the jump rate into low-cardinality states, yields summable exponential tail bounds.

---

## 6. Formal Verification, Scope, and Reproducibility

To keep the logical boundary between formal machine verification and analytic proof completely transparent:

| Component | Verification method | Exact scope |
| --- | --- | --- |
| Core algebraic & telescoping inequalities | **Lean 4** ([ShellBalance.lean](ShellBalance.lean), namespace `PlanarSpinBalance`) | Machine-checks `favorable_flow` ($a + b \le 2\min(u, v)$ under the influx sign condition), `reciprocal_shell` ($1/(2s) \le 1/a - 1/b$), `sum_shells` (induction telescoping $\sum_{i<k} 1/(2s_i) \le a_0 - a_k$ with no regularity assumption on $s_i$), and `finite_weight_ratio` (cancellation of finite-volume normalizers in [GROWTH.md](GROWTH.md)). |
| Finite-volume entropy, box-connectivity & shell checks | **Exact rational Python** ([check.py](check.py), stdlib `fractions.Fraction`) | Exercises certified rational logarithm bounds on all $252$ favorable boundary flow configurations ($1 \le u, v \le 7$), verifies Hamiltonian-path adjacency, detailed balance, and irreducibility of $\Omega_V^*$ across all $912$ facilitated transitions on $3 \times 2$ grids at $q \in \{1/5, 1/2, 5/6\}$, and checks $570$ exact rational shell-step inequalities. |
| Infinite-volume dynamics, Fatou removal, classification, and finite-seed growth | **Analytic proof** (Sections 2–4 above and [GROWTH.md](GROWTH.md)) | Relative-entropy differentiation, log-sum monotonicity, $\delta \downarrow 0$ Fatou limit, explicit $d = 1, 2$ shell sums, weak Cesàro concentration, box exhaustion $V_L \uparrow \mathbb{Z}^2$, FA-2f corollary, and continuous-time propagation-cone growth. |

### Reproducing the Exact Finite Checker

Run with the Python 3 standard library only:

```sh
python3 -I check.py
```

Observed output (wall-clock runtime `0.047s` on a single core):

```text
252 favorable boundary flows; 912 box transitions; 570 exact shell bounds passed
```

---

## References

1. F. Martinelli, A. Shapira, and F. Toninelli (October 2025), [arXiv:2510.20461](https://arxiv.org/abs/2510.20461) (stationary measures for kinetically constrained spin systems: §2.1, Theorem 2.10, Conjecture 3, and [§6](https://arxiv.org/html/2510.20461v1#S6)).
2. F. Martinelli, ICM survey, [DOI:10.1137/25M180425X](https://doi.org/10.1137/25M180425X).
3. B. Jahnel and J. Köppl, [arXiv:2303.10640](https://arxiv.org/abs/2303.10640) (reversibility of stationary laws for positive-rate spin systems under assumption R3).
4. Unsolved Science submission [PR #3066](https://github.com/Okidoki9903/unsolved-science/pull/3066) (`ARXP-30069`: planar stationary laws for FA-1f and complementary finite-seed growth).
