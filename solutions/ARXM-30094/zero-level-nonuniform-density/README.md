# Refutation of Kolountzakis–Lev Open Problem 6.1: Level-Zero Tilings Without Uniform Density

## Abstract

Kolountzakis and Lagarias (1996) proved that if a discrete set $\Lambda \subset \mathbb{R}$ of bounded density tiles the real line by translates of an integrable function $f \in L^1(\mathbb{R})$ at a **nonzero** level $w \neq 0$, then $\Lambda$ must have uniform density. In *Discrete Analysis* (2021, [arXiv:2009.09410](https://arxiv.org/abs/2009.09410)), Kolountzakis and Lev asked in **Open Problem 6.1** whether every nonempty bounded-density set of translates in a **level-zero** tiling ($f * \delta_\Lambda = 0$) must likewise have uniform density.

We answer Open Problem 6.1 in the **negative**. For every two-sided binary sequence $e \in \{0, 1\}^{\mathbb{Z}}$, we construct a uniformly separated, relatively dense point set $\Lambda_e \subset \mathbb{R}$—formed by perturbing integer centers by $|a_n| \le 10^{-6}$ while attaching optional fixed satellite pairs $n \pm 3/4$ whenever $e_n = 1$—such that the tempered distribution $\widehat{\delta_{\Lambda_e}}$ vanishes identically on the open frequency windows $|t \pm 1/3| < 10^{-12}$. The key mechanism is exact satellite cancellation $M(\pm 1/3) = 2\cos(\pm \pi/2) = 0$, which makes the localized Fourier forcing $O(\epsilon)$ uniformly in $e$ and yields a Banach contraction on the closed ball $\|a\|_\infty \le 10^{-6}$ of $\ell^\infty(\mathbb{Z})$ with Lipschitz constant $< 0.052$.

Consequently, **a single** nonzero real Schwartz function $f \in \mathcal{S}(\mathbb{R})$ (whose Fourier transform is a real even bump supported inside those two windows) tiles $\mathbb{R}$ at level zero along $\Lambda_e$ for *every* $e \in \{0, 1\}^{\mathbb{Z}}$, with absolutely and locally uniformly convergent translate sums. Setting $e_n = \mathbf{1}_{n \ge 0}$ produces a uniformly separated, relatively dense level-zero tiling with left-hand density $1$ and right-hand density $3$ (and super-polynomially decaying displacements away from the interface). Setting $e$ constant on super-exponentially growing shells $R_k \le |n| < R_{k+1}$ ($R_0 = 2$, $R_{k+1} = R_k^2$) produces a level-zero tiling that lacks even a symmetric asymptotic density (lower symmetric density $1$, upper symmetric density $3$).

This solution is submitted to Unsolved Science as [PR #3057](https://github.com/Okidoki9903/unsolved-science/pull/3057) (open). It addresses **§6.1** (bounded-density translates, mean-zero Schwartz tile), which is distinct from the separate **§6.3** question (compactly supported tile with unbounded-density translates) studied by Tselishchev [4] and in `unbowedgod`'s earlier merged catalogue proof [5].

---

## 1. Introduction, Context, and Scope

A function $f \in L^1(\mathbb{R})$ **tiles $\mathbb{R}$ at level $w$** by a discrete translation set $\Lambda \subset \mathbb{R}$ if

$$\sum_{\lambda \in \Lambda} f(x - \lambda) = w$$

almost everywhere (and everywhere when the sum converges absolutely and locally uniformly). A discrete set $\Lambda \subset \mathbb{R}$ has **bounded density** if $\sup_{x \in \mathbb{R}} \#(\Lambda \cap [x, x + 1)) < \infty$, and has **uniform density** $D \in \mathbb{R}$ if

$$\lim_{R \to \infty} \sup_{x \in \mathbb{R}} \left|\frac{\#(\Lambda \cap [x, x + R))}{R} - D\right| = 0.$$

| Tiling regime | Tile $f$ & translate set $\Lambda$ | Structural behavior | Reference |
| :--- | :--- | :--- | :--- |
| Nonzero level ($w \neq 0$) | $f \in L^1(\mathbb{R})$, $\int f \neq 0$, bounded-density $\Lambda$ | $\Lambda$ **must** have uniform density $w / \int f$ | Kolountzakis–Lagarias (1996) [1] |
| Level zero, **§6.1** ($w = 0$) | Real Schwartz $f \not\equiv 0$ ($\int f = 0$), bounded-density $\Lambda \neq \emptyset$ | **No uniform density required**; $(1, 3)$ half-line split & no symmetric density realized by one $f$ | **This work** ([PR #3057](https://github.com/Okidoki9903/unsolved-science/pull/3057), open); refutes Kolountzakis–Lev §6.1 [3] |
| Compact support, **§6.3** | Compactly supported $f$, **unbounded-density** $\Lambda$ | Separate unbounded-density phenomenon | Tselishchev [4]; earlier merged catalogue proof by `unbowedgod` [5] |

**Main Theorem.** *There exists a single nonzero real Schwartz function $f \in \mathcal{S}(\mathbb{R})$ such that, for every two-sided binary sequence $e \in \{0, 1\}^{\mathbb{Z}}$, there is a uniformly separated, relatively dense set $\Lambda_e \subset \mathbb{R}$ (with minimum spacing at least $1/4 - 10^{-6}$ and every integer within $10^{-6}$ of a point of $\Lambda_e$) satisfying*

$$\sum_{\lambda \in \Lambda_e} f(x - \lambda) = 0 \qquad \text{for all } x \in \mathbb{R}$$

*with absolute and locally uniform convergence, and obeying the uniform interval counting law*

$$\#\big(\Lambda_e \cap [x, x + R)\big) = R + 2\sum_{x \le n < x + R} e_n + O(1)$$

*with an absolute $O(1)$ constant independent of $e, x, R$. In particular:*
1. *For $e_n = \mathbf{1}_{n \ge 0}$, $\Lambda_e$ has left-hand density $1$ and right-hand density $3$, so $\Lambda_e$ fails to have uniform density.*
2. *For $e$ alternating between $0$ and $1$ on the shells $R_k \le |n| < R_{k+1}$ ($R_0 = 2$, $R_{k+1} = R_k^2$), $\Lambda_e$ has lower symmetric density $1$ and upper symmetric density $3$, so even the symmetric limit $\lim_{R \to \infty} \#(\Lambda_e \cap [-R, R)) / (2R)$ fails to exist.*

---

## 2. Parameterized Point Sets $\Lambda_e$ and Exact Interval Counting

Fix the explicit numerical parameters

$$t_0 := \frac{1}{3}, \qquad d := \frac{3}{4}, \qquad r := 10^{-6}, \qquad \epsilon := 10^{-12}.$$

Given any binary sequence $e = (e_n)_{n \in \mathbb{Z}} \in \{0, 1\}^{\mathbb{Z}}$ and any real displacement sequence $a = (a_n)_{n \in \mathbb{Z}}$ with $\|a\|_\infty \le r$, define the translation set

$$\Lambda_e := \{n + a_n : n \in \mathbb{Z}\} \;\cup\; \{n - d,\; n + d : n \in \mathbb{Z},\; e_n = 1\}.$$

### Separation, Relative Density, and Exact Counts

Because $d = 3/4$, the optional left satellites $n - 3/4$ lie at residue $1/4 \pmod 1$ and the right satellites $n + 3/4$ lie at residue $3/4 \pmod 1$, while every shifted integer center $n + a_n$ lies within $r = 10^{-6}$ of $\mathbb{Z}$. Hence all points of $\Lambda_e$ are distinct, any two distinct points are separated by at least

$$\frac{1}{4} - r = 0.249999 > 0,$$

and every integer lies within $r$ of a point of $\Lambda_e$. Therefore $\Lambda_e$ is uniformly separated, relatively dense, and of bounded density uniformly over all $e \in \{0, 1\}^{\mathbb{Z}}$.

### Lemma 1 (Exact Half-Integer Interval Count)

*For every $e \in \{0, 1\}^{\mathbb{Z}}$, every real sequence $a$ with $\|a\|_\infty \le r$, every $j \in \mathbb{Z}$, and every integer $k \ge 0$,*

$$\#\big(\Lambda_e \cap [j - \tfrac{1}{2},\, j + k - \tfrac{1}{2})\big) = k + \sum_{n = j - 1}^{j + k - 2} e_n + \sum_{n = j + 1}^{j + k} e_n.$$

**Proof.** Since $|a_n| \le r < 1/2$, a shifted center $n + a_n$ lies in $[j - 1/2, j + k - 1/2)$ if and only if $j \le n < j + k$, contributing exactly $k$ points. Scaling the interval endpoints and satellite positions by $4$ gives the exact integer equivalences (certified in [GapConstants.lean](GapConstants.lean), theorems `left_satellite_cell` and `right_satellite_cell`):

$$4j - 2 \le 4n - 3 < 4(j + k) - 2 \iff j + 1 \le n < j + k + 1,$$

$$4j - 2 \le 4n + 3 < 4(j + k) - 2 \iff j - 1 \le n < j + k - 1.$$

Summing the indicator $e_n$ over both index ranges gives the exact formula. $\square$

For any arbitrary real interval $[x, x + R)$, comparing with the nearest half-integer endpoints changes the count by only points whose integer centers lie within distance $1$ of $x$ or $x + R$, yielding

$$\#\big(\Lambda_e \cap [x, x + R)\big) = R + 2\sum_{x \le n < x + R} e_n + O(1)$$

with an absolute constant independent of $e, x, R$.

### Explicit Non-Uniform Density Families

**Example 1 (Half-line density split $(1, 3)$).** Take $e_n = \mathbf{1}_{n \ge 0}$. By Lemma 1, for every $k \ge 1$, the left interval $[-(k + 1) - 1/2, -1 - 1/2)$ contains **exactly** $k$ points (both satellite sums have $n \le -1$), while the right interval $[1 - 1/2, 1 + k - 1/2)$ contains **exactly** $3k$ points (both satellite sums have $n \ge 0$). Thus $\Lambda_e$ has left-hand density $1$ and right-hand density $3$; as formalized in `no_uniform_density` ([GapConstants.lean](GapConstants.lean)), no uniform density $D \in \mathbb{R}$ can exist.

**Example 2 (Failure of symmetric asymptotic density).** Define $R_0 := 2$ and $R_{k+1} := R_k^2$, and set $e_n := k \bmod 2$ on the shell $R_k \le |n| < R_{k+1}$ (and $e_n := 0$ for $|n| < 2$). On $[-R_{k+1}, R_{k+1})$, the outer shell contributes $2(R_{k+1} - R_k)$ indices of value $k \bmod 2$, while all inner shells lie in $(-R_k, R_k)$ and contribute relative error $O(R_k / R_{k+1}) = O(R_{k+1}^{-1/2}) \to 0$. Hence

$$\liminf_{R \to \infty} \frac{\#(\Lambda_e \cap [-R, R))}{2R} = 1 < 3 = \limsup_{R \to \infty} \frac{\#(\Lambda_e \cap [-R, R))}{2R}.$$

Applying the same super-exponential blocks on $n \ge 0$ alone likewise destroys uniform density even when restricted to intervals drifting to $+\infty$ on one half-line.

---

## 3. Satellite Cancellation and Banach Contraction on $\ell^\infty(\mathbb{Z})$

We adapt the perturbative Fourier method of Kargaev and Kolountzakis–Lev [2] to a localized frequency window around $\pm t_0 = \pm 1/3$. Define

$$h(t) := -2\pi i t, \qquad \mathcal{F} b(t) := \sum_{n \in \mathbb{Z}} b_n e^{-2\pi i n t}$$

for any bounded sequence $b \in \ell^\infty(\mathbb{Z})$, viewed as a $1$-periodic tempered distribution. The optional satellite pairs $\{n - d, n + d\}$ indexed by $e_n = 1$ contribute $M(t)\,\mathcal{F} e(t)$ to $\widehat{\delta_{\Lambda_e}}$, where

$$M(t) := e^{2\pi i d t} + e^{-2\pi i d t} = 2\cos(2\pi d t) = 2\cos\!\left(\frac{3\pi t}{2}\right).$$

Crucially, $M$ vanishes exactly at the target frequencies $\pm t_0 = \pm 1/3$:

$$M\!\left(\pm\frac{1}{3}\right) = 2\cos\!\left(\pm\frac{\pi}{2}\right) = 0$$

(certified in [GapConstants.lean](GapConstants.lean), theorem `satellite_zero`). Because $M$ vanishes at $\pm t_0$, its restriction to a $3\epsilon$-neighborhood of $\{\pm t_0\}$ has uniform amplitude $O(\epsilon)$ regardless of the global structure of $e \in \{0, 1\}^{\mathbb{Z}}$.

### Smooth Frequency Cutoff and Multiplier Convolutions

As constructed explicitly in [ESTIMATES.md](ESTIMATES.md), let $g \in C_c^\infty([-3, 3])$ be the convolution of $\mathbf{1}_{[-2, 2]}$, two copies of the uniform probability density on $[-1/4, 1/4]$, and a smooth even probability density supported on $[-1/4, 1/4]$. Then $g$ is smooth, real, even, supported in $[-3, 3]$, identically $1$ on $[-1, 1]$, and satisfies $\|g\|_1 = 4$, $\|g'\|_{\mathrm{TV}} \le 2$, and $\|g''\|_1 \le 8$. Define the $1$-periodic real even cutoff

$$\psi(t) := g\!\left(\frac{t - t_0}{\epsilon}\right) + g\!\left(\frac{t + t_0}{\epsilon}\right) \qquad \text{for } t \in \left(-\frac{1}{2}, \frac{1}{2}\right),$$

extended $1$-periodically to $\mathbb{R}$. Then $\psi \equiv 1$ on the open windows

$$W := \big\{t \in \mathbb{R} : |t - t_0| < \epsilon \;\text{ or }\; |t + t_0| < \epsilon\big\},$$

and $\operatorname{supp}(\psi) \cap (-1/2, 1/2) \subset \{t : |t \pm t_0| \le 3\epsilon\} \subset \{t : 1/4 < |t| < 1/2\}$. In particular, $\psi$ vanishes in a neighborhood of $t = 0$, so $\psi M / h$ is smooth.

For any smooth multiplier $q$ supported in $(-1/2, 1/2)$, let $K_q \in \ell^1(\mathbb{Z})$ denote its sequence of periodic Fourier coefficients

$$K_q(n) := \int_{-1/2}^{1/2} q(t)\,e^{2\pi i n t}\,dt,$$

so that $\mathcal{F} K_q = q$ on $(-1/2, 1/2)$ and $\mathcal{F}(K_q * b) = q\,\mathcal{F} b$ on $(-1/2, 1/2)$ for every $b \in \ell^\infty(\mathbb{Z})$. Because $\psi$ and $M$ are real and even while $h(-t) = +2\pi i t = \overline{h(t)}$, every multiplier $\psi M / h$ and $\psi h^{k-1}$ ($k \ge 2$) is **Hermitian-symmetric** ($q(-t) = \overline{q(t)}$), ensuring that all convolution kernels $K_{\psi M/h}$ and $K_{\psi h^{k-1}}$ are **real-valued**.

### Fixed-Point Operator and Explicit Contraction Margins

For any $e \in \{0, 1\}^{\mathbb{Z}}$, define the operator $T_e$ on the closed ball $B_r := \{a \in \ell^\infty(\mathbb{Z}, \mathbb{R}) : \|a\|_\infty \le r\}$ by

$$T_e(a) := -K_{\psi M/h} * e - \sum_{k=2}^{\infty} \frac{1}{k!}\,K_{\psi h^{k-1}} * a^{\odot k},$$

where $a^{\odot k} := (a_n^k)_{n \in \mathbb{Z}}$ denotes the coordinatewise $k$-th power.

### Proposition 1 (Uniform Contraction on $B_r$)

*For every $e \in \{0, 1\}^{\mathbb{Z}}$, the operator $T_e$ maps $B_r$ into itself and is a strict contraction on $(B_r, \|\cdot\|_\infty)$, satisfying*

$$\|T_e(0)\|_\infty \le 8400\epsilon = 8.4 \times 10^{-9}, \qquad \operatorname{Lip}\!\big(T_e|_{B_r}\big) \le \frac{51{,}200\,r}{1 - 16r} = \frac{3200}{62{,}499} < 0.052.$$

*Hence $T_e$ possesses a unique fixed point $a = a(e) \in B_r$, obtainable by Picard iteration from $0$.*

**Proof (summary; full derivations in [ESTIMATES.md](ESTIMATES.md)).** For any multiplier $H$ smooth on $\operatorname{supp}(\psi)$, set $U(H) := \sup_{\operatorname{supp}(\psi)} \max(|H|, \epsilon|H'|, \epsilon^2|H''|)$. Rescaling each arc $t = t_* + \epsilon s$ ($t_* = \pm t_0$) gives $G(s) = g(s) H(t_* + \epsilon s)$ with $\|G\|_1 \le 4U(H)$ and $\|G''\|_1 \le 16U(H)$. Integrating twice by parts yields $|\widehat{G}(y)| \le 8U(H)/(1 + y^2)$, and summing over $n \in \mathbb{Z}$ gives the $\epsilon$-uniform kernel bound

$$\|K_{\psi H}\|_1 \le 16\,U(H)\sum_{n \in \mathbb{Z}} \frac{\epsilon}{1 + (n\epsilon)^2} \le 16\,U(H)(\epsilon + \pi) \le 200\,U(H).$$

On the two supporting arcs ($1/4 < |t| < 1/2$, $|t \pm t_0| \le 3\epsilon$):
- For $M(t) = 2\cos(3\pi t/2)$ and $1/h(t) = i/(2\pi t)$: $|M| \le 9\pi\epsilon \le 30\epsilon$, $|M'| < 10$, $|M''| < 45$, $|1/h| < 1$, $|(1/h)'| < 3$, and $|(1/h)''| < 21$, giving $U(M/h) \le 42\epsilon$ and therefore $\|K_{\psi M/h}\|_1 \le 200 \cdot 42\epsilon = 8400\epsilon$. Since $\|e\|_\infty \le 1$, $\|T_e(0)\|_\infty \le \|K_{\psi M/h}\|_1 \|e\|_\infty \le 8400\epsilon$.
- For $j = k - 1 \ge 1$: $|h^j| \le 4^j$, $|(h^j)'| \le 7j 4^{j-1}$, and $|(h^j)''| \le 49 j(j - 1) 4^{j-2}$, giving $U(h^{k-1}) \le 16^k$ and $\|K_{\psi h^{k-1}}\|_1 \le 200 \cdot 16^k$.

On $B_r$, the coordinatewise power map $a \mapsto a^{\odot k}$ is $k r^{k-1}$-Lipschitz in $\|\cdot\|_\infty$. Summing over $k \ge 2$ and using $e^x - 1 \le x / (1 - x)$ for $0 \le x < 1$ yields

$$\operatorname{Lip}\!\big(T_e|_{B_r}\big) \le \sum_{k=2}^{\infty} \frac{200 \cdot 16^k}{(k - 1)!}\,r^{k-1} = 3200\big(e^{16r} - 1\big) \le \frac{51{,}200\,r}{1 - 16r} < 0.052.$$

Finally, the self-map margin (certified in [GapConstants.lean](GapConstants.lean), theorem `contraction_budget`) holds with over an order of magnitude to spare:

$$\|T_e(a)\|_\infty \le 8400\epsilon + 0.052\,r = 6.04 \times 10^{-8} < 10^{-6} = r.$$

Banach's contraction mapping theorem therefore produces a unique fixed point $a \in B_r$. $\square$

---

## 4. Distributional Fourier-Gap Verification and Level-Zero Tiling

### Theorem 1 (Spectral Gap on $W$ and Level-Zero Tiling)

*Let $a \in B_r$ be the fixed point of $T_e$ from Proposition 1, and let $\Lambda_e$ be the corresponding point set. Then $\widehat{\delta_{\Lambda_e}} = 0$ on the open frequency windows $W = \{t : |t - 1/3| < \epsilon \text{ or } |t + 1/3| < \epsilon\}$ in the sense of tempered distributions. Consequently, if $\widehat{f} \in C_c^\infty(W)$ is any nonzero real even smooth bump and $f = \mathcal{F}^{-1}\widehat{f}$, then $f \in \mathcal{S}(\mathbb{R})$ is a nonzero real Schwartz function satisfying $f * \delta_{\Lambda_e} \equiv 0$ everywhere on $\mathbb{R}$.*

**Proof.** On the windows $W$, $\psi \equiv 1$. Taking the periodic distributional Fourier transform of the fixed-point identity $a = T_e(a)$ and multiplying by the smooth nonvanishing function $h(t) = -2\pi i t$ on $W$ yields

$$M(t)\,\mathcal{F} e(t) + h(t)\,\mathcal{F} a(t) + \sum_{k=2}^{\infty} \frac{h(t)^k}{k!}\,\mathcal{F}(a^{\odot k})(t) = 0 \qquad \text{on } W.$$

We verify that the left-hand side agrees distributionally with $\widehat{\delta_{\Lambda_e}}$ on $W$. For any test function $\phi \in C_c^\infty(W)$,

$$\langle \widehat{\delta_{\Lambda_e}}, \phi \rangle = \sum_{n \in \mathbb{Z}} \widehat{\phi}(n + a_n) + \sum_{n \in \mathbb{Z}} e_n \big(\widehat{\phi}(n - d) + \widehat{\phi}(n + d)\big).$$

By Poisson summation, $\sum_{n \in \mathbb{Z}} \widehat{\phi}(n) = \sum_{m \in \mathbb{Z}} \phi(m) = 0$, because $\operatorname{supp}(\phi) \subset W$ is disjoint from $\mathbb{Z}$. Subtracting $\sum_{n \in \mathbb{Z}} \widehat{\phi}(n)$ gives

$$\langle \widehat{\delta_{\Lambda_e}}, \phi \rangle = \sum_{n \in \mathbb{Z}} \int_W \phi(t)\,e^{-2\pi i n t}\big(e^{h(t) a_n} - 1\big)\,dt + \sum_{n \in \mathbb{Z}} e_n \int_W \phi(t)\,M(t)\,e^{-2\pi i n t}\,dt.$$

Expand $e^{h(t) a_n} - 1 = \sum_{k=1}^{\infty} \frac{h(t)^k a_n^k}{k!}$. For each $n \neq 0$ and $k \ge 1$, integrating twice by parts in $t$ against $e^{-2\pi i n t}$ (and increasing the constant $C_\phi$ to cover $n = 0$) gives the absolute bound

$$\left|\int_W \phi(t)\,\frac{h(t)^k a_n^k}{k!}\,e^{-2\pi i n t}\,dt\right| \le C_\phi\,(1 + n^2)^{-1}\,\frac{(1 + k)^2 8^k r^k}{k!}.$$

Because $\sum_{n \in \mathbb{Z}} (1 + n^2)^{-1} < \infty$ and $\sum_{k=1}^{\infty} (1 + k)^2 (8r)^k / k! < \infty$, Fubini's theorem justifies interchanging the $n$-sum, the $k$-sum, and the $t$-integral, showing that $\langle \widehat{\delta_{\Lambda_e}}, \phi \rangle$ equals the pairing of $\phi$ with $M\mathcal{F} e + h\mathcal{F} a + \sum_{k \ge 2} \frac{h^k}{k!}\mathcal{F}(a^{\odot k})$, which vanishes identically on $W$.

Now pick any nonzero real even function $\widehat{f} \in C_c^\infty(W)$ and define $f := \mathcal{F}^{-1}\widehat{f}$. Then $f$ is a nonzero real Schwartz function (with $\int_{\mathbb{R}} f = \widehat{f}(0) = 0$) independent of $e$, and the tempered distribution $f * \delta_{\Lambda_e}$ has Fourier transform $\widehat{f}\,\widehat{\delta_{\Lambda_e}} = 0$. Finally, because $\Lambda_e$ is uniformly separated and $f \in \mathcal{S}(\mathbb{R})$ decays faster than every polynomial, the pointwise translate sum $\sum_{\lambda \in \Lambda_e} f(x - \lambda)$ converges absolutely and locally uniformly to a continuous function; vanishing as a distribution forces it to vanish identically for every $x \in \mathbb{R}$. $\square$

---

## 5. Additional Structural Properties (Detailed in `ESTIMATES.md`)

Two further structural properties of the family $\{\Lambda_e\}_{e \in \{0, 1\}^{\mathbb{Z}}}$ are established in full detail in [ESTIMATES.md](ESTIMATES.md):

1. **Continuous equivariant encoding of arbitrary binary patterns:** For every $n \in \mathbb{Z}$, the displacement $a_n(e)$ depends continuously on $e \in \{0, 1\}^{\mathbb{Z}}$ in the product topology, and the map $e \mapsto \Lambda_e$ commutes with integer shifts. Because $e$ is uniquely recovered from the presence of fixed satellites at residue $3/4 \pmod 1$, *every* two-sided binary sequence is encoded into a level-zero tiling by this single Schwartz tile $f$.
2. **Super-polynomial decay away from the half-line interface:** For the $(1, 3)$ half-line sequence $e_n = \mathbf{1}_{n \ge 0}$, the forcing sequence $b = -K_{\psi M/h} * e$ is Schwartz (the Abel limit $(1 - e^{-2\pi i t})^{-1}$ of $\mathcal{F} e$ is smooth on $\operatorname{supp}(\psi)$). A weighted-norm bootstrap with truncated weights $w_N(n) = \min(N, (1 + |n|)^s)$ proves $\sum_{n \in \mathbb{Z}} (1 + |n|)^s |a_n| < \infty$ for every integer $s \ge 0$, so the perturbed centers $n + a_n$ approach the two limiting periodic point sets faster than every polynomial power on both sides of the origin.

---

## 6. Verification Breakdown and Reproducing the Certificates

| Component | Verification method | Scope and artifacts |
| :--- | :--- | :--- |
| Satellite cancellation, contraction budget, exact satellite cell equivalences, non-uniform density implication | **Lean 4 (Mathlib)** | [GapConstants.lean](GapConstants.lean): `satellite_zero`, `contraction_budget`, `UniformDensity`, `no_uniform_density`, `left_satellite_cell`, `right_satellite_cell`. |
| Exact rational contraction check, local interval counts, minimum spacing, symmetric block bounds | **Exact rational Python** (`fractions.Fraction`) | [check.py](check.py): exact rational arithmetic across all $2^7 = 128$ local binary words, $4{,}608$ half-integer interval counts, $128$ separation checks, and $8$ super-exponential symmetric block bounds. |
| Multiplier norm estimates, Banach fixed point, distributional Fourier gap, rapid interface decay | **Analytic proof** | Sections 2–5 above and [ESTIMATES.md](ESTIMATES.md). |
| Compactly supported tiles & unbounded-density tilings (§6.3) | **Out of scope (separate problem)** | Addressed separately by Tselishchev [4] and `unbowedgod` [5]. |

To replay the exact arithmetic checks using only the Python 3 standard library:

```sh
python3 check.py
```

Observed output:

```text
4608 exact interval counts, 128 separation tests and 8 symmetric block bounds passed
```

---

## References

1. M. N. Kolountzakis and J. C. Lagarias, *Structure of tilings of the line by a function*, Duke Math. J. **82** (1996), no. 3, 653–678.
2. M. N. Kolountzakis and N. Lev, *On non-periodic tilings of the real line by a function*, Int. Math. Res. Not. IMRN (2016) · [PDF](https://eigen-space.org/ps/nonperiodic-tilings.pdf).
3. M. N. Kolountzakis and N. Lev, *Tiling by translates of a function: results and open problems* (§6.1), Discrete Analysis **2021**, Paper No. 12, 24 pp. · [arXiv:2009.09410](https://arxiv.org/abs/2009.09410) · [Discrete Analysis](https://discreteanalysisjournal.com/article/28122-tiling-by-translates-of-a-function-results-and-open-problems).
4. A. Tselishchev, *A new example of crystalline-type measure with unit masses and an application to tiling of the real line by translates of a function* (separate §6.3 compact-support / unbounded-density question), [arXiv:2608.09354](https://arxiv.org/abs/2608.09354).
5. Earlier merged catalogue proof for §6.3 by `unbowedgod`, [unbowedgod-tiling-level-zero-aperiodic-lean4.json](https://github.com/Okidoki9903/unsolved-science/blob/main/submissions/solutions/ARXM-30094/unbowedgod-tiling-level-zero-aperiodic-lean4.json).
6. Unsolved Science submission for Open Problem 6.1 (`ARXM-30094`), [PR #3057](https://github.com/Okidoki9903/unsolved-science/pull/3057) (open).
7. Local proof and verification artifacts in this directory: [ESTIMATES.md](ESTIMATES.md), [GapConstants.lean](GapConstants.lean), and [check.py](check.py).
