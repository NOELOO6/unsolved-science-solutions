# Sharp Relative-Density Rigidity, Uniform Gap Thresholds, Unbounded Density Ratios, and the Non-Bandlimited Dichotomy for Level-Zero Tilings

This directory establishes the **sharp positive counterpart**, **higher-dimensional spectral characterization**, **uniform gap rigidity vs. density-cap necessity**, **unbounded density-ratio spectrum**, and **necessity of bandlimitedness** accompanying the refutation of Kolountzakis–Lev Open Problem 6.1 (`ARXM-30094`). While uniform density fails for bounded-density level-zero tilings ($f * \delta_\Lambda = 0$), **relative density (syndeticity), uniform gap bounds, and lower Beurling density $D^-(\Lambda) > 0$ obey exact structural dichotomies** across all dimensions $d \ge 1$.

## Main Results

### 1. Universal 1D Relative-Density Rigidity
> **Theorem 1:** For **every** nonzero integrable function $f \in L^1(\mathbb{R})$ and **every** nonempty bounded-density discrete set $\Lambda \subset \mathbb{R}$ tiling $\mathbb{R}$ at level zero ($f * \delta_\Lambda = 0$ a.e.), the set $\Lambda$ **must be relatively dense** in $\mathbb{R}$ ($\exists L < \infty$ such that every interval of length $L$ meets $\Lambda$), and consequently its lower Beurling density satisfies **$D^-(\Lambda) > 0$**.

Thus, in dimension $d = 1$, level-zero tilings occupy a precise intermediate regime:
- **Nonzero level ($w \neq 0$):** uniform density is mandatory (Kolountzakis–Lagarias 1996).
- **Level zero ($w = 0$):** uniform density (and even symmetric asymptotic density) **fails** (`ARXM-30094`), yet **relative density and $D^-(\Lambda) > 0$ ALWAYS hold** (Theorem 1).

### 2. Exact Higher-Dimensional Spectral Characterization ($d \ge 1$)
> **Theorem 2:** Let $d \ge 1$ and let $f \in \mathcal{S}(\mathbb{R}^d)$ be a nonzero bandlimited Schwartz function ($\widehat{f} \in C_c^\infty(\mathbb{R}^d)$). The following are **equivalent**:
> 1. **Every** nonempty bounded-density discrete set $\Lambda \subset \mathbb{R}^d$ tiling $\mathbb{R}^d$ at level zero ($f * \delta_\Lambda = 0$) is **relatively dense** in $\mathbb{R}^d$ (equivalently, $D^-(\Lambda) > 0$).
> 2. **Every** line through the origin in $\mathbb{R}^d$ intersects the open support $\{\xi \in \mathbb{R}^d : \widehat{f}(\xi) \neq 0\}$:
>    $$\forall v \in \mathbb{S}^{d-1},\quad \exists t \in \mathbb{R},\quad \widehat{f}(t v) \neq 0.$$

Moreover, the sufficiency direction $(2) \implies (1)$ holds for **every** nonzero $f \in L^1(\mathbb{R}^d)$ (not only bandlimited functions). In particular:
- **Radial tiles ($d \ge 1$):** Every nonzero radial tile $f \in L^1(\mathbb{R}^d)$ satisfies $(2)$ automatically, so **every** nonempty bounded-density level-zero tiling by a radial $f \in L^1(\mathbb{R}^d)$ is relatively dense ($D^-(\Lambda) > 0$).
- **Sharpness when a radial line is missed ($d \ge 2$):** If $\widehat{f} \in C_c^\infty(B(0, M))$ vanishes along even a single line $\mathbb{R} v$, then rotating so $v = \mathbf{e}_1$ and setting $c = 1/(2M)$, the $(d-1)$-dimensional hyperplane lattice $\Lambda = \{0\} \times (c\mathbb{Z})^{d-1}$ tiles $\mathbb{R}^d$ at level zero by $(d-1)$-dimensional Poisson summation, yet admits arbitrarily large empty balls and has $D^-(\Lambda) = D^+(\Lambda) = 0$.

### 3. Uniform Gap Rigidity & Exact Density-Cap Dichotomy (`UniformGapAndRatios.lean`)
For a fixed tile $f \in L^1(\mathbb{R}^d)$ satisfying spectral condition $(2)$, does the maximum empty-ball gap $\operatorname{gap}(\Lambda)$ obey a **uniform bound** independent of $\Lambda$? The answer splits sharply by support class:

- **Uniform Syndeticity Under a Density Cap $M$:** For every $f \in L^1(\mathbb{R}^d)$ satisfying $(2)$ and every density cap $M < \infty$, there exists a uniform finite constant $R(f, M) < \infty$ such that **every** nonempty level-zero tiling $\Lambda$ with $\sup_x |\Lambda \cap B(x, 1)| \le M$ satisfies $\operatorname{gap}(\Lambda) \le R(f, M)$. (Any sequence of counterexamples $\Lambda_k$ with empty balls of radius $r_k \to \infty$ extracts via `half_space_ball_extraction_Rd` a nonzero translation-bounded limit measure $\mu_\infty$ supported in a closed half-space with $f * \mu_\infty = 0$, contradicting $(2) \implies (1)$.)
- **Density-Free Gap Bound for Compactly Supported 1D Tiles (`compact_support_no_right_gap_1d`, `compact_support_no_left_gap_1d`):** When $f \in L^1(\mathbb{R})$ is nonzero and compactly supported with $\operatorname{supp}(f) \subseteq [a, b]$ ($D := b - a = \operatorname{diam}(\operatorname{supp} f)$), **no density cap $M$ is needed at all**: EVERY nonempty locally finite level-zero tiling $\Lambda \subset \mathbb{R}$ satisfies
  $$\operatorname{gap}(\Lambda) < \operatorname{diam}(\operatorname{supp} f),$$
  because any empty open gap of length $\ge D$ adjacent to a point $\lambda_0 \in \Lambda$ isolates a single translate $f(\cdot - \lambda_0)$ on an interval of nonzero support. This bound is asymptotically sharp: $f = \mathbf{1}_{[0, \varepsilon]} - \mathbf{1}_{[D - \varepsilon, D]}$ is tiled at level zero by $\Lambda = (D - \varepsilon)\mathbb{Z}$ with gap $D - \varepsilon \to D$.
- **Strict Necessity of the Density Cap $M$ for Bandlimited Schwartz Tiles (`prime_denom_sums_injective`, `sum_roots_of_unity_zero`, `prime_denom_fourier_product_zero`, `prime_denom_harmonic_gap_bound`):** Without a density cap $M$, uniform gap bounds **fail completely** for bandlimited Schwartz tiles. Specifically, for ANY $f \in \mathcal{S}(\mathbb{R})$ with $\operatorname{supp}(\widehat{f}) \subseteq [-2, -1] \cup [1, 2]$ and ANY integer $L \ge 3$, set period $P = 2L$, frequency indices $K = \{2L, \dots, 4L\}$, choose distinct primes $p_k > 4L$ ($k \in K$), and define the prime-denominator convolution
  $$\Phi(j) := \sum_{k = 2L}^{4L} \frac{2L \cdot j_k}{k \cdot p_k}, \qquad j \in \prod_{k = 2L}^{4L} \{0, \dots, p_k - 1\}.$$
  1. **Zero collisions (`prime_denom_sums_injective`):** Unique factorization in $\mathbb{Z}$ forces $\Phi$ to be strictly injective, so $\Lambda_L := \operatorname{im}(\Phi) + 2L\mathbb{Z}$ is a **simple** periodic discrete set.
  2. **Exact level-zero tiling (`prime_denom_fourier_product_zero`):** Every periodic harmonic $k_0 / (2L) \in [1, 2]$ (and $-k_0 / (2L) \in [-2, -1]$) is annihilated identically because the $k = k_0$ factor in the product factorization is $\sum_{r=0}^{p_{k_0}-1} e^{-2\pi i r / p_{k_0}} = 0$.
  3. **Arbitrarily large empty gaps (`prime_denom_harmonic_gap_bound`):** For every $L \ge 3$,
     $$\max_j \Phi(j) < \sum_{k = 2L}^{4L} \frac{2L}{k} \le 1 + 2L \ln 2 < 1.8 L,$$
     leaving the entire open interval $(1.8 L, 2 L)$ of length $> 0.2 L \to \infty$ completely empty!

### 4. Unbounded Density Ratios $D^+(\Lambda_K) / D^-(\Lambda_K) \to \infty$ for a Single Fixed Schwartz Tile (`UniformGapAndRatios.lean`)
While the original `ARXM-30094` refutation achieved a fixed density contrast $D^+ / D^- = 3$, spacing $K$ shifted copies of the half-line satellite step at separation $L$ gives localized forcing bumps $g_j(x)$ obeying $|g_j(x)| \le A$ and $|g_j(x)| \le C / (x - jL)^2$ for $|x - jL| \ge L$. Using the exact telescoping bound $\sum_{m=1}^N m^{-2} \le 2 - 1/N$ (`sum_inv_sq_le_two_sub_inv`), Theorem `ramped_bump_sum_uniform_bound` proves
$$\left|\sum_{j=1}^K g_j(x)\right| \;\le\; 2 A + \frac{4 C}{L^2} \qquad (\forall x \in \mathbb{R},\;\forall K \ge 1),$$
**completely independent of $K$**. Substituting into the `ARXM-30094` contraction budget with $L$ large yields, for **one single fixed Schwartz tile $f \in \mathcal{S}(\mathbb{R}^d)$**, uniformly separated bounded-density level-zero tilings $\Lambda_K$ with **$D^-(\Lambda_K) = 1$, $D^+(\Lambda_K) = 2K + 1$, and ratio $D^+(\Lambda_K) / D^-(\Lambda_K) = 2K + 1 \to \infty$** (and by partial activation of sites, every real ratio $\rho \in [1, \infty)$).

### 5. Genuine Necessity of Bandlimitedness in Theorem 2 (`UniformGapAndRatios.lean`)
In dimensions $d \ge 2$, the bandlimited hypothesis $\widehat{f} \in C_c^\infty(\mathbb{R}^d)$ in the necessity direction $(1) \implies (2)$ of Theorem 2 is **genuinely essential** and cannot be relaxed to general Schwartz tiles $f \in \mathcal{S}(\mathbb{R}^d)$:
- Consider the explicit non-bandlimited Schwartz function $f \in \mathcal{S}(\mathbb{R}^2)$ defined by
  $$\widehat{f}(\xi_1, \xi_2) := \xi_2 \bigl(\sin^2(\pi\xi_1) + \sin^2(\pi\xi_2)\bigr) e^{-\pi(\xi_1^2 + \xi_2^2)}.$$
- Its exact zero set is $Z(\widehat{f}) = \{\xi_2 = 0\} \cup \mathbb{Z}^2$ (`nonbandlimited_schwartz_zero_set`): it vanishes identically along the entire radial line $\{\xi_2 = 0\}$ (violating condition $(2)$), vanishes on $\mathbb{Z}^2$ (so $\Lambda = \mathbb{Z}^2$ is a nonempty level-zero tiling), and is strictly nonzero everywhere outside $\{\xi_2 = 0\} \cup \mathbb{Z}^2$.
- Consequently, for EVERY nonempty bounded-density level-zero tiling $\Lambda \subset \mathbb{R}^2$ of $f$, the tempered distribution $\widehat{\delta_\Lambda}$ is supported in $\{\xi_2 = 0\} \cup \mathbb{Z}^2$, forcing $\delta_\Lambda$ to be $1$-periodic in $x_2$ with every nonzero vertical Fourier mode $\nu_n(x_1)$ ($n \in \mathbb{Z} \setminus \{0\}$) $1$-periodic in $x_1$. By Parseval non-constancy on the torus $\mathbb{R}/\mathbb{Z}$ (`nonempty_finite_torus_nonconstant_fourier`), any nonempty finite cross-section in $[0, 1)$ has a nonzero harmonic $n \ge 1$; hence $\Lambda$ must be $1$-periodic in both $x_2$ and (up to vertical modulation) meet every unit square translate, making EVERY nonempty bounded-density level-zero tiling of $f$ **relatively dense** even though condition $(2)$ fails!

### 6. Proof Outline of $(2) \implies (1)$ (`RelativeDensityRigidity.lean`)
1. **Gap-to-half-space extraction (`one_sided_gap_extraction_1d`, `half_space_ball_extraction_Rd`):** If $\Lambda \subset \mathbb{R}^d$ is closed, nonempty, and not relatively dense, then for each $k$ there exist a closest point $p_k \in \Lambda$ to an empty ball center, a unit normal $v_k \in \mathbb{S}^{d-1}$, and a radius $r_k \ge k$ such that $B(-r_k v_k, r_k)$ is disjoint from $\Lambda_k := \Lambda - p_k$. Passing to a subsequence with $v_k \to v \in \mathbb{S}^{d-1}$, any vague limit $\mu_\infty$ of $\delta_{\Lambda_k}$ is positive, translation-bounded, nonzero ($\mu_\infty(B(0,1)) \ge 1$), and supported in the closed half-space $\{x \cdot v \ge 0\}$.
2. **Wiener-amalgam stability:** For any $f \in L^1(\mathbb{R}^d)$ and $\phi \in C_c(\mathbb{R}^d)$, $g = \tilde{f} * \phi$ lies in the Wiener amalgam space $W(C_0, \ell^1)$, so $\langle f * \mu_\infty, \phi \rangle = \lim \langle f * \delta_{\Lambda_{k_j}}, \phi \rangle = 0$ and $f * \mu_\infty = 0$ a.e.
3. **Smooth half-space regularization & Wiener local inversion:** Rotating so $v = \mathbf{e}_1$ and setting $\nu := \psi * \mu_\infty$ with $\psi \in C_c^\infty((1, 2) \times B(0, 1))$, $\psi \ge 0, \int \psi = 1$, gives a smooth, bounded, nonnegative, nonzero $\nu$ supported in $[1, \infty) \times \mathbb{R}^{d-1}$ with $f * \nu \equiv 0$. Since $\widehat{f}(t_0, \mathbf{0}) \neq 0$, Wiener's local inversion lemma produces a product neighborhood $U = (a_1, b_1) \times B(0, \delta)$ on which $\widehat{\nu} = 0$ distributionally.
4. **Nonnegative bandlimited transverse slicing & elementary Schwarz reflection (`identity_on_slit_plane_of_interval_zero`, `bounded_affine_upper_half_plane_zero`, `nonneg_laplace_zero_implies_zero`):** Choosing $\phi'(x') = |g'(x')|^2 \ge 0$ with $\operatorname{supp}(\widehat{g'}) \subset B(0, \delta/2)$ and $\phi'(0) > 0$, each slice $h_{y'}(x_1) := \int_{\mathbb{R}^{d-1}} \nu(x_1, x') \phi'(x' - y')\,dx' \ge 0$ is smooth, bounded, supported in $[1, \infty)$, and satisfies $\widehat{h_{y'}} = 0$ on $(a_1, b_1)$. Its twice-integrated Fourier–Laplace transform $W_2(z) := \int_1^\infty e^{2\pi i z x_1} h_{y'}(x_1) x_1^{-2}\,dx_1$ satisfies $W_2'' = 0$ on $(-b_1, -a_1)$, hence equals $c_0 + c_1 z$ by Schwarz reflection, and vanishes identically by boundedness and $W_2(iy) \to 0$, forcing $h_{y'} \equiv 0$, $\nu \equiv 0$, and $\mu_\infty \equiv 0$, a contradiction.

### 7. Non-Uniform Density & Unbounded Ratios for **Radial** Bandlimited Schwartz Tiles (`d ≥ 2`, `UniformGapAndRatios.lean`)
Does $O(d)$-radial symmetry of a tile $f \in \mathcal{S}(\mathbb{R}^d)$ force uniform density on level-zero tilings in $d \ge 2$? **No** — even though radial tiles strictly enforce relative density $D^-(\Lambda) > 0$ by Theorem 2, they **still admit uniformly separated, genuinely non-product level-zero tilings with unbounded density ratios $D^+(\Lambda_K) / D^-(\Lambda_K) = 2K + 1 \to \infty$**:
- Lift the even 1D bump $\widehat{f_1}(\xi_1)$ supported in $[-\frac{1}{3}-\varepsilon, -\frac{1}{3}+\varepsilon] \cup [\frac{1}{3}-\varepsilon, \frac{1}{3}+\varepsilon]$ ($\varepsilon \le 10^{-8}$) radially via $\widehat{f}(\xi) := \varphi(\|\xi\|^2) \in C_c^\infty(\mathbb{R}^d)$ (supported in the radial annulus $\|\xi\|^2 \in [(\frac{1}{3}-\varepsilon)^2, (\frac{1}{3}+\varepsilon)^2] \subset (0, 1)$).
- For EVERY nonzero transverse lattice mode $k' \in \mathbb{Z}^{d-1} \setminus \{0\}$, $\|\xi_1, k'\|^2 \ge 1 > (\frac{1}{3}+\varepsilon)^2$, so $\widehat{f}(\xi_1, k') \equiv 0$ identically (`radial_annulus_orthogonal_modes_zero`). By $(d-1)$-dimensional Poisson summation, $\Lambda_1 \times \mathbb{Z}^{d-1}$ tiles $\mathbb{R}^d$ at level zero with $f$ for EVERY 1D level-zero tiling $\Lambda_1$ of $f_1$.
- Superposing orthogonal rotated copies shifted by $(0, 1/2)$ in $\mathbb{R}^2$, namely $\Lambda = (\Lambda_1 \times \mathbb{Z}) \sqcup (\mathbb{Z} \times (\Lambda_2 + 1/2))$, keeps all points uniformly separated by Euclidean distance **$\ge 47/300 > 0.156$** (`radial_superposition_uniform_separation_2d`), yielding genuinely non-product 4-quadrant asymptotic densities $(2,\; 2K + 2,\; 2K + 2,\; 4K + 2)$ (non-factorizing since $2(4K+2) \neq (2K+2)^2$) and density ratio $2K + 1 \to \infty$ for ONE SINGLE FIXED radial bandlimited Schwartz tile!

### 8. Multidimensional Non-Uniform Directional Density Landscapes
Lifting the satellite-cancellation contraction of `ARXM-30094` to $\mathbb{R}^d$ constructs, for every $d \ge 1$ and every binary array $e \in \{0, 1\}^{\mathbb{Z}^d}$, a uniformly separated, relatively dense level-zero tiling $\Lambda_e \subset \mathbb{R}^d$ by a single Schwartz tile $f \in \mathcal{S}(\mathbb{R}^d)$ realizing arbitrary non-product directional/sectorial density profiles (such as the $4$-sector angular checkerboard alternating densities $1$ and $3$ in $\mathbb{R}^2$, positive/negative orthant splits, and concentric radial-shell oscillations), together with the $B_d$-symmetric hypercube satellite multiplier $M_d(\xi) = \prod_{j=1}^d 2\cos(3\pi \xi_j / 2)$ vanishing to order $d$ at $(\pm 1/3, \dots, \pm 1/3)$ (`multidim_satellite_multiplier_zero`, `multidim_satellite_vanishing_bound`).

## Verification

```bash
# Lean 4 verification (0 errors, 0 warnings, 0 sorry, standard axioms only)
lake env lean RelativeDensityRigidity.lean
lake env lean UniformGapAndRatios.lean

# Exact rational Python verification
python3 check_relative_density.py
python3 check_uniform_gap_and_ratios.py
```
