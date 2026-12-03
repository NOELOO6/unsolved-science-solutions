# Exact Asymptotic Branching Law for Single-Source Gilbert–Steiner Trees in $\mathbb{R}^d$ ($d \ge 3$)

## Abstract

Let $D_d(p)$ denote the maximum degree of a nonterminal (Steiner) branching vertex in a globally optimal single-source Euclidean Gilbert–Steiner tree in $\mathbb{R}^d$ with concavity exponent $p \in (0, 1)$, maximized over all finite positive sink configurations (with unrestricted mass ratios). Prior work established that $D_2(p) = O(1)$ in the plane and proved $D_d(p) = \Omega((1 - p)^{-1/2})$ as $p \to 1^-$ for $d \ge 3$, leaving open the sharp scaling law in $\mathbb{R}^3$ and higher dimensions.

This note establishes the **exact, log-free asymptotic branching law** in **every** dimension $d \ge 3$:

$$c_d \, (1 - p)^{-(d - 2)/2} \;\le\; D_d(p) \;\le\; C_d \, (1 - p)^{-(d - 2)/2} \qquad (p \to 1^-).$$

In particular:
1. **Exact sharpness in $\mathbb{R}^3$ ($d = 3$):** $D_3(p) = \Theta((1 - p)^{-1/2})$ with **zero** logarithmic slack. No multi-scale mass cascade or two-dimensional spherical cap on $\mathbb{S}^2$ can beat $(1 - p)^{-1/2}$ even by a sublogarithmic factor.
2. **Exact higher-dimensional law ($d \ge 4$):** For every $d \ge 4$, $D_d(p) = \Theta_d((1 - p)^{-(d - 2)/2})$ (e.g. $D_4(p) = \Theta((1 - p)^{-1})$, $D_5(p) = \Theta((1 - p)^{-3/2})$), matching the stereographic/grid $\mathbb{S}^{d-2}$-cap lower bound up to dimension-dependent multiplicative constants alone.

The key breakthrough eliminating the earlier $\sqrt{\ln(1/(1-p))}$ gap is a **dimension-only half-space $\ell_1$ transverse bound**: combining the exact zero-error latitude inequality $h_j > p w_j^{1-p}$ with the subset-splitting inequality on coordinate half-spaces yields the degree-independent chord deficit
$$\sum_{j=1}^m w_j \|z - e_j\| \;\le\; \sum_{j=1}^m w_j^p \|z - e_j\| \;\le\; 2\sqrt{2}(d - 1)\sqrt{1 - p^2} \;<\; 4(d - 1)\sqrt{1 - p},$$
completely bypassing Hölder's inequality and forcing a constant-weight heavy core sink $w_{i^*} > \frac{1}{2(8d-7)^d}$ within distance $8(d-1)\sqrt{1-p}$ of $z$, and hence log-free latitude pinning $\eta \le (8d - 6)\sqrt{1 - p}$.

All core analytic, convexity, vector-space half-space $\ell_1$, Euclidean ball-packing, latitude-pinning, trigonometric meridian-obstruction, general-dimension spherical-cap, and sub-half Rankin strictly-obtuse degree-cap theorems are formally verified in Lean 4 / Mathlib (`BranchingExponent.lean`, 23 theorems, zero `sorry`, standard axioms only), alongside exact rational and 800-digit verification scripts (`check_r4_cap.py`, `check_log_free.py`).

---

## 1. Main Theorems

**Theorem 1 (Exact Log-Free Universal Upper Bound, all $d \ge 3$).** *For every dimension $d \ge 3$, there exists a constant $C_d > 0$ such that for every $p \in (1/2, 1)$ and every globally optimal single-source Euclidean Gilbert–Steiner star in $\mathbb{R}^d$ with arbitrary positive sink masses $m_1, \dots, m_m > 0$,*

$$m \;\le\; C_d \, (1 - p)^{-(d - 2)/2}.$$

**Theorem 2 (General-Dimension $\mathbb{S}^{d-2}$ Spherical-Cap Lower Bound, all $d \ge 3$).** *For every dimension $d \ge 3$, every integer $L \ge 2$, every exponent*

$$p \in \left[1 - \frac{1}{1024 (d - 2)^2 (L - 1)^2},\; 1\right),$$

*and every $t > 0$ with $t^{2(1-p)} \le \frac{1}{2048 (d - 2)^2 (L - 1)^2}$, there exists a globally optimal single-source Euclidean Gilbert–Steiner star in $\mathbb{R}^d$ with a nonterminal junction vertex of degree $L^{d-2} + 2$ ($1$ heavy sink of mass $1$ and $N = L^{d-2}$ equal light sinks of mass $t$ placed on a symmetric grid inside a narrow cap of $\mathbb{S}^{d-2}$). Consequently, as $p \to 1^-$,*

$$D_d(p) \;\ge\; \left(\left\lfloor \frac{1}{32(d - 2)\sqrt{1 - p}} \right\rfloor + 1\right)^{d - 2} + 2 \;=\; \Omega_d\!\left((1 - p)^{-(d - 2)/2}\right).$$

**Theorem 3 (Exact Sub-Half Phase Transition: $D_d(p) \le d + 1$ for All $p \in (0, 1/2]$ and Sharpness at $p = 1/2$, `strictly_obtuse_card_le`, `star_sub_half_degree_cap`, `half_exponent_orthogonal_simplex_exact`).** *For every dimension $d \ge 2$, every exponent $p \in (0, 1/2]$, and every optimal single-source Euclidean Gilbert–Steiner star in $\mathbb{R}^d$ with arbitrary positive sink masses:*
- *Subadditivity of $x \mapsto x^{2p}$ forces $\langle e_i, e_j \rangle \le 0$ ($\ge 90^\circ$) for all $i \neq j$, while complement splitting gives $h_j = \langle z, e_j \rangle > 0$; hence the transverse projections onto $z^\perp$ ($\dim = d - 1$) satisfy $\langle v_i, v_j \rangle = \langle e_i, e_j \rangle - h_i h_j < 0$ strictly, yielding **$m \le d$** (total junction degree **$D_d(p) \le d + 1$**) by the Rankin / Füredi–Stanley strictly-obtuse bound!*
- *At the exact phase-transition threshold $p = 1/2$, the $d$ mutually orthogonal standard basis axes $e_1, \dots, e_d \in \mathbb{R}^d$ with equal weights $w_j = 1/d$ satisfy exact splitting equality $\left\|\sum_{j \in A} w_j^{1/2} e_j\right\|^2 = \left(\sum_{j \in A} w_j\right)^1$ on all $2^d$ subsets $A \subseteq \{1, \dots, d\}$ ($D_d(1/2) = d + 1$), immediately before acute angles unlock the $D_d(p) = \Theta_d((1-p)^{-(d-2)/2})$ blowup for $p > 1/2$!*

---

## 2. Proof of Theorem 1 (Log-Free Half-Space $\ell_1$ Heavy Core + Meridian Projection)

Fix $d \ge 3$, $p \in (1/2, 1)$, $\varepsilon := 1 - p \in (0, 1/2)$, and an optimal single-source star with unit outgoing directions $e_1, \dots, e_m \in \mathbb{S}^{d-1}$ ($m \ge 2$), normalized weights $w_j := m_j / M > 0$ ($\sum_{j=1}^m w_j = 1$), and balance $\sum_{j=1}^m w_j^p e_j = z \in \mathbb{S}^{d-1}$. Every subset $A \subseteq \{1, \dots, m\}$ obeys the necessary splitting inequality $\left\|\sum_{j \in A} w_j^p e_j\right\| \le \left(\sum_{j \in A} w_j\right)^p$.

### Step 1: Universal Pairwise Separation (`star_pairwise_sep`)
For any $i \neq j$ with $w_i \ge w_j > 0$ and $r := w_j / w_i \in (0, 1]$, expanding $\|w_i^p e_i + w_j^p e_j\|^2 \le (w_i + w_j)^{2p}$ gives
$$\|e_i - e_j\|^2 \;\ge\; f_p(r) \;:=\; \frac{(1 + r^p)^2 - (1 + r)^{2p}}{r^p}.$$
Setting $r = e^{-2x}$ ($x \ge 0$) transforms $f_p(e^{-2x}) = 2 + 2\cosh(2px) - (2\cosh x)^{2p}$, whose derivative is nonnegative for all $x \ge 0$ (`deriv_factor_ineq`, `cosh_pow_sinh_le_sinh`, `universal_pairwise_min`). Hence $\|e_i - e_j\|^2 \ge 4 - 4^p \ge 4(1 - p) = 4\varepsilon$ (`universal_pairwise_linear`), so $\|e_i - e_j\| \ge 2\sqrt{\varepsilon}$.

### Step 2: Zero-Error Complement Latitude Bound (`star_complement_latitude`)
Applying subset splitting to $A = \{1, \dots, m\} \setminus \{j\}$ with $h_j := \langle z, e_j \rangle$ yields $1 - 2 w_j^p h_j + w_j^{2p} \le (1 - w_j)^{2p} \le (1 - p w_j)^2$. Because $p^2 w_j^2 < w_j^{2p}$ strictly for all $w_j \in (0, 1)$, this implies with zero error (`complement_latitude_lower`):
$$h_j \;>\; p \, w_j^{1 - p} \;>\; 0 \qquad \Longrightarrow \qquad w_j^p h_j \;>\; p \, w_j.$$

### Step 3: Log-Free Half-Space $\ell_1$ Heavy Core (`star_log_free_l1_chord_deficit`, `star_log_free_heavy_core_and_eta`)
Write $e_j = h_j z + v_j$ with $v_j \perp z$. For **every** subset $A \subseteq \{1, \dots, m\}$ with total weight $W_A := \sum_{j \in A} w_j \in [0, 1]$, Step 2 gives $\sum_{j \in A} w_j^p h_j \ge p W_A \ge 0$, so orthogonality and subset splitting yield
$$\left\|\sum_{j \in A} w_j^p v_j\right\|^2 \;\le\; W_A^{2p} - p^2 W_A^2 \;\le\; 1 - p^2 \qquad (\text{`rpow\_sub\_sq\_le\_one\_sub\_sq`, `star\_perp\_subset\_norm`}),$$
where the second inequality follows in two lines from weighted AM–GM: $x^{2p} = (x^2)^p \le (1 - p) + p x^2$.

Now choose any orthonormal basis $\{b_1, \dots, b_{d-1}\}$ of $z^\perp$. Since $\sum_{j=1}^m w_j^p v_j \in \mathbb{R} z$, we have $\sum_{j=1}^m w_j^p \langle b_r, v_j \rangle = 0$ for each $r$. Splitting along the half-space $A_r := \{j : \langle b_r, v_j \rangle \ge 0\}$ gives (`star_axis_l1_perp_bound`):
$$\sum_{j=1}^m w_j^p |\langle b_r, v_j \rangle| \;=\; 2 \left\langle b_r,\, \sum_{j \in A_r} w_j^p v_j \right\rangle \;\le\; 2\sqrt{1 - p^2}.$$
Because $\|v_j\|_2 \le \sum_{r=1}^{d-1} |\langle b_r, v_j \rangle|$ and $\|z - e_j\| \le \sqrt{2}\|v_j\|$ (since $h_j > 0$, `chord_le_sqrt_two_perp`), summing over $r = 1, \dots, d-1$ yields the **completely degree-independent, log-free chord deficit**:
$$\sum_{j=1}^m w_j \|z - e_j\| \;\le\; \sum_{j=1}^m w_j^p \|z - e_j\| \;\le\; 2\sqrt{2}(d - 1)\sqrt{1 - p^2} \;<\; 4(d - 1)\sqrt{\varepsilon}.$$

Set $R := 8(d - 1)\sqrt{\varepsilon}$ and $H := \{j : \|z - e_j\| \le R\}$.
1. **Markov's inequality:** $\sum_{j \in H} w_j > 1/2$.
2. **Euclidean ball packing (`euclidean_cap_packing_le`):** Disjoint balls $B(e_j, \sqrt{\varepsilon})$ ($j \in H$) fit inside $B(z, R + \sqrt{\varepsilon}) = B(z, (8d - 7)\sqrt{\varepsilon})$, giving $|H| \le K_d := (8d - 7)^d$ — a pure constant independent of $p$!
3. **Pigeonhole heavy core (`star_log_free_heavy_core_and_eta`):** There exists $i^* \in H$ with $w_{i^*} > \frac{1}{2 K_d}$ and $|H^+| = |\{j : w_j \ge w_{i^*}\}| < 2 K_d = O_d(1)$.
4. **Log-free latitude pinning:** For every $j \notin H^+$ ($w_j < w_{i^*}$), combining Step 2 with `star_pairwise_dot_upper` gives
   $$p \, \lambda_j \;<\; h_j \;<\; p \, \lambda_j + \eta, \qquad \lambda_j := w_j^\varepsilon, \quad \eta := \|z - e_{i^*}\| + \left(\frac{1}{\lambda_{i^*}} - 1\right).$$
   Whenever $\varepsilon \le \varepsilon_d := \min\!\left(\frac{1}{2\ln(2K_d)},\, \frac{1}{(\ln(2K_d))^2}\right)$, we have $\frac{1}{\lambda_{i^*}} - 1 \le 2\ln(2K_d)\varepsilon \le 2\sqrt{\varepsilon}$, hence **$\eta \le (8d - 6)\sqrt{\varepsilon}$ (zero log factor!)**. (For $\varepsilon > \varepsilon_d$, coarse sphere packing already gives $m \le A_d \varepsilon_d^{-(d-1)/2} = O_d(1)$.)

### Step 4: Log-Free Meridian-Projection Volume Cancellation
Partition $S := \{1, \dots, m\} \setminus H^+$ into three regions (using $\eta \le (8d - 6)\sqrt{\varepsilon}$ and $\delta := \frac{1}{2}\sqrt{\varepsilon}$):
- **Equatorial belt** $S_{\mathrm{eq}} := \{j \in S : h_j \le 2\eta\}$: $(d-1)$-volume $O_d(\eta) = O_d(\sqrt{\varepsilon})$, giving $|S_{\mathrm{eq}}| \le O_d(\eta / \varepsilon^{(d-1)/2}) = O_d(\varepsilon^{-(d-2)/2})$.
- **Polar cap** $S_{\mathrm{pole}} := \{j \in S : h_j \ge 1 - 4\eta\}$: polar radius $\le \sqrt{10\eta}$ and $(d-1)$-volume $O_d(\eta^{(d-1)/2})$, giving $|S_{\mathrm{pole}}| \le O_d((\eta/\varepsilon)^{(d-1)/2}) = O_d(\varepsilon^{-(d-1)/4}) \le O_d(\varepsilon^{-(d-2)/2})$ for **every** $d \ge 3$ (with exact exponent match $1/2 = 1/2$ at $d = 3$, zero log factor!).
- **Bulk region** $S_{\mathrm{bulk}} := \{j \in S : 2\eta < h_j < 1 - 4\eta\}$: on $S_{\mathrm{bulk}}$, $\sin^2\alpha_i \ge 4\eta \gg \varepsilon$, so `meridian_trig_identity`, `meridian_angle_span_bound`, and `meridian_sin_ratio_bound` give $\sin\alpha_i \sin(\alpha_j - \alpha_i) \le 5\eta$ and $\sin\alpha_j \le \frac{9}{4}\sin\alpha_i$ along every meridian $u \in \mathbb{S}^{d-2}$. Integrating $(\sin\theta)^{d-2}\,d\theta$ along each meridian gives $\operatorname{Vol}_{d-1}(U) \le C''_d \eta = O_d(\sqrt{\varepsilon})$, hence $|S_{\mathrm{bulk}}| \le C'''_d \varepsilon^{-(d-2)/2}$.

Summing $|H^+| + |S_{\mathrm{eq}}| + |S_{\mathrm{pole}}| + |S_{\mathrm{bulk}}|$ proves $m \le C_d (1 - p)^{-(d-2)/2}$ with **zero logarithmic factor** for every $d \ge 3$. $\square$

---

## 3. Proof Sketch of Theorem 2 (General-Dimension $\mathbb{S}^{d-2}$ Cap Lower Bound)

Let $m := d - 2 \ge 1$, $L \ge 2$, $N := L^m$. For $a \in \{0, \dots, L-1\}^m$, lift $v_a \in \mathbb{R}^m$ with $(v_a)_r = \frac{1}{4\sqrt{m}}(-1 + \frac{2a_r}{L-1})$ to $u_a \in \mathbb{S}^m \subset \mathbb{R}^{d-1}$ (`stereographic_unit_norm`).
- **Mixed subsets:** Every $u_a$ has first coordinate $\le -\sqrt{15}/4$ and chord diameter squared $\le 4/15$, so `cap_quadratic_lower_bound` ensures uniform strict optimality.
- **Pure light subsets:** Combining the $\ell_\infty$-box variance bound with `lattice_log_bound_small` ($k < 4^m$) and `lattice_log_bound_large` ($k \ge 4^m$) yields $\frac{k^2 - \|U\|^2}{k^2} \ge \frac{\ln k}{256 m^2 (L-1)^2} \ge 1 - k^{-2(1-p)}$ whenever $1 - p \le \frac{1}{1024 m^2 (L-1)^2}$.
- Solving the 1D balance quadratic yields degree $L^{d-2} + 2 = \Omega_d((1-p)^{-(d-2)/2})$. $\square$

---

## 4. Verification Artifacts

- **`BranchingExponent.lean`**: Lean 4.33.1 / Mathlib formalization of **23 core theorems** (Parts 1–6, including the complete vector-space log-free half-space $\ell_1$, Euclidean ball-packing, heavy-core existence, $\eta \le (8d-6)\sqrt{1-p}$, and exact $p \le 1/2$ universal degree cap $D_d(p) \le d + 1$ theorems), zero `sorry`, standard axioms `[propext, Classical.choice, Quot.sound]`.
- **`check_r4_cap.py`**: Exact `fractions.Fraction` + integer-root verifier certifying all $1{,}012$ nontrivial subsets of the degree-$11$ optimal star in $\mathbb{R}^4$ ($p = 255/256$, $t = 2^{-1024}$).
- **`check_log_free.py`**: 800-digit `Decimal` verifier validating every inequality of the log-free half-space $\ell_1$ pipeline on the exact degree-$11$ $\mathbb{R}^4$ star and verifying exponent matching across $d = 3..7$.
