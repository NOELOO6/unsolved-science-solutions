# Sharp $C^1$ Linearization Counterexamples in Hilbert Spaces (`FORM-20275`)

**Complete Resolution of Problem 1 (Exact $r = 0$ and Two-Band $|\sigma(A)| = [ab, b] \cup \{a\}$) and Exact $r = 0$ Refinement of Problem 4 (Theorem 9) of Rodrigues & Solà-Morales (2012)**

## Problem Statement

In their 2012 survey paper *Known Results and Open Problems on $C^1$ linearization in Banach Spaces* (*São Paulo J. Math. Sci.* **6**(2), 375–384, DOI `10.11606/issn.2316-9028.v6i2p375-384`), H. M. Rodrigues and J. Solà-Morales showed that the finite-dimensional $C^1$ linearization theorem of Hartman (1960) fails in infinite-dimensional Hilbert spaces once the spectral band non-resonance condition
$$|\sigma(A)| \subset \bigcup_{i=1}^n (\nu_i^-, \nu_i^+), \qquad \nu_1^+ \nu_i^+ < \nu_i^- \quad (i = 1, \dots, n)$$
is violated. Using Möbius-transformed unilateral shift operators $M = g(J)$ on $\ell^2$ with diagonal entry $g(0) = b$, their Theorem 6 (and Theorem 9 for order $1 + \eta$ nonlinearities) required a strictly positive spectral overshoot $r > 0$, achieving only
$$[b^2, b] \subset |\sigma(A_{b,r})| \subset [b^2, b + r] \qquad (\text{respectively } [c^{1+\eta}, c] \subset |\sigma(A_{c,r})| \subset [c^{1+\eta}, c + r]),$$
because by the Maximum Modulus Principle no non-constant holomorphic function $g : \mathbb{D} \to \mathbb{C}$ with $g(0) = b$ can satisfy $|g(\zeta)| \le b$ throughout $\mathbb{D}$.

They therefore posed **Problem 1** (p. 381):

> **Problem 1 (Better counter-examples).** *A better understanding of the non-resonance conditions (2) needs better counterexamples. It would be good to have a counterexample as in Theorem 6 but with $r = 0$. Or, even better, a counterexample with $|\sigma(A)| = [ab, b] \cup \{a\}$, with $0 < b < a < 1$.*

We completely resolve **both parts of Problem 1**, as well as the exact **$r = 0$ refinement of Problem 4 / Theorem 9** for arbitrary nonlinearity order $\eta > 0$, by replacing the interior-diagonal Möbius construction with an explicit real-symmetric conformal map from the unit disk $\mathbb{D}$ onto a circular segment $\Omega = \{w \in \mathbb{C} : |w| < b,\; \operatorname{Re} w > c\}$ whose outer boundary contains a full circular arc of exact radius $b$ and whose inner boundary meets the real axis at $c$.

---

## Main Results

For any $0 < c < b < 1$, let $\rho := c / b \in (0, 1)$, $\alpha := \arccos(\rho) \in (0, \pi/2)$, and $\kappa := \alpha / \pi \in (0, 1/2)$. Define the explicit real-symmetric conformal map $g : \mathbb{D} \to \Omega := \{w \in \mathbb{C} : |w| < b,\; \operatorname{Re} w > c\}$ by
$$u(\zeta) = \frac{1 - i \zeta}{1 + i \zeta}, \qquad v(\zeta) = u(\zeta)^{\alpha / \pi}, \qquad g(\zeta) = b \, \frac{e^{-i\alpha} + e^{i\alpha/2} v(\zeta)}{1 + e^{-i\alpha/2} v(\zeta)}.$$
Let $H^2 \subset L^2(\mathbb{T}, \mathbb{C})$ be the complex Hardy space, $H^2_{\mathbb{R}} = \{f \in H^2 : \operatorname{Im} \hat{f}(n) = 0\;\forall n\} \cong \ell^2(\mathbb{N}, \mathbb{R})$ be the real Hardy Hilbert space, and $M = T_g : H^2 \to H^2$ (with real restriction $M_{\mathbb{R}} : H^2_{\mathbb{R}} \to H^2_{\mathbb{R}}$) be the analytic Toeplitz operator of multiplication by the boundary symbol $g(e^{i\theta})$.

1. **Exact Conformal Segment Geometry & Toeplitz Spectrum (`spectrum_toeplitzH2`, `spectrum_moduli_toeplitzH2`):**
   - $g$ is holomorphic on $\mathbb{D}$, maps $\mathbb{D}$ bijectively onto $\Omega$ with explicit inverse `gInv`, and satisfies $g(\bar{\zeta}) = \overline{g(\zeta)}$ (all Fourier/Taylor coefficients are real).
   - On the entire right semicircle $\theta \in (-\pi/2, \pi/2)$, $|g(e^{i\theta})| = b$ identically.
   - On the entire left semicircle $\theta \in (\pi/2, 3\pi/2)$, $\operatorname{Re} g(e^{i\theta}) = c$ identically, with $g(-1) = c$ and $|g(e^{i(\pi+s)}) - c| \le 2 b s$ for all $s \in [0, 1/2]$, proving $\mathbf{1} \notin \operatorname{Ran}(c I - M)$ (`oneH2_not_mem_range_c_sub_toeplitzH2`).
   - $\|M\| \le b$, $\sigma(M) = \overline{\Omega} = \{w \in \mathbb{C} : |w| \le b \;\text{and}\; \operatorname{Re} w \ge c\}$, and
     $$|\sigma(M)| = [c, b] \qquad (\text{exact, } r = 0).$$

2. **Theorem 1 — Resolution of Problem 1, Part (a) (`problem1_part_a_sharp_r0`):**
   For every $0 < b < 1$, set $c = b^2$. On the real Hilbert space $E_1 = \mathbb{R} \times H^2_{\mathbb{R}} \cong \ell^2(\mathbb{N}, \mathbb{R})$, define
   $$A_1(y, f) = (b y,\; M_{\mathbb{R}} f), \qquad T_1(y, f) = (b y,\; M_{\mathbb{R}} f + y^2 \cdot \mathbf{1}).$$
   Then $A_1$ is an invertible contraction ($\|A_1\| \le b < 1$) whose complexification $A_{1,\mathbb{C}}$ has **exact spectral modulus set**
   $$|\sigma(A_{1,\mathbb{C}})| = [b^2, b] \qquad (r = 0),$$
   $T_1$ is an analytic quadratic perturbation with $T_1(0) = 0$ and $DT_1(0) = A_1$, and there exists **no** local conjugacy $S : E_1 \to E_1$ with $S(0) = 0$, Fréchet differentiable at $0$ with invertible derivative $DS(0)$, satisfying $T_1 \circ S = S \circ A_1$ on any neighborhood of $0$.

3. **Theorem 2 — Sharp $r = 0$ Refinement of Problem 4 / Theorem 9 (`problem1_part_a_higher_order_r0`):**
   For every $0 < b < 1$ and every $\eta > 0$, setting $c = b^{1+\eta}$ gives an invertible contraction $A_1$ with **exact** $|\sigma(A_{1,\mathbb{C}})| = [b^{1+\eta}, b]$ ($r = 0$) and a $C^{1,\eta}$ perturbation $T_1(y, f) = (b y,\; M_{\mathbb{R}} f + |y|^{1+\eta} \cdot \mathbf{1})$ admitting no local conjugacy differentiable at $0$ with invertible derivative.

4. **Theorem 3 — Resolution of Problem 1, Part (b) (`problem1_part_b_two_band`):**
   For every $0 < b < a < 1$, set $c = a b$. On the real Hilbert space $E_2 = \mathbb{R} \times \mathbb{R} \times H^2_{\mathbb{R}} \cong \ell^2(\mathbb{N}, \mathbb{R})$, define
   $$A_2(y, w, f) = (a y,\; b w,\; M_{\mathbb{R}} f), \qquad T_2(y, w, f) = (a y,\; b w,\; M_{\mathbb{R}} f + (y w) \cdot \mathbf{1}).$$
   Then $A_2$ is an invertible contraction ($\|A_2\| \le a < 1$) whose complexification $A_{2,\mathbb{C}}$ has **exact spectral modulus set**
   $$|\sigma(A_{2,\mathbb{C}})| = [a b, b] \cup \{a\},$$
   $T_2$ is an analytic quadratic perturbation with $T_2(0) = 0$ and $DT_2(0) = A_2$, and there exists **no** local $C^1$ conjugacy $S : E_2 \to E_2$ around $0$ with $S(0) = 0$ and invertible $DS(0)$ satisfying $T_2 \circ S = S \circ A_2$ near $0$.

5. **Time-One ODE Realization (verified in `check.py`):**
   Since $\sigma(M) = \overline{\Omega} \subset \{\operatorname{Re} w \ge c > 0\}$, the principal logarithm $\log g$ belongs to $A(\mathbb{D})$ with real Taylor coefficients, and the holomorphic function $\beta(\zeta) = \frac{\ln c - \log g(\zeta)}{c - g(\zeta)}$ has a removable singularity at $g(-1) = c$ (with limit $1/c$), so $\beta \in H^2_{\mathbb{R}}$. Thus $T_1$ (at $c = b^2$) is the exact time-one map of the analytic Hilbert-space ODE $\dot{y} = (\ln b) y$, $\dot{f} = T_{\log g} f + y^2 \beta$ (and analogously for $T_2$ with $\dot{y} = (\ln a) y$, $\dot{w} = (\ln b) w$, $\dot{f} = T_{\log g} f + y w \beta$).

---

## Proof Method

The key conceptual breakthrough that removes the $r > 0$ overshoot completely is replacing interior maximum-modulus rigidity (which forced $g(0) = b$ and hence $\sup_{\mathbb{D}} |g| > b$) by **boundary circular-arc rigidity on a full semicircle** combined with an elementary algebraic defect recurrence:

1. **Boundary Modulus Rigidity without Overshoot:**
   Writing $v = r e^{i\phi}$ ($r > 0$, $|\phi| \le \alpha/2$), two exact trigonometric identities establish
   $$|1 + e^{-i\alpha/2} v|^2 - |e^{-i\alpha} + e^{i\alpha/2} v|^2 = 4 r \sin(\phi + \alpha/2) \sin \alpha \ge 0$$
   and
   $$\operatorname{Re} w(v) - c = b \sin\alpha \, \frac{2 r \sin(\alpha/2 - \phi)}{|1 + e^{-i\alpha/2} v|^2} \ge 0.$$
   Hence $|g(\zeta)| < b$ and $\operatorname{Re} g(\zeta) > c$ throughout $\mathbb{D}$, while $|g(e^{i\theta})| = b$ identically on the entire right semicircle $I = (-\pi/2, \pi/2)$ and $\operatorname{Re} g(e^{i\theta}) = c$ identically on the left semicircle $(\pi/2, 3\pi/2)$.

2. **Elementary 3-Line Hardy Uniqueness (`hardy_eq_zero_of_ae_zero_right`):**
   If $H \in H^2$ vanishes a.e. on the right semicircle $I = (-\pi/2, \pi/2)$, then its $\pi$-rotation $H_{\mathrm{rot}}(\theta) = H(\theta + \pi)$ vanishes a.e. on the left semicircle, so $H \cdot H_{\mathrm{rot}} = 0$ a.e. on $\mathbb{T}$. By Parseval's identity for the Fourier basis (`hasSum_fourierCoeff_mul`), for every $N \ge 0$,
   $$0 = \widehat{H \cdot H_{\mathrm{rot}}}(N) = \sum_{k=0}^{N} (-1)^k \hat{H}(N - k) \hat{H}(k).$$
   Strong induction on the least $m \ge 0$ with $\hat{H}(m) \ne 0$ evaluates $N = 2m$ to $(-1)^m \hat{H}(m)^2 = 0$, proving $H = 0$ without Jensen's formula or F. & M. Riesz.

3. **Unified Division-Free Defect Recurrence (`core_recurrence_contradiction`):**
   - In **Theorems 1 and 2**, differentiating $T_1 \circ S = S \circ A_1$ at $0$ gives $A_1 L = L A_1$; since $M_{\mathbb{R}}$ has no eigenvalue $\ge b$ (`toeplitzH2R_no_eigenvalue_ge_b`), $L e_y = (c_1, 0)$ with $c_1 \ne 0$. Evaluating $S$ along $(b^k y_0, 0)$ forces $u(b^k y_0) = b^k c_1 y_0$ and gives $h_k \in H^2$ with $h_{k+1} = M h_k + c^k K \mathbf{1}$ ($K = |c_1 y_0|^{1+\eta} \ne 0$) and $b^{-k} \|h_k\| \to 0$.
   - In **Theorem 3**, $A_2 L = L A_2$ forces $L e_y = (c_1, 0, 0)$ and $L e_w = (0, d_2, 0)$ ($c_1, d_2 \ne 0$). Because $b < a$, iterating along $(a^k y, b^k w, 0)$ yields $u(y, w) = c_1 y$. Differentiating the $C^1$ conjugacy $T_2(S(y, w, 0)) = S(a y, b w, 0)$ with respect to $w$ at $w = 0$ yields $\partial_w v(y, 0) = d_2$ and $b \Psi(a y) = M_{\mathbb{R}} \Psi(y) + (c_1 d_2 y) \mathbf{1}$ with $\Psi(y) \to 0$ as $y \to 0$; setting $h_k = \Psi(a^k y_0)$ yields $b h_{k+1} = M h_k + a^k K \mathbf{1}$ ($K = c_1 d_2 y_0 \ne 0$) with $\|h_k\| \to 0$.
   - In **all three cases**, the defect sequence
     $$D_k := (c I - M) h_k - q^k K \mathbf{1} \in H^2$$
     satisfies the exact recurrence $\mathrm{scale} \cdot D_{k+1} = M D_k$ (with $\mathrm{scale} \cdot q = c$), so $|D_0(\theta)| = (\mathrm{scale}/b)^k |D_k(\theta)|$ a.e. on the right semicircle $I$ where $|g(\theta)| = b$. Since $(\mathrm{scale}/b)^k \|D_k\|_{H^2} \to 0$, we obtain $D_0 = 0$ a.e. on $I$, hence $D_0 = 0$ in $H^2$ by Hardy uniqueness, yielding $(c I - M)(K^{-1} h_0) = \mathbf{1}$ — contradicting `oneH2_not_mem_range_c_sub_toeplitzH2`.

---

## Limitations and Scope

- **Completely solved in this work:** Both parts of **Problem 1** (exact $r = 0$ counterexample with $|\sigma(A)| = [b^2, b]$, and two-band counterexample with $|\sigma(A)| = [ab, b] \cup \{a\}$ for all $0 < b < a < 1$) and the exact **$r = 0$ refinement of Problem 4 / Theorem 9** ($|\sigma(A)| = [b^{1+\eta}, b]$ for all $\eta > 0$) of Rodrigues & Solà-Morales (2012).
- **Separate open problems not claimed here:** Rodrigues & Solà-Morales (2012) also list **Problem 2** (whether non-linearizable counterexamples exist with a self-adjoint or normal linear part $A$, or whether the non-resonance condition (2) can be improved for normal/self-adjoint operators) and **Problem 3** (generalizing the positive $C^1$ linearization Theorem 3 to higher-order nonlinearities $X(x) = O(|x|^{1+\eta})$). Our operators $M = T_g$ are non-normal analytic Toeplitz operators, so Problems 2 and 3 remain genuinely open directions outside the scope of this solution.
- **Regularity distinction between Theorem 1 and Theorem 3:** Theorem 1 (and Theorem 2) rules out any local conjugacy $S$ that is merely Fréchet differentiable at $0$ with invertible $DS(0)$, whereas Theorem 3 rules out any local $C^1$ conjugacy (`ContDiffAt ℝ 1 S 0`, matching the $C^1$ linearization class in Problem 1 and Theorem 3 of Rodrigues & Solà-Morales).

---

## Verification and Reproduction

- **Lean 4.36 formal proof:** [`SharpC1Linearization.lean`](SharpC1Linearization.lean) — complete machine-checked proof of `spectrum_toeplitzH2`, `spectrum_moduli_toeplitzH2`, `oneH2_not_mem_range_c_sub_toeplitzH2`, `hardy_eq_zero_of_ae_zero_right`, `core_recurrence_contradiction`, `problem1_part_a_sharp_r0`, `problem1_part_a_higher_order_r0`, and `problem1_part_b_two_band`, using zero `sorry`, zero custom axioms, and only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Python verification script:** [`check.py`](check.py) — independent numerical and symbolic verification of the conformal map, exact boundary identities, explicit inverse, Lipschitz singularity bound, analyticity/real-symmetry of Fourier coefficients, Toeplitz resolvent blowup, and time-one ODE integral identity across all three families.

To reproduce all checks:

```bash
python3 check.py
python3 tools/lean_check.py --require-compile SharpC1Linearization.lean
```

---

## References

1. H. M. Rodrigues and J. Solà-Morales, *Known Results and Open Problems on $C^1$ linearization in Banach Spaces*, São Paulo Journal of Mathematical Sciences **6**(2) (2012), 375–384. DOI: [10.11606/issn.2316-9028.v6i2p375-384](https://doi.org/10.11606/issn.2316-9028.v6i2p375-384)
2. H. M. Rodrigues and J. Solà-Morales, *Invertible contractions and asymptotically stable ODE's that are not $C^1$-linearizable*, Journal of Dynamics and Differential Equations **18**(4) (2006), 961–974. DOI: [10.1007/s10884-006-9053-y](https://doi.org/10.1007/s10884-006-9053-y)
3. H. M. Rodrigues and J. Solà-Morales, *Smooth linearization for a saddle on Banach spaces*, Journal of Dynamics and Differential Equations **16**(3) (2004), 767–793. DOI: [10.1007/s10884-004-6116-9](https://doi.org/10.1007/s10884-004-6116-9)
4. P. Hartman, *On local homeomorphisms of Euclidean spaces*, Boletín de la Sociedad Matemática Mexicana **5** (1960), 220–241.
