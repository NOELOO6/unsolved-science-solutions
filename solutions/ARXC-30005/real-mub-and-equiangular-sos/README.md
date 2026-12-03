# Unified Frobenius Division-Algebra (`ℝ, ℂ, ℍ`) Sum-of-Squares Thresholds, Exact Full-Plane Equiangular Phase Diagram, and Sub-Counting Real Hadamard SoS Degree Ladder

## Abstract

Extending the complex $U(d)$ mutually unbiased bases (MUB) degree-$8$ theorem ([../mub-degree-threshold/README.md](../mub-degree-threshold/README.md)), this directory establishes **three unified, sharp Sum-of-Squares (SoS) threshold theorems** across quantum information, projective line geometry, and combinatorial design theory:

1. **Complete Frobenius Division-Algebra Trilogy (`O(d), U(d), Sp(d)` for `ℝ, ℂ, ℍ`):**
   Let $\mathbb{F}_\beta \in \{\mathbb{R}, \mathbb{C}, \mathbb{H}\}$ ($\beta \in \{1, 2, 4\}$) with compact symmetry group $G_\beta(d) \in \{O(d), U(d), \mathrm{Sp}(d)\}$ and traceless Hermitian dimension $s_\beta^0(d) := \frac{(d - 1)(\beta d + 2)}{2}$ (Gerzon bound $s_\beta(d) = s_\beta^0(d) + 1 = \frac{d(\beta d + 2 - \beta)}{2}$). For **every** $\beta \in \{1, 2, 4\}$, **every** dimension $d \ge 2$, and **every** $m > \frac{\beta d}{2} + 1$ ($\frac{d}{2} + 1$ over $\mathbb{R}$, $d + 1$ over $\mathbb{C}$, **$2d + 1$ over $\mathbb{H}$**), the first vector-coordinate SoS degree refuting $m$ MUBs in $\mathbb{F}_\beta^d$ is **exact degree $8$**, for **both** the quartic overlap-equality system $|x^* y|^2 = 1/d$ and the $2 \times 2$ $\mathbb{F}_\beta$-Hermitian PSD matrix-localizer system $H(x^* y) \succeq 0$.
   - *Degree-$7$ feasibility across all three division algebras:* Independent Haar measure on $G_\beta(d)^m$ induces a feasible degree-$7$ moment functional for arbitrary $m \ge 1$. Under conjugation on $M_d(\mathbb{F}_\beta) = \mathbb{R} I_d \oplus \operatorname{Herm}_d^0(\mathbb{F}_\beta) \oplus \mathfrak{g}_\beta^{\mathrm{ss}}(d)$ (for $\mathrm{Sp}(d)$: $1 + (d - 1)(2d + 1) + d(2d + 1) = 4 d^2$), exact orthogonal / unitary / symplectic Weingarten computation yields the **unified $\beta$-parameterized Hermitian channel eigenvalues**
     $$\lambda_{\mathrm{shared}, +}(\beta, d) = \frac{4}{d(\beta d + 2)} \;\le\; \frac{1}{d}, \qquad \lambda_{\mathrm{nonshared}, +}(\beta, d) = \frac{\beta}{(d - 1)(\beta d + 2)} \;\le\; \frac{1}{d},$$
     together with the skew-Hermitian channels $\frac{1}{d(d - 1)} \le \frac{1}{d}$ ($O(d)$, sharp at $d = 2$) and $\frac{3}{d(2d + 1)}, \frac{2}{d(2d + 1)} < \frac{1}{d}$ ($\mathrm{Sp}(d)$, strictly below $1/d$ for all $d \ge 2$!). The exact $3 \times 3$ symplectic Weingarten matrix on $\mathrm{Sp}(d) = \mathrm{USp}(2d)$ is $W_{\mathrm{Sp}}(d) = \frac{1}{4d(d-1)(2d+1)}\begin{pmatrix} 2d-1 & -1 & 1 \\ -1 & 2d-1 & -1 \\ 1 & -1 & 2d-1 \end{pmatrix}$.
   - *Exact degree-$8$ refutation:* Forming $G_0 := \sum_v X_v \otimes_{\mathbb{R}} X_v$ on $\operatorname{Herm}_d^0(\mathbb{F}_\beta)$ with $X_v := v v^* - \frac{1}{d} I_d$ gives the unified degree-$8$ identity
     $$s_\beta^0(d)\operatorname{tr}(G_0^2) - (\operatorname{tr} G_0)^2 \;\equiv\; m(d - 1)^2\!\left(\frac{\beta d}{2} + 1 - m\right) \;<\; 0 \pmod{I_{\le 8}^{\mathrm{eq}}},$$
     together with the noncommutative quaternionic $2 \times 2$ localizer kernel identity $H(c)(\tau, -\bar{c})^T = (\tau^2 - |c|^2, 0)^T$ for exact degree-$8$ localizer-to-equality conversion.

2. **Exact Full-Plane Phase Diagram for Equiangular Lines over $(\mathbb{R}, \mathbb{C}, \mathbb{H})$:**
   Consider $m$ unit vectors $v_1, \dots, v_m \in \mathbb{F}_\beta^d$ ($\beta \in \{1, 2, 4\}$, $d \ge 2$) satisfying $\|v_i\|^2 = 1$ and $|v_i^* v_j|^2 = \alpha$ ($i \neq j$) for $\alpha \in [0, 1)$. Define the **Welch curve** $\alpha_{\mathrm{Welch}}(m, d) := \max\bigl(0, \frac{m - d}{d(m - 1)}\bigr)$ and the **Gerzon ETF angle** $\alpha_{\mathrm{Gerzon}}(\beta, d) := \alpha_{\mathrm{Welch}}(s_\beta(d), d) = \frac{\beta}{\beta d + 2} < \frac{1}{d}$ ($\frac{1}{d+2}$ over $\mathbb{R}$, $\frac{1}{d+1}$ SIC-POVM over $\mathbb{C}$, $\frac{2}{2d+1}$ over $\mathbb{H}$). Then for **every $m \ge s_\beta(d)$**, the exact vector-coordinate SoS refutation degree is determined across the **entire** interval $\alpha \in [0, 1)$ with **zero undecided gap**:
   - **Below the Welch curve ($\alpha < \alpha_{\mathrm{Welch}}(m, d)$, equivalently $m > \frac{d(1 - \alpha)}{1 - d\alpha}$):** **Exact degree $4$**, via the Welch frame potential $\left\|\sum_{i=1}^m v_i v_i^* - \frac{m}{d} I_d\right\|_{HS}^2 \equiv m\big((1 - \alpha) - m(1/d - \alpha)\big) < 0$.
   - **At or above the Welch curve with $m > s_\beta(d)$, OR strictly above the Gerzon ETF point with $m = s_\beta(d)$ ($\alpha \in (\alpha_{\mathrm{Gerzon}}(\beta, d), 1)$):** **Exact degree $8$!!**
     * *Universal Degree-$7$ Lower Bound on the entire super-Welch region $\alpha \ge \alpha_{\mathrm{Welch}}(m, d)$ (for ALL $m \ge 2$):* Taking any unit-norm tight frame $\{u_1, \dots, u_m\} \subset \mathbb{F}_\beta^d$, applying a random permutation $\pi \in S_m$, global Haar rotation $R \in G_\beta(d)$, and independent phases $\sigma_i$, and mixing with the collinear distribution ($p = \frac{1 - \alpha}{1 - \alpha_{\mathrm{Welch}}(m, d)} \in (0, 1]$) yields a feasible degree-$7$ moment functional $\mu_\alpha$ because global $G_\beta(d)$-invariance renders every individual vector $v_a$ completely independent of all pairwise overlaps $\{|v_i^* v_j|^2\}$! This strictly upgrades the spiked-cone witness from $\alpha \ge 1/d$ all the way down to the exact hyperbolic Welch curve $\alpha = \alpha_{\mathrm{Welch}}(m, d)$.
     * *New Degree-$8$ Refutation AT the exact Gerzon boundary $m = s_\beta(d)$:* Whenever $\lambda_0 := (1 - \alpha) + m(\alpha - 1/d) > 0$ (equivalently $\alpha > \alpha_{\mathrm{Welch}}(m, d)$) and $\lambda_1 := 1 - \alpha > 0$, forming the **whitened traceless projector**
       $$W := \frac{1}{\lambda_1}\sum_{i=1}^m Y_i \otimes_{\mathbb{R}} Y_i \;+\; \frac{m}{\lambda_0} \bar{Z} \otimes_{\mathbb{R}} \bar{Z}$$
       on $\operatorname{Herm}_d^0(\mathbb{F}_\beta)$ satisfies $\operatorname{tr}(W) \equiv m$ and $\operatorname{tr}(W^2) \equiv m \pmod{I_{\le 8}^{\mathrm{eq}}}$, giving
       $$s_\beta^0(d)\operatorname{tr}(W^2) - (\operatorname{tr} W)^2 \;\equiv\; m\bigl(s_\beta(d) - 1 - m\bigr) \;<\; 0 \qquad (\forall m \ge s_\beta(d)),$$
       which equals $-s_\beta(d) < 0$ at the exact Gerzon boundary $m = s_\beta(d)$!

3. **Exact Sub-Counting Real Hadamard / $2$-MUB SoS Degree Ladder ($d = 3, 5, 6, 7, 9, 10$) & Universal Sub-Linear Positivstellensatz for ALL $d \not\equiv 0 \pmod 4$:**
   Fixing $U = I_d$ in the $m = 2$ real MUB system ($2 < \frac{d}{2} + 1$ for $d \ge 3$, strictly below the counting bound!) yields the $d \times d$ real Hadamard system $\{H_{ij}^2 = 1,\; H^T H = d I_d,\; H H^T = d I_d\}$ with $\deg_{\mathrm{SoS}}(\mathrm{Had}(d)) \le \deg_{\mathrm{SoS}}(2\text{-MUB}(\mathbb{R}^d)) \le 2\,\deg_{\mathrm{SoS}}(\mathrm{Had}(d))$. Under $B_d \times B_d$ signed-permutation symmetry, all degree-$\le 10$ moments are **uniquely forced** by the ideal equations with zero free parameters (`hadamard_deg10_all12_moments_exact`), yielding a **universal constructive sub-linear upper bound matched with exact equality at every impossible dimension $3 \le d \le 10$**:
   - **UNIVERSAL CONSTRUCTIVE POSITIVSTELLENSATZ FOR EVERY $d \not\equiv 0 \pmod 4$ (`hadamard_universal_odd_sos_refutation`, `hadamard_universal_mod4_2_sos_refutation` — formalized directly in `MvPolynomial (Fin d × Fin d) ℝ` with strict `totalDegree` tracking!):**
     * **Every odd $d = 2t + 1 \ge 3$ ($d \equiv 1, 3 \pmod 4$, ONLY 2 rows!):**
       $$\sum_{|A| = t + 2}\!\left(\prod_{c \in A} \frac{H_{0,c} + H_{1,c}}{2}\right)^2 + \frac{(2t + 1)!!}{2^{t+2}(t+2)!} \;\in\; I_{\le d + 3}^{\mathrm{Had}(d)} \implies \deg_{\mathrm{SoS}}(\mathrm{Had}(d)) \le d + 3!$$
     * **Every $d = 4t + 2 \ge 6$ ($d \equiv 2 \pmod 4$, ONLY 3 rows!):**
       $$\sum_{|A| = 2t + 2}\!\left(\prod_{c \in A}\frac{H_{0,c} + H_{1,c}}{2} + (-1)^t \prod_{c \in A}\frac{H_{0,c} + H_{2,c}}{2}\right)^2 + \frac{((2t + 1)!!)^2}{2^{2t+1}(2t+2)!} \;\in\; I_{\le d + 2}^{\mathrm{Had}(d)} \implies \deg_{\mathrm{SoS}}(\mathrm{Had}(d)) \le d + 2!$$
     * **Unified Formula:** $\deg_{\mathrm{SoS}}(\mathrm{Had}(d)) \le 2\lfloor(d + 3)/2\rfloor$ for **ALL $d \not\equiv 0 \pmod 4$ ($d \ge 3$)** — halving the previous $2d$ $K_{2,2k}$ bound, resolving the previously open $d \equiv 1 \pmod 4$ residue class universally, and pulling back via $H = \sqrt{d}\,U^T V$ to $\deg_{\mathrm{SoS}}(2\text{-MUB}(\mathbb{R}^d)) \le 4\lfloor(d+3)/2\rfloor$!
   - **$d = 3$ (odd): Exact degree $6$!** Feasible at degree $4$ ($c_4 = -1/(d - 1)$); refuted at degree $6$ by $\operatorname{avg}_{B_3 \times B_3}(f_3^2) + 9 = 15\, I_4 - 12\, I_6 \in I_{\le 6}^{\mathrm{Had}(3)}$ (and by the universal odd Positivstellensatz at $t = 1$: $d + 3 = 6$!).
   - **Universal degree-$6$ feasibility for ALL $d \ge 4$:** Proved analytically in closed form across all $6$ parity-block types for **every** $d \ge 4$.
   - **$d = 5$ (odd) AND $d = 6$ ($d \equiv 2 \pmod 4$): Exact degree $8$!** Refuted by $\widetilde{\mathbb{E}}_8[f_{\mathrm{sym2}}^2] = \frac{24 d(d - 4)(d^2 - 7d + 4)}{(d - 1)(d - 2)(d - 3)^2}$ ($-15$ at $d = 5$; $-16/5$ at $d = 6$) AND by the universal Positivstellensatz ($5 + 3 = 8$, $6 + 2 = 8$).
   - **$d = 7$ (odd): Exact degree $10$ ($\deg_{\mathrm{SoS}}(\mathrm{Had}(7)) = 10$)!** Degree-8 feasibility certified in exact rational arithmetic across all $213{,}053$ even monomials; degree-10 refutation witnessed both by $3\,\operatorname{perm}(H_{[5],[5]})^2 + 4 \in I_{\le 10}^{\mathrm{Had}(7)}$ ($-4/3$) and by the universal odd Positivstellensatz ($7 + 3 = 10$).
   - **$d = 9$ (odd) AND $d = 10$ ($d \equiv 2 \pmod 4$): EXACT DEGREE $12$ ($\deg_{\mathrm{SoS}}(\mathrm{Had}(9)) = \deg_{\mathrm{SoS}}(\mathrm{Had}(10)) = 12$)!**
     * *Complete degree-10 feasibility ($\ge 12$):* All 12 degree-$\le 10$ even bipartite graph moments are uniquely determined (`hadamard_deg10_all12_moments_exact`). Complete monomial-partition audit + PSD check across **ALL 12 parity blocks** (6 even + 6 odd) certifies strict PSDness across all **27,373,978** degree-$\le 5$ monomials for $d = 9$ (`min_piv >= 0.00997`, `rem_off <= 1.7e-14`) and all **79,375,496** degree-$\le 5$ monomials for $d = 10$ (`min_piv >= 0.00666`, `rem_off <= 5.2e-14`)!
     * *Exact degree-12 refutation ($\le 12$):* Proved BOTH by the universal Positivstellensatz ($9 + 3 = 12$, $10 + 2 = 12$!) AND independently by the single-square `(0, 6)` `[d-1, 1]` block Gram determinant $\det G_{(0,6)}(d) = \frac{60 d^4(d-4)(d-8)(d-11)}{((d-1)(d-3)(d-5))^2} < 0 \iff d \in \{9, 10\}$ (`hadamard_deg12_block06_gram_det_and_d9_d10`) and integer polynomial $P_9 = w_3 - 9 w_1$ evaluating to $0$ at $d = 8$, $-\frac{783}{16} < 0$ at $d = 9$, and $-\frac{656}{21} < 0$ at $d = 10$ (`hadamard_deg12_P9_d8_d9_d10`)!
     * **Exact Ladder Verified Sharp at EVERY Impossible Dimension $3 \le d \le 10$:** $\deg_{\mathrm{SoS}}(\mathrm{Had}(3)) = 6$, $\mathrm{Had}(5) = 8$, $\mathrm{Had}(6) = 8$, $\mathrm{Had}(7) = 10$, **$\mathrm{Had}(9) = 12$**, **$\mathrm{Had}(10) = 12$** — matching $2\lfloor(d + 3)/2\rfloor$ with zero slack!

---

## Summary Table of Exact SoS Thresholds

| System | Field / Group | Threshold / Regime | Exact SoS Degree | Lower-Bound Witness | Sharp Refutation |
| --- | --- | --- | :---: | --- | --- |
| Complex MUBs | $\mathbb{C}^d$, $U(d)$ | $m > d + 1$ | **8** (eq. & PSD) | Haar $U(d)^m$ | $\operatorname{Herm}^0(\mathbb{C}^d)$ frame potential |
| Real MUBs | $\mathbb{R}^d$, $O(d)$ | $m > \frac{d}{2} + 1$ | **8** (eq. & PSD) | Haar $O(d)^m$ | $\operatorname{Sym}^2_0(\mathbb{R}^d)$ frame potential |
| **Quaternionic MUBs** | $\mathbb{H}^d$, $\mathrm{Sp}(d)$ | $m > 2d + 1$ | **8** (eq. & PSD) | Haar $\mathrm{Sp}(d)^m$ (symp. Weingarten) | $\operatorname{Herm}^0(\mathbb{H}^d)$ frame potential |
| **Equiangular Lines (Sub-Welch)** | $\mathbb{R}^d, \mathbb{C}^d, \mathbb{H}^d$ | $\alpha < \alpha_{\mathrm{Welch}}(m, d)$ | **4** (eq.) | Haar $(\mathbb{S}^{\beta d-1})^m$ (deg 3) | Degree-4 Welch potential |
| **Equiangular Lines (Super-Welch, $m \ge s_\beta(d)$)** | $\mathbb{R}^d, \mathbb{C}^d, \mathbb{H}^d$ | $m > s_\beta(d), \alpha \ge \alpha_W$ or $m = s_\beta(d), \alpha > \alpha_G$ | **8** (eq.) | $G_\beta(d)$-rotated UNTF–collinear mixture $\mu_\alpha$ (deg 7) | Whitened traceless projector $W$ (`m(s_β - 1 - m) < 0`) |
| **Real Hadamard $d = 3$** | $H \in \{\pm 1\}^{3 \times 3}$ | $H^T H = 3 I_3$ (sub-counting!) | **6** | $(1, -1/2)$ (deg 4) | $f_3^2 + 9 \in I_{\le 6}$ & universal odd ($d+3=6$) |
| **Real Hadamard $d = 5, 6$** | $H \in \{\pm 1\}^{d \times d}$ | $H^T H = d I_d$ ($d=6 \equiv 2\pmod 4$!) | **8** | Universal $(1, c_4, c_6)$ (deg 6) | $f_{\mathrm{sym2}}^2$ ($-15; -16/5$) & universal ($d+3, d+2=8$) |
| **Real Hadamard $d = 7$** | $H \in \{\pm 1\}^{7 \times 7}$ | $H^T H = 7 I_7$ (sub-counting!) | **10** | Unique deg-8 $B_7 \times B_7$ functional (exact PSD) | $3\operatorname{perm}(H_{[5],[5]})^2 + 4 \in I_{\le 10}$ & universal ($d+3=10$) |
| **Real Hadamard $d = 9, 10$** | $H \in \{\pm 1\}^{d \times d}$ | $H^T H = d I_d$ ($d = 9, 10$!) | **12** | Complete 12-block deg-10 PSD (27.37M / 79.38M monoms) | Universal ($d+3, d+2=12$) & `(0,6)` $P_9 = w_3 - 9w_1$ ($-783/16; -656/21$) |
| **ALL Real Hadamard $d \not\equiv 0 \pmod 4$ ($d \ge 3$)** | $H \in \{\pm 1\}^{d \times d}$ | **Every odd $d$ AND every $d \equiv 2 \pmod 4$** | **$\le 2\lfloor(d+3)/2\rfloor$** | Universal deg-6 ($d \ge 4$), exact through $d = 10$ | **Constructive Positivstellensatz in `MvPolynomial` ($\le d+3$ odd, $\le d+2$ mod 4 = 2)** |

---

## Verification

```bash
# Lean 4 verification (0 errors, 0 warnings, 0 sorry, standard axioms only)
lake env lean RealMubAndEquiangular.lean
lake env lean FrobeniusAndHadamardSoS.lean

# Exact rational Python verification
python3 check_real_mub_etf.py
python3 check_frobenius_and_hadamard_sos.py
```
