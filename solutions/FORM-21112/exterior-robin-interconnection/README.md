# Complete Resolution of the Exterior Robin Potential-Theory Problem and Non-Semigroup Interconnection Theorems of Butzer & Stens (2019) (`FORM-21112`)

## Problem Statement

In *The Third Boundary Value Problem of Potential Theory for the Exterior Ball and the Approximation behaviour of the solution; a Novel Open Problem* (`arXiv:1901.04450v1`, 2019), P. L. Butzer and R. L. Stens established six-way equivalence theorems (Theorems 1.1 and 2.1, Parts (a) and (b)) connecting the boundary approximation order as $r \to 1+$, resolvent approximation as $\lambda \to \infty$, ergodic Cesàro behavior of the inverse semigroup as $r \to \infty$, inverse-resolvent decay as $\lambda \to 0+$, Peetre $K$-functional decay as $t \to 0+$, and saturation / Favard class characterizations for the exterior Dirichlet and Neumann problems on the unit sphere $S \subset \mathbb{R}^3$.

In **Section 3** (pp. 7–8), they formulated the **exterior Robin (third boundary value) problem**: given $h \in L^2(S)$ and real parameters $\alpha, \beta$ satisfying the non-resonance condition $\alpha - \beta(k + 1) \neq 0$ for all $k \in \mathbb{N}$, the unique exterior harmonic solution is
$$w(\phi, \theta, r) = \sum_{k=0}^\infty \sum_{m=-k}^k \frac{r^{-(k+1)}}{\alpha - \beta(k + 1)} \widehat{h}(m, k) Y_k^m(\phi, \theta) \qquad (r > 1),$$
inducing the boundary-approximation operator family (Eq. (8), with $r = e^t$, $t > 0$):
$$U_{\alpha,\beta}(t) h := \left(\alpha w + \beta \frac{\partial w}{\partial r}\right)\bigg|_{r = e^t} = \sum_{k=0}^\infty \frac{\alpha e^{-(k+1)t} - \beta(k + 1) e^{-(k+2)t}}{\alpha - \beta(k + 1)} \sum_{m=-k}^k \widehat{h}(m, k) Y_k^m.$$

Because $\{U_{\alpha,\beta}(t)\}_{t > 0}$ is **not** a $C_0$-semigroup unless $\alpha = 0$ or $\beta = 0$, standard semigroup methods break down. Butzer & Stens posed two explicit open problems in Section 3:
1. **Exterior Robin Approximation & Ergodic Equivalence (pp. 7–8):** Identify a replacement infinitesimal generator $A$ for $U_{\alpha,\beta}(t)$ and establish the full six-way equivalence counterpart of Theorems 1.1(a) / 2.1(a) (both saturation $o$ and non-optimal $O$ orders for $\gamma \in (0, 1]$) together with sharpness / non-saturation witnesses corresponding to Theorems 1.1(b) / 2.1(b).
2. **Non-Semigroup Interconnection Theorem (Eq. (9), p. 8):** Determine whether a counterpart of the resolvent interconnection formula
   $$\lambda R(\lambda; A^{-1}) f = f - \lambda^{-1} R(\lambda^{-1}; A) f \qquad (9)$$
   holds when $A$ is **not** the infinitesimal generator of a semigroup of operators, and in the non-injective case when $A^{-1}$ is replaced by the Butzer–Westphal–Koliha generalized $a$-Drazin inverse $A^{ad}$.

*(Remark on a typographical slip in the source preprint: in Theorems 1.1(a)(iv) and 2.1(a)(iv), the preprint writes $O(\lambda^{-\alpha})$ as $\lambda \to 0+$ beneath $o(\lambda)$, whereas $\lambda R(\lambda; A^{-1}) h = \sum \frac{\lambda \mu_k}{\lambda \mu_k + 1} \widehat{h}(m,k) Y_k^m$ decays as $O(\lambda^{+\alpha})$ as $\lambda \to 0+$, matching Eq. (9) and Theorem 1.1(b)(iii).)*

We resolve both open problems and formalize every theorem in Lean 4.36 with complete kernel-checked proofs and standard axioms only (`ExteriorRobinInterconnection.lean`).

---

## Proof Method

All spectral results are proved in Mathlib's complex Hilbert space `L2Sphere := lp (fun _ : SphHarmIdx => ℂ) 2` indexed by $\mathcal{I} = \{(k, m) \in \mathbb{N} \times \mathbb{Z} : |m| \le k\}$ (Parseval-isomorphic to $L^2(S)$), using literal `intervalIntegral` for the ergodic Cesàro mean, literal `sInf` for the Peetre $K$-functional, and Mathlib's `Asymptotics.IsBigO` / `Asymptotics.IsLittleO`. All operator-theoretic interconnection theorems are proved for completely general unbounded linear operators `UnboundedOp 𝕜 X` on arbitrary vector and normed spaces.

### 1. Exact Semigroup Failure Identity (`robinMult_semigroup_defect`, `robinOp_semigroup_iff`)
On each spherical harmonic degree $k \in \mathbb{N}$, the Robin multiplier $m_k(t) = \frac{\alpha e^{-(k+1)t} - \beta(k+1) e^{-(k+2)t}}{\alpha - \beta(k+1)}$ satisfies the exact closed-form identity
$$m_k(t) m_k(s) - m_k(t + s) = \frac{\alpha \beta (k + 1)}{(\alpha - \beta(k + 1))^2} e^{-(k+1)(t+s)} (1 - e^{-t})(1 - e^{-s}).$$
Hence $U_{\alpha,\beta}(t) U_{\alpha,\beta}(s) = U_{\alpha,\beta}(t + s)$ for all $t, s > 0$ **if and only if** $\alpha = 0$ (Neumann) or $\beta = 0$ (Dirichlet).

### 2. Exact Replacement Generator & Spectral Dichotomy (`hasDerivAt_robinMult_zero`, `robinEigenval_mem_Icc_oppositeSign`, `robinEigenval_at_most_one_neg`, `robin_mult_equiv_oppositeSign`, `robin_mult_equiv_general`)
Differentiating $m_k(t)$ at $t = 0+$ yields $m_k'(0) = -\mu_k$ where
$$\mu_k(\alpha, \beta) := (k + 1)\frac{\alpha - \beta(k + 2)}{\alpha - \beta(k + 1)} \neq 0 \qquad (\forall k \in \mathbb{N}).$$
- **Opposite-sign regime ($\alpha \beta \le 0$, $(\alpha, \beta) \neq (0, 0)$):** Every mode satisfies $k + 1 \le \mu_k \le k + 2$, so the literal derivative operator $A_{\alpha,\beta} = U_{\alpha,\beta}'(0)$ generates a $C_0$-contraction semigroup and satisfies the universal bound
  $$\frac{1}{4}\min(1, \mu_k t) \le 1 - m_k(t) \le 2\min(1, \mu_k t) \qquad (\forall k \in \mathbb{N},\ \forall t > 0).$$
- **Same-sign non-resonant regime ($\alpha \beta > 0$, $\alpha/\beta \notin \{1, 2, \dots\}$):** At most **one** degree $k_0$ satisfies $\mu_{k_0} < 0$ (precisely when $\alpha/\beta \in (k_0 + 1, k_0 + 2)$), so $U_{\alpha,\beta}'(0)$ has a single positive eigenvalue and does not generate a contraction semigroup. Replacing $-\mu_k$ by $-|\mu_k|$ defines a positive-definite self-adjoint generator $A_{|\alpha,\beta|}$ sharing the exact Sobolev domain $D(A_{|\alpha,\beta|}) = D(A_{\mathrm{Dir}}) = D(A_{\mathrm{Neu}}) = H^1(S)$ (`inDomain_robinPosEigenval_iff_dirichlet`), and splitting at $K_0 = \lceil \max(\alpha/\beta, 0) \rceil + 1$ yields explicit $t_0, c, C > 0$ such that
  $$c \min(1, |\mu_k| t) \le |1 - m_k(t)| \le C \min(1, |\mu_k| t) \qquad (\forall k \in \mathbb{N},\ \forall t \in (0, t_0]).$$

### 3. Uniform Spectral Equivalences & Complete Six-Way Counterpart (`peetreK_equiv_minNorm`, `cesaro_ergodic_integral_eq`, `robin_six_way_bigO`, `robin_six_way_bigO_favard`, `robin_six_way_littleO_saturation`)
Defining the canonical spectral norm $M_\mu(t, h) := \bigl(\sum_{k,m} \min(1, \mu_k t)^2 |\widehat{h}(m, k)|^2\bigr)^{1/2}$, we prove three elementary scalar equivalences ($\frac{1}{2}\min(1, u) \le 1 - e^{-u}, \frac{u}{1+u}, u(1 - e^{-1/u}) \le \min(1, u)$), the exact integral identity $(\log r)^{-1} \int_1^r \rho^{-1/\mu - 1}\,d\rho = (\mu / \log r)(1 - e^{-\log r / \mu})$, and the exact Peetre $K$-functional bounds $M_\mu(t, h) \le K(t, h; L^2(S), D(A)) \le \sqrt{2}\,M_\mu(t, h)$ (lower bound via modewise triangle inequality in $\ell^2$, upper bound via spectral cutoff at $\mu_k t \le 1$). Pulling back through the filter equivalences $r = e^t \to 1+$, $\lambda = t^{-1} \to \infty$, $r = e^{t^{-1}} \to \infty$, and $\lambda = t \to 0+$ yields all six equivalences for both $O(\cdot^\gamma)$ (with Favard class $D(A) = H^1(S)$ at $\gamma = 1$) and saturation $o(\cdot)$ (with trivial saturation class $\{0\}$).

### 4. Sharpness / Non-Saturation Witnesses (`robin_sharpness_witnesses`)
For $\gamma = 1$, the single fundamental harmonic $h_1 = Y_0^0$ satisfies $= O(\cdot^1)$ and $\neq o(\cdot^1)$ for all five quantities `(i)–(v)`. For every $\gamma \in (0, 1)$, the explicit dyadic lacunary series
$$h_\gamma := \sum_{j=0}^\infty 2^{-j\gamma} Y_{2^j}^0 \in L^2(S)$$
achieves $M_\mu(t, h_\gamma) = \Theta(t^\gamma)$ as $t \to 0+$ (splitting the sum at $J = \lfloor \log_2(1/t) \rfloor$ for the upper bound via two geometric series and keeping mode $j = J$ for the lower bound), simultaneously witnessing $= O(\cdot^\gamma)$ and $\neq o(\cdot^\gamma)$ across `(i)–(v)`.

### 5. General Non-Semigroup Interconnection Theorems (`interconnection_injective_iff`, `interconnection_injective_bounded_iff`, `interconnection_aDrazin_of_A`, `interconnection_aDrazin_bounded_iff`, `interconnection_generalDrazin_iff`, `nonSemigroup_interconnection_witness`)
Let $A : D(A) \subseteq X \to X$ be **any** linear operator on a vector space $X$ over a field $\mathbb{K}$ (no semigroup, closedness, or boundedness hypothesis), and let $\lambda \in \mathbb{K} \setminus \{0\}$:
- **Injective case ($A^{-1}$):** $\lambda \in \rho(A^{-1}) \iff \lambda^{-1} \in \rho(A)$, with exact identity
  $$\lambda R(\lambda; A^{-1}) f = f - \lambda^{-1} R(\lambda^{-1}; A) f \qquad (\forall f \in X),$$
  and in any normed space $\lambda \in \rho_{\mathrm{bdd}}(A^{-1}) \iff \lambda^{-1} \in \rho_{\mathrm{bdd}}(A)$.
- **Butzer–Westphal–Koliha $a$-Drazin inverse ($A^{ad}$, ascent $k = 1$):** For any projection $P$ onto $\ker(A)$ with $P A = 0$ on $D(A)$, $\lambda \in \rho(A^{ad}) \iff \lambda^{-1} \in \rho(A)$ with exact modified identity
  $$\lambda R(\lambda; A^{ad}) f = f + P f - \lambda^{-1} R(\lambda^{-1}; A) f \qquad (\forall f \in X),$$
  implying $\lambda \in \rho_{\mathrm{bdd}}(A^{ad}) \iff \lambda^{-1} \in \rho_{\mathrm{bdd}}(A)$ whenever $P$ is bounded, and the exact ergodic-rate norm equality $\|\lambda R(\lambda; A^{ad}) f - P f\| = \|\lambda^{-1} R(\lambda^{-1}; A) f - f\|$.
- **General ascent-$k$ Drazin splitting ($k \ge 1$):** Whenever $P$ commutes with $A$, $A|_{P(X)}$ is nilpotent of index $k$, and $A|_{\ker P}$ is injective, $\lambda \in \rho(A^D) \iff \lambda^{-1} \in \rho(A)$ and
  $$\lambda R(\lambda; A^D) f = f + P f - \lambda^{-1} R(\lambda^{-1}; A) f + \sum_{j=1}^{k-1} \lambda^j (A P)^j P f.$$
- **Explicit non-semigroup witness:** The positive-spectrum operator $A_{\mathrm{pos}} h = \sum (k + 1) \widehat{h}(m, k) Y_k^m$ on `L2Sphere` has every positive integer $n + 1$ in its point spectrum (hence violates the Hille–Yosida condition on every right half-line $(\omega, \infty)$ and generates no $C_0$-semigroup), yet satisfies Eq. (9) verbatim for every $\lambda < 0$.

---

## Limitations and Scope

- **Scope resolved in this submission:** Both explicit open problems in Section 3 of Butzer & Stens (2019) are resolved and machine-checked in Lean 4.36: the semigroup-failure characterization (`robinOp_semigroup_iff`), the replacement generator and complete six-way equivalence Part (a) (`robin_six_way_bigO`, `robin_six_way_bigO_favard`, `robin_six_way_littleO_saturation`), the sharp non-saturation witnesses Part (b) (`robin_sharpness_witnesses`), and the general non-semigroup resolvent Interconnection Theorem (Eq. (9)) for injective operators, Butzer–Westphal–Koliha $a$-Drazin inverses, and general ascent-$k$ Drazin inverses (`interconnection_injective_iff`, `interconnection_aDrazin_bounded_iff`, `interconnection_generalDrazin_iff`, `nonSemigroup_interconnection_witness`).
- **Parseval Hilbert-space representation:** Consistent with Eqs. (4), (5), and (8) of Butzer & Stens (2019), $L^2(S)$ is formalized directly via the unitary Parseval spherical-harmonic sequence space $\ell^2(\{(k, m) \in \mathbb{N} \times \mathbb{Z} : |m| \le k\}, \mathbb{C})$; the classical completeness of spherical harmonics on $S^2 \subset \mathbb{R}^3$ is taken as background and is not re-proved from scratch.
- **Excluded resonant parameter values:** Parameters with $\alpha = \beta(k + 1)$ for some $k \in \mathbb{N}$ cause the denominator in Eq. (8) to vanish (so the exterior Robin problem itself loses well-posedness) and are explicitly excluded by Butzer & Stens (p. 7).
- **Non-splitting non-injective operators:** Our generalized Drazin interconnection theorem assumes a commuting Drazin splitting projection $P$ (which covers every Butzer–Westphal–Koliha $a$-Drazin inverse on $X = N(A) \oplus \overline{R(A)}$); operators with non-complemented kernel or infinite ascent do not possess such a global splitting and fall under alternative frameworks (such as Shaw's $A$-ergodic nets or Hille pseudoresolvents) outside the scope of this work.

---

## Verification and Reproduction

- **Lean 4.36 formal proof:** [`ExteriorRobinInterconnection.lean`](ExteriorRobinInterconnection.lean) — complete kernel-checked proof of all six theorems using standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) only.
- **Python verification script:** [`check.py`](check.py) — exact `fractions.Fraction` verification of the injective, $a$-Drazin ($k = 1$), and ascent-$2$ Drazin interconnection matrix identities, plus numerical verification of the semigroup defect, Robin eigenvalue bounds, scalar equivalences, Cesàro integral formula, and dyadic witness scaling.

To reproduce all verification checks:

```bash
python3 solutions/FORM-21112/exterior-robin-interconnection/check.py
python3 tools/lean_check.py --require-compile --require-kernel-recheck solutions/FORM-21112/exterior-robin-interconnection/ExteriorRobinInterconnection.lean
```

---

## References

1. P. L. Butzer and R. L. Stens, *The Third Boundary Value Problem of Potential Theory for the Exterior Ball and the Approximation behaviour of the solution; a Novel Open Problem*, preprint [`arXiv:1901.04450v1`](https://arxiv.org/abs/1901.04450) (2019).
2. P. L. Butzer and U. Westphal, *The mean ergodic theorem and saturation*, Indiana University Mathematics Journal **20** (1970/1971), 1163–1174.
3. P. L. Butzer and J. J. Koliha, *The $a$-Drazin inverse and ergodic behaviour of semigroups and cosine operator functions*, Journal of Operator Theory **62** (2009), 297–326.
4. P. L. Butzer and H. Berens, *Semi-Groups of Operators and Approximation*, Grundlehren der mathematischen Wissenschaften **145**, Springer-Verlag, Berlin, 1967.
5. P. L. Butzer and A. Gessinger, *The approximate behaviour of certain semi-groups of operators in connection with ergodic theorems*, Functional Analysis and Approximation Theory (1995/1997).
