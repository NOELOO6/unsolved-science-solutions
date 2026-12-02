# Complete Resolution of the Two Open Problems of Afzal et al. (2024) on Center-Radius Total Order and Moore vs. Hukuhara Interval Metrics (`FORM-20144`)

## Problem Statement

In W. Afzal, A. A. H. Ahmadini, E. S. A. Alanazi, and M. Abbas, *"Weighted Fejér, Hermite–Hadamard, and Trapezium-Type Inequalities for $(h_1, h_2)$–Godunova–Levin Preinvex Function with Applications and Two Open Problems"*, *Mathematics* **12**(3) (2024), 382 (`DOI:10.3390/math12030382`), Section 5 (*Discussion and Conclusions*, p. 26) poses two open problems:

1. **Open Problem 1 (Bhunia–Samanta Center-Radius Total Order for Theorem 8 / referenced as "Theorem 11"):** Theorem 8 (Eq. 24; referred to in Section 5 by its pre-renumbering label "Theorem 11"), the weighted trapezoidal-type inequality for functions whose derivative absolute value $|Y'|$ is $(h_1, h_2)$–Godunova–Levin convex, fails to lift to interval-valued functions under the Kulisch–Miranker inclusion order $\subseteq_{\mathrm{KC}}$. The authors ask to lift it to interval-valued functions using Bhunia–Samanta's center-radius (`cr`) total order relation $\le_{\mathrm{cr}}$.
2. **Open Problem 2 (Comparative Study of Moore vs. Hukuhara Interval Metrics):** The paper uses the Moore (Hausdorff–Pompeiu) metric $d_M(A, B) = \max(|\underline{a}-\underline{b}|, |\overline{a}-\overline{b}|)$ in interval space. The authors ask to replace it by the Hukuhara / generalized Hukuhara (`gH`) interval metric of Stefanini (2010, Ref. [54]) and determine quantitatively which metric gives closer endpoint distances between intervals.

We resolve both open problems completely and formally in Lean 4 (`IntervalOrderMetricComparison.lean`) alongside an independent stdlib-only exact rational (`Fraction`) Python verifier (`check.py`).

## Method and Main Results

### 1. Order Structures on `CompactInterval` (`Section 1`)
Representing each compact interval $A = [\underline{a}, \overline{a}]$ ($\underline{a} \le \overline{a}$) by its center $a_c = \frac{\underline{a}+\overline{a}}{2}$ and radius $a_r = \frac{\overline{a}-\underline{a}}{2} \ge 0$:
- We prove that Kulisch–Miranker inclusion `IncLe` is a partial order that is **not total** (`incLe_not_total`, witness $[0,1]$ vs $[2,3]$).
- We prove that Bhunia–Samanta's center-radius order $A \le_{\mathrm{cr}} B \iff (a_c < b_c) \lor (a_c = b_c \land a_r \le b_r)$ is a **`LinearOrder`** on `CompactInterval`, compatible with Minkowski addition (`crLe_add`) and nonnegative scalar multiplication (`crLe_scaleNonneg`), refining set inclusion on concentric intervals (`crLe_iff_incLe_of_center_eq`) and the standard order on point intervals (`crLe_point_iff`).

### 2. Resolution of Open Problem 1 (`Section 2`)
- **First-Principles Proof of Theorem 8 (Eq. 24):** Using two 1D integrations by parts via the symmetric weight antiderivative $P(x) = \int_a^x V(t)\,dt - \frac{1}{2}\int_a^b V(t)\,dt$ (`weighted_trapezoid_ibp`), we prove Afzal et al.'s scalar weighted trapezoidal inequality (`theorem8_scalar_weighted_trapezoid`) for arbitrary continuous symmetric nonnegative weights $V$ and $(h_1, h_2)$–Godunova–Levin weights $w(y) = 1 / H(y, 1-y)$.
- **Bhunia–Samanta `cr`-Order Interval Lifting (`cr_order_weighted_trapezoid_theorem`):** For every $C^1$ interval-valued function $Y : [a, b] \to \mathbb{R}_I$ whose center and radius derivatives $|Y_c'|, |Y_r'|$ are $(h_1, h_2)$–Godunova–Levin convex on $[a, b]$, setting $T(Y) = \frac{Y(a)+Y(b)}{2}\int_a^b V$, $I(Y) = \int_a^b Y(\beta)V(\beta)\,d\beta$, and $B_{\mathrm{cr}} = \operatorname{ofCenterRadius}(K_c, K_r)$ (where $K_c, K_r$ are the Theorem 8 bounds for $Y_c', Y_r'$), we prove both two-sided total-order bounds:
  $$I(Y) \le_{\mathrm{cr}} T(Y) + B_{\mathrm{cr}} \qquad \text{and} \qquad T(Y) \le_{\mathrm{cr}} I(Y) + B_{\mathrm{cr}},$$
  together with $|T_c - I_c| \le K_c$ and $|T_r - I_r| \le K_r$.
- **Exact Failure of Inclusion Order & Necessity of Radius Bounds:** On $Y(t) = [t^2, 2+t^2]$ with $V(t) = 1$ on $[0, 1]$, $T(Y) = [\frac{1}{2}, \frac{5}{2}]$ and $I(Y) = [\frac{1}{3}, \frac{7}{3}]$ are incomparable under inclusion (`inclusion_order_fails_theorem8`) while satisfying $I(Y) \le_{\mathrm{cr}} T(Y)$ and $T(Y) \le_{\mathrm{cr}} I(Y) + [\frac{1}{4}, \frac{1}{4}]$. Conversely, `center_bound_alone_insufficient_for_cr` proves that bounding only the center error fails to yield $\le_{\mathrm{cr}}$ at center equality ($[0,4]$ vs $[1,3]$).

### 3. Resolution of Open Problem 2 (`Section 3`)
- **Classical vs. Generalized Hukuhara Difference:** We prove `hasHukuharaDiff_iff` ($A \ominus_H B$ exists $\iff B.\mathrm{radius} \le A.\mathrm{radius}$) and Stefanini's universal existence specification `gHDiff_spec` ($C = A \ominus_{gH} B \implies A = B + C \lor B = A + (-C)$).
- **Triple Identity Theorem (`moore_eq_gHSup_eq_crL1`):** For **all** compact intervals $A, B \in \mathbb{R}_I$,
  $$d_M(A, B) = \|A \ominus_{gH} B\|_\infty = |a_c - b_c| + |a_r - b_r|.$$
  Thus, if "Hukuhara interval metric" refers to Stefanini's standard supremum norm of the generalized Hukuhara difference, it is **identically equal** to the Moore metric everywhere—neither gives closer distances than the other.
- **Exact Sharp Metric Equivalence Hierarchy (`metric_hierarchy`, `metric_constants_sharp`, `bertoluzza_integral_identity`):** Comparing against all standard interval metrics (average-endpoint $d_{\mathrm{end,avg}}$, endpoint-$L^1$ $d_{\mathrm{end},1}$, endpoint-$L^2$ $d_{\mathrm{end},2}$, and the $L^2$-integral / Bertoluzza $gH$-metric $d_{\mathrm{Bert}}(A, B) = \sqrt{(a_c-b_c)^2 + \frac{1}{3}(a_r-b_r)^2}$):
  - $\frac{1}{2}\,d_M \le d_{\mathrm{Bert}} \le d_M$, with **both constants $\frac{1}{2}$ and $1$ sharp** (attained at $[-2,4]$ vs $[0,0]$ and $[1,2]$ vs $[0,1]$) and exact strict-precision criterion $d_{\mathrm{Bert}}(A, B) < d_M(A, B) \iff A.\mathrm{radius} \neq B.\mathrm{radius}$;
  - $\frac{1}{2}\,d_M \le d_{\mathrm{end,avg}} \le d_M$, strict iff $|\underline{a}-\underline{b}| \neq |\overline{a}-\overline{b}|$;
  - $d_M \le d_{\mathrm{end},2} \le \sqrt{2}\,d_M$ and $d_M \le d_{\mathrm{end},1} \le 2\,d_M$ (all constants sharp).
- **Concrete Trapezoidal Metric Benchmark (`trapezoid_metric_benchmark`):** On $Y(t) = [t^2, 3t^2]$, $V = 1$ on $[0, 1]$, $I(Y) \ominus_H T(Y)$ fails to exist, $T(Y) \ominus_{gH} I(Y) = [\frac{1}{6}, \frac{1}{2}]$, and
  $$d_{\mathrm{end,avg}} = \tfrac{1}{3} < d_{\mathrm{Bert}} = \sqrt{\tfrac{13}{108}} < d_M = d_{gH,\infty} = d_{\mathrm{cr},1} = \tfrac{1}{2} < d_{\mathrm{end},2} = \sqrt{\tfrac{10}{36}} < d_{\mathrm{end},1} = \tfrac{2}{3}.$$

## Limitations and Scope

- In Afzal et al. (2024), Section 5 refers to "Theorem 11", whereas the published article numbers its theorems 1–8; we identify Theorem 8 (Eq. 24, the sole scalar weighted trapezoidal theorem omitted from the Kulisch–Miranker interval lifting) as the intended target. Informal `cr`-order generalizations of related Godunova–Levin inequalities also appeared in subsequent 2024 literature; our contribution provides the first machine-checked Lean 4 formalization of both Open Problems 1 and 2 together with the sharp comparative hierarchy for Moore vs. Stefanini $gH$ and Bertoluzza metrics.
- Theorem 8 is formalized for continuous $(h_1, h_2)$–Godunova–Levin weights $w$ on $[0, 1]$ (covering classical convexity $w(y) = y$, Breckner $s$-convexity $w(y) = y^s$ for $s \ge 0$, and $P$-convexity $w(y) = 1$); improper integrable weights with endpoint singularities (such as $w(y) = y^{-s}$ for $s \in (0, 1)$) follow by standard monotone truncation to $[\varepsilon, 1-\varepsilon]$.

## Reproduction

```bash
# 1. Verify the Lean 4 proof (complete kernel-checked proof, standard axioms only):
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-20144/interval-order-metric-comparison/IntervalOrderMetricComparison.lean

# 2. Run the independent stdlib-only exact rational (Fraction) verifier:
python3 solutions/FORM-20144/interval-order-metric-comparison/check.py
```

## References

1. W. Afzal, A. A. H. Ahmadini, E. S. A. Alanazi, and M. Abbas, *"Weighted Fejér, Hermite–Hadamard, and Trapezium-Type Inequalities for $(h_1, h_2)$–Godunova–Levin Preinvex Function with Applications and Two Open Problems"*, *Mathematics* **12**(3) (2024), 382 (`DOI:10.3390/math12030382`).
2. L. Stefanini, *"A Generalization of Hukuhara Difference and Division for Interval and Fuzzy Arithmetic"*, *Fuzzy Sets and Systems* **161**(11) (2010), 1564–1584.
3. T. Saeed, W. Afzal, M. Abbas, S. Treanţă, and M. De la Sen, *"Some Novel Estimates of Hermite–Hadamard and Jensen Type Inequalities for $(h_1, h_2)$-Convex Functions Pertaining to Total Order Relation"*, *Mathematics* **10**(24) (2022), 4777.
4. A. K. Bhunia and S. S. Samanta, *"A study of interval metric and its application in multi-objective optimization with interval objectives"*, *Computers & Industrial Engineering* **74** (2014), 169–178.
5. C. Bertoluzza, N. Corral, and A. Salas, *"On a new class of distances between fuzzy numbers"*, *Mathware & Soft Computing* **2**(2) (1995), 71–84.
