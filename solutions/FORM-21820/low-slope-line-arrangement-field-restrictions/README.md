# Resolution of Question 6 of Urzúa (2022) on Line Arrangements with Logarithmic Chern Slope $\bar{c}_1^2 / \bar{c}_2 < 2$

## 1. Problem Statement and Background

In *"Some open questions about line arrangements in the projective plane"* (*Proyecciones Journal of Mathematics* **41**(2), 2022, pp. 517–536, `doi:10.22199/issn.0717-6279-5277`), G. Urzúa surveys open problems on projective line arrangements $\mathcal{A} = \{L_1, \dots, L_d\}$ in $\mathbb{P}^2_{\mathbb{k}}$ over an arbitrary field $\mathbb{k}$. Letting $t_m$ denote the number of $m$-points (points incident to exactly $m$ lines of $\mathcal{A}$), every arrangement obeys the combinatorial pair identity $\binom{d}{2} = \sum_{m \ge 2} \binom{m}{2} t_m$. For nontrivial, non-quasi-trivial arrangements ($t_d = t_{d-1} = 0$), the logarithmic Chern numbers (Urzúa 2022, Section 2, p. 526) are
$$\bar{c}_1^2(\mathcal{A}) = 9 - 5 d + \sum_{m \ge 2} (3m - 4) t_m, \qquad \bar{c}_2(\mathcal{A}) = 3 - 2 d + \sum_{m \ge 2} (m - 1) t_m,$$
which are positive integers satisfying $\frac{2d - 6}{d - 2} \le \frac{\bar{c}_1^2}{\bar{c}_2} \le 3$. While the high-slope region $\bar{c}_1^2 / \bar{c}_2 \ge 2$ exhibits well-known field-dependent upper bounds ($\le 5/2$ over $\mathbb{R}$, $\le 8/3$ over $\mathbb{C}$, $\le 3$ in characteristic $p > 0$), Urzúa posed the following open question about the low-slope range $\bar{c}_1^2 / \bar{c}_2 < 2$ (p. 527):

> **Question 6 (Urzúa 2022, p. 527):** *Is it possible to classify arrangements with $\bar{c}_1^2 / \bar{c}_2 < 2$? Do we have restrictions on the field $\mathbb{k}$ for the realization of line arrangements with $\bar{c}_1^2 / \bar{c}_2 < 2$?*

### Main Result

We answer **Question 6** in the strongest possible sense (both its field-restriction and classification parts), with full machine-checked proofs in Lean 4 (`LowSlopeLineArrangements.lean`):

1. **Exact Chern Excess Identity (`chern_excess_identity`):** For every finite line arrangement $\mathcal{A}$ of $d$ lines,
   $$\bar{c}_1^2(\mathcal{A}) - 2\bar{c}_2(\mathcal{A}) = 3 - d + \sum_{m \ge 3} (m - 2) t_m,$$
   so $\bar{c}_1^2(\mathcal{A}) / \bar{c}_2(\mathcal{A}) < 2 \iff \sum_{m \ge 3} (m - 2) t_m \le d - 4$ (when $\bar{c}_2(\mathcal{A}) > 0$).
2. **General Slope-Lowering Theorem (`slope_lowering_theorem`):** Over **any** infinite field $\mathbb{k}$, **every** finite line arrangement $\mathcal{B}$ of $d_0 \ge 2$ lines in $\mathbb{P}^2_{\mathbb{k}}$ embeds as a subarrangement of a nontrivial, non-quasi-trivial arrangement $\mathcal{A} \supseteq \mathcal{B}$ over $\mathbb{k}$ with the exact same $m$-point combinatorics for all $m \ge 3$, positive Chern numbers $\bar{c}_1^2(\mathcal{A}) > 0, \bar{c}_2(\mathcal{A}) > 0$, and **Chern slope $\bar{c}_1^2(\mathcal{A}) / \bar{c}_2(\mathcal{A}) < 2$**. Moreover, any realization of $\mathcal{A}$'s point-line incidence combinatorics over another field $\mathbb{k}'$ restricts directly to a realization of $\mathcal{B}$ over $\mathbb{k}'$.
   - Thus **yes**: *every* field-of-definition restriction of *any* projective line arrangement persists verbatim into the low-slope regime $\bar{c}_1^2 / \bar{c}_2 < 2$.
   - Likewise, any classification of line arrangements with $\bar{c}_1^2 / \bar{c}_2 < 2$ strictly subsumes the classification of all finite line arrangements in $\mathbb{P}^2_{\mathbb{k}}$ (which is Mnëv-universal).
3. **Four-Way Explicit Low-Slope Field Separation (`urzua_2022_question6_field_separation`):** We construct and verify four explicit low-slope arrangements separating characteristic $2$, characteristic $\ne 2$, $\mathbb{C}$ vs. $\mathbb{R}$, and $\mathbb{R}$ vs. $\mathbb{Q}$, all with $\bar{c}_1^2 / \bar{c}_2 < 2$.

---

## 2. Method and Proofs

### 2.1. Exact Chern Excess Identity and Veronese Slope-Lowering

Represent each line in $\mathbb{P}^2_{\mathbb{k}}$ by a nonzero homogeneous vector $\ell \in \mathbb{k}^3 \setminus \{0\}$ (`Vec3 K := K × K × K`), so two lines $\ell_i, \ell_j$ are distinct iff $\ell_i \times \ell_j \ne 0$, and three lines $\ell_i, \ell_j, \ell_k$ are concurrent iff $\det(\ell_i, \ell_j, \ell_k) = \ell_i \cdot (\ell_j \times \ell_k) = 0$. Each singular point corresponds canonically to its incidence class $C \subseteq \{0, \dots, d-1\}$ (`singClasses`), partitioning all unordered pairs (`pair_count_identity`). Subtracting $2\bar{c}_2$ from $\bar{c}_1^2$ cancels every double point ($m = 2$) identically:
$$(3m - 4) - 2(m - 1) = m - 2, \qquad \bar{c}_1^2 - 2\bar{c}_2 = 3 - d + \sum_{m \ge 3} (m - 2) t_m.$$

To lower the slope of any arrangement $\mathcal{B}$ of $d_0 \ge 2$ lines over an infinite field $\mathbb{k}$, we append lines along the Veronese curve $v(t) = (1, t, t^2)$:
- Every nonzero vector $p = (a, b, c) \in \mathbb{k}^3$ satisfies $p \cdot v(t) = a + b t + c t^2 = 0$ for at most $2$ values of $t \in \mathbb{k}$ (`veronese_orth_finite`), and $v(t)$ is proportional to any fixed nonzero line $\ell_i$ for at most $1$ value of $t$ (`veronese_prop_finite_of_ne_zero`).
- Because $\mathbb{k}$ is infinite, there exists $t \in \mathbb{k}$ avoiding all existing lines and all pairwise intersection points $\ell_i \times \ell_j$ (`extend_general_line`). Appending $v(t)$ adds $d$ new double points while leaving `highSingClasses` ($m \ge 3$) completely unchanged.
- Iterating $k = S_1 + S_2 + S_3 + 5$ times (where $S_1 = \sum_{m \ge 3}(m-2)t_m$, $S_2 = \sum_{m \ge 3}(m-1)(m-2)t_m$, $S_3 = \sum_{m \ge 3}(m-2)^2 t_m$) yields $d = d_0 + k$ lines with $t_d = t_{d-1} = 0$, $\bar{c}_1^2 = (d - 3)^2 - S_3 > 0$, $2\bar{c}_2 = (d - 2)(d - 3) - S_2 > 0$, and $\bar{c}_1^2 - 2\bar{c}_2 = 3 - d + S_1 < 0$ (`slope_lowering_theorem`).

### 2.2. Projective-Frame Obstructions and Four-Way Field Separation

Applying Cramer's projective coordinate map `frameMap e₀ e₁ e₂ v = (det3 v e₁ e₂, det3 e₀ v e₂, det3 e₀ e₁ v)` (which scales all $3 \times 3$ determinants by $(\det(e_0, e_1, e_2))^2 \ne 0$) and diagonal rescaling `diagMap s₀ s₁ s₂` normalizes any realization of a core subarrangement over an arbitrary field $\mathbb{k}$:

| Arrangement | Base Core + General Lines | $d$ | $(t_2, t_3, t_4)$ | $(\bar{c}_1^2, \bar{c}_2)$ | Slope $\bar{c}_1^2 / \bar{c}_2$ | Realized Over | Field Obstruction |
|---|---|---|---|---|---|---|---|
| `fano5Arr` | Fano $7_3$ + 5 lines | $12$ | $(45, 7, 0)$ | $(74, 38)$ | $37/19 \approx 1.947 < 2$ | $\mathbb{F}_{16}$ | Forces $(2:\mathbb{k}) = 0$ (impossible if $\operatorname{char}\mathbb{k} \ne 2$) |
| `nonfano3Arr` | Non-Fano $7$ + 3 lines | $10$ | $(27, 6, 0)$ | $(43, 22)$ | $43/22 \approx 1.955 < 2$ | $\mathbb{Q}$ | Forces $(2:\mathbb{k}) \ne 0$ (impossible if $\operatorname{char}\mathbb{k} = 2$) |
| `maclane4Arr` | MacLane $8_3$ + 4 lines | $12$ | $(42, 8, 0)$ | $(73, 37)$ | $73/37 \approx 1.973 < 2$ | $\mathbb{Q}(\omega) \hookrightarrow \mathbb{C}$ | Forces $\exists c \in \mathbb{k},\; c^2 + c + 1 = 0$ (impossible over $\mathbb{R}, \mathbb{Q}$) |
| `golden5Arr` | Golden $9$ + 5 lines | $14$ | $(61, 8, 1)$ | $(109, 55)$ | $109/55 \approx 1.982 < 2$ | $\mathbb{Q}(\phi) \hookrightarrow \mathbb{R}$ | Forces $\exists c \in \mathbb{k},\; c^2 - c - 1 = 0$ (impossible over $\mathbb{Q}$) |

Explicitly:
1. **Fano / Non-Fano core (`fano_core_det_iff`):** For any 7 distinct lines with $\{0,1,2\}$ non-concurrent and $\{0,1,3\}, \{0,2,4\}, \{1,2,5\}, \{0,5,6\}, \{1,4,6\}, \{2,3,6\}$ concurrent, projective normalization forces $\det(v_3, v_4, v_5) = -2 (v_{3,1} v_{4,3} v_{5,2})$ with $v_{3,1} v_{4,3} v_{5,2} \ne 0$, so $\{3,4,5\}$ is concurrent iff $(2 : \mathbb{k}) = 0$.
2. **MacLane $8_3$ core (`maclane_core_forces_root`):** Normalizing $(l_0, l_3, l_4)$ to the standard frame and rescaling $l_5 \propto (0,1,1), l_6 = (1,1,0), l_7 \propto (1,0,c)$ forces $l_1 \propto (1, 1, c+1)$ and $l_2 \propto (1, c+1, c)$; concurrency of $\{0,1,2\}$ then forces $c^2 + c + 1 = 0$, contradicting $(2c+1)^2 + 3 > 0$ in every ordered field (including $\mathbb{R}$ and $\mathbb{Q}$).
3. **Golden-Ratio 9-line core (`golden_core_forces_root`):** Normalizing $(l_0, l_3, l_4, l_5, l_6, l_7)$ identically and adding $l_8 \propto (1,1,1)$ via $\{4,6,8\}$ and $\{0,5,8\}$ forces $l_1 \propto (1, 1, c+1)$ and $l_2 \propto (c, c-1, c)$ via $\{2,3,8\}$ and $\{2,6,7\}$; concurrency of $\{0,1,2\}$ then forces $c^2 - c - 1 = 0$, contradicting $(2c - 1)^2 = 5$ in $\mathbb{Q}$ (`no_rat_golden_root`).

---

## 3. Limitations and Scope

- **Questions addressed vs. remaining questions in Urzúa (2022):** Urzúa (2022) lists eleven open questions (Questions 1–11). The present work resolves **Question 6** (field restrictions and classification complexity for line arrangements with $\bar{c}_1^2 / \bar{c}_2 < 2$). Questions 1–5 and 7–11 (simplicial arrangements over $\mathbb{Q}$, topological proof of Hirzebruch–Sakai, triple-point uniqueness of dual Hesse, Latin-square characterization of 3-nets, Chern slope density in $[2, 5/2]$ over $\mathbb{Q}$ and discreteness in $(5/2, 8/3]$ over $\mathbb{C}$, and conic-line/rational-curve arrangements) are distinct problems outside the scope of this work.
- **Combinatorial incidence vs. numerical slope values:** Our theorems address the realization of *line arrangements* (i.e., point-line incidence combinatorics, matching Urzúa's Section 2 framing) with $\bar{c}_1^2 / \bar{c}_2 < 2$. A separate, coarser question—whether the *set of achievable rational numbers* $\bar{c}_1^2 / \bar{c}_2 < 2$ itself differs between infinite fields such as $\mathbb{Q}, \mathbb{R}, \mathbb{C}$ (for fixed small $d$ or all $d$)—is not claimed to be separated by these four examples (for instance, over $\mathbb{F}_q$ only finitely many slopes occur since $d \le q^2 + q + 1$, whereas over $\mathbb{Q}$ the same numerical pair $(\bar{c}_1^2, \bar{c}_2) = (74, 38)$ can arise from non-Fano arrangements with $d = 12, t_3 = 7$).
- **Infinite-field hypothesis in `slope_lowering_theorem`:** The general embedding theorem assumes `[Infinite K]` to guarantee infinitely many Veronese parameters; over finite fields $\mathbb{F}_q$, general-position extension still succeeds whenever $q$ is sufficiently large (as demonstrated concretely by `fano5Arr` over $\mathbb{F}_{16}$).

---

## 4. Verification and Reproduction

### Lean 4 Formal Verification

From the repository root, run:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/FORM-21820/low-slope-line-arrangement-field-restrictions/LowSlopeLineArrangements.lean
```

Key exported theorems in `UrzuaQuestion6`:
- `chern_excess_identity`
- `slope_lowering_theorem`
- `fano5_low_slope_char_two_only`
- `nonfano3_low_slope_char_ne_two_only`
- `maclane4_low_slope_complex_not_real`
- `golden5_low_slope_real_not_rat`
- `urzua_2022_question6_field_separation`

Only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used.

### Python Verification Script

```bash
python3 submissions/solutions/FORM-21820/low-slope-line-arrangement-field-restrictions/check.py
```

---

## 5. References

1. G. Urzúa, *Some open questions about line arrangements in the projective plane*, Proyecciones Journal of Mathematics **41**(2) (2022), 517–536. `doi:10.22199/issn.0717-6279-5277`
2. S. Eterović, F. Figueroa, and G. Urzúa, *On the geography of line arrangements*, arXiv:1805.00990 (2019).
3. A. J. Sommese, *On the density of ratios of Chern numbers of algebraic surfaces*, Mathematische Annalen **268**(2) (1984), 207–221. `doi:10.1007/BF01456086`
4. F. Hirzebruch, *Arrangements of lines and algebraic surfaces*, in *Arithmetic and Geometry*, Vol. II, Progr. Math. **36**, Birkhäuser, Boston, 1983, pp. 113–140. `doi:10.1007/978-1-4757-9286-7_7`
5. S. MacLane, *Some interpretations of abstract linear dependence in terms of projective geometry*, American Journal of Mathematics **58**(1) (1936), 236–240.
6. B. Grünbaum, *Configurations of Points and Lines*, Graduate Studies in Mathematics **103**, American Mathematical Society, Providence, RI, 2009.
7. N. E. Mnëv, *The universality theorems on the classification problem of configuration varieties and convex polytopes varieties*, in *Topology and Geometry — Rohlin Seminar*, Lecture Notes in Math. **1346**, Springer, Berlin, 1988, pp. 527–543.
