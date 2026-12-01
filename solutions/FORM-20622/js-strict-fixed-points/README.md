# Complete Resolution of Problems 3 and 4 of Pourrazi, Khojasteh, Javahernia, and Khandani: Strict Fixed Points of Multivalued Quasi-Contractions in JS-Metric Spaces (`FORM-20622`)

## Abstract

In *An Affirmative Answer to Quasi-Contractions' Open Problem under Some Local Constraints in JS-metric Spaces* (*Math. Model. Anal.* **24**(3), 2019, 445–456; `FORM-20622`, DOI `10.3846/mma.2019.027`), S. Pourrazi, F. Khojasteh, M. Javahernia, and H. Khandani introduced the JS-Pompeiu-Hausdorff distance $H_\Theta$ on JS-metric spaces $(\Delta, \Theta)$ and concluded in Section 5 with two open problems (**Problem 3** and **Problem 4**): under what well-posed constraints does a multivalued quasi-contraction $H_\Theta(Tu, Tv) \le \alpha N_\Theta(u, v)$ ($\alpha \in [0, 1)$, Problem 3) or generalized $\psi$-quasi-contraction $H_\Theta(Tu, Tv) \le \psi(N_\Theta(u, v))$ (Problem 4) on a $\Theta$-complete JS-metric space have a **unique strict fixed point** ($Tz = \{z\}$) **if and only if** it has the **approximate strict fixed point property** (ASFPP, $\inf_{u \in \Delta} \sup_{v \in Tu} \Theta(u, v) = 0$)?

We completely resolve both **Problem 3** and **Problem 4** by identifying the exact sharp pair of well-posed constraints—**(i) finite distance values $\Theta : \Delta \times \Delta \to [0, \infty)$** and **(ii) uniform vanishing-pair shift continuity $(a_4^u)$**:

$$\Theta(x_n, y_n) \to 0 \implies \bigl|\Theta(x_n, z_n) - \Theta(y_n, z_n)\bigr| \to 0 \qquad \forall \{x_n\}, \{y_n\}, \{z_n\} \subset \Delta.$$

We prove formally in Lean 4.36 (zero `sorry`, standard axioms only) that: (1) under finiteness and $(a_4^u)$, the equivalence $(\exists! z,\, Tz = \{z\}) \iff \text{ASFPP}$ holds unconditionally for **both Problem 4 and Problem 3** with no extra assumptions on $\psi$ (not even $\psi(0) = 0$); (2) $(a_4^u)$ strictly generalizes metric spaces and holds on the non-metric dislocated JS-metric space $([0, \infty), u + v)$; and (3) **both constraints are strictly necessary**, proved via explicit counterexamples on $(\mathbb{N}, \Theta)$ without $(a_4^u)$ (a complete $(1/2)$-quasi-contraction with ASFPP and no fixed point) and on $(\mathrm{Bool}, \Theta_\infty)$ with infinite distances (ASFPP with two distinct strict fixed points).

---

## 1. Problem Statement and Definitions

Following Jleli–Samet [1] and Pourrazi–Khojasteh–Javahernia–Khandani [2, Sections 1, 2, 5], a **JS-metric space** $(\Delta, \Theta)$ is a nonempty set $\Delta$ with $\Theta : \Delta \times \Delta \to [0, \infty]$ satisfying:
- $(a_1)$ $\Theta(u, v) = 0 \implies u = v$;
- $(a_2)$ $\Theta(u, v) = \Theta(v, u)$;
- $(a_3)$ there exists $\kappa > 0$ such that $\Theta(u_n, u) \to 0$ implies $\Theta(u, v) \le \kappa \limsup_{n \to \infty} \Theta(u_n, v)$.

A sequence $(u_n)$ $\Theta$-converges to $u$ if $\Theta(u_n, u) \to 0$, is $\Theta$-Cauchy if $\lim_{n, m \to \infty} \Theta(u_n, u_m) = 0$, and $(\Delta, \Theta)$ is $\Theta$-complete if every $\Theta$-Cauchy sequence $\Theta$-converges. For bounded nonempty subsets $A, B \subseteq \Delta$,

$$\Theta^*(u, A) := \inf_{v \in A} \Theta(u, v), \qquad H_\Theta(A, B) := \max\Bigl\{\sup_{a \in A} \Theta^*(a, B),\; \sup_{b \in B} \Theta^*(b, A)\Bigr\},$$

$$N_\Theta(u, v) := \max\bigl\{\Theta(u, v),\; \Theta^*(u, Tu),\; \Theta^*(v, Tv),\; \Theta^*(u, Tv),\; \Theta^*(v, Tu)\bigr\}.$$

A point $z \in \Delta$ is a **strict fixed point** (endpoint) of $T$ if $Tz = \{z\}$. The map $T$ has the **approximate strict fixed point property (ASFPP)** if $\inf_{u \in \Delta} \sup_{v \in Tu} \Theta(u, v) = 0$.

**Open Problems (Pourrazi et al. [2, Section 5, p. 455]).**
- **Problem 3:** For a $\Theta$-complete JS-metric space $(\Delta, \Theta)$ and $T : \Delta \to P_{cb}(\Delta)$ satisfying $H_\Theta(Tu, Tv) \le \alpha N_\Theta(u, v)$ ($\alpha \in [0, 1)$), determine well-posed constraints under which $T$ has a unique strict fixed point iff $T$ has ASFPP.
- **Problem 4:** Same for $H_\Theta(Tu, Tv) \le \psi(N_\Theta(u, v))$, where $\psi : [0, \infty) \to [0, \infty)$ is upper semicontinuous, $\psi(t) < t$ for all $t > 0$, and $\liminf_{t \to \infty}(t - \psi(t)) > 0$.

---

## 2. Main Results

1. **Theorem 1 — Resolution of Problem 4 (`JSMetricSpace.problem4_js_strict_fixed_point_iff`).** Let $(\Delta, \Theta)$ be a finite-valued $\Theta$-complete JS-metric space satisfying **uniform vanishing-pair shift continuity $(a_4^u)$**: for all sequences $(x_n), (y_n), (z_n)$ in $\Delta$, $\Theta(x_n, y_n) \to 0 \implies |\Theta(x_n, z_n) - \Theta(y_n, z_n)| \to 0$. Let $T$ be bounded-valued and satisfy $H_\Theta(Tu, Tv) \le \psi(N_\Theta(u, v))$, where $\psi \ge 0$ on $[0, \infty)$, $\psi(t) < t$ for $t > 0$, $\psi$ is upper semicontinuous on $(0, \infty)$, and $\liminf_{t \to \infty}(t - \psi(t)) > 0$. Then:

$$\bigl(\exists! z \in \Delta,\; T z = \{z\}\bigr) \iff T \text{ has the approximate strict fixed point property.}$$

2. **Theorem 2 — Resolution of Problem 3 (`JSMetricSpace.problem3_js_quasi_strict_fixed_point_iff`).** Specializing Theorem 1 to $\psi(t) = \alpha t$ ($\alpha \in [0, 1)$) resolves Problem 3 under the exact same constraints.

3. **Theorem 3 — Non-Metric Validity of $(a_4^u)$ (`dislocatedJS_non_metric_complete_and_a4u`).** On $\Delta = [0, \infty)$ with $\Theta(x, y) = x + y$, $(\Delta, \Theta)$ is a genuine non-metric ($\Theta(1, 1) = 2 \ne 0$) $\Theta$-complete JS-metric space satisfying $(a_4^u)$ (since $x_n + y_n \to 0 \implies |(x_n + z_n) - (y_n + z_n)| = |x_n - y_n| \le x_n + y_n \to 0$).

4. **Theorem 4a — Necessity of $(a_4^u)$ (`counterexample_without_a4u`).** On $\Delta = \mathbb{N}$ with

$$\Theta(n, m) := \begin{cases} 0 & \text{if } n = m, \\ 2^{-(\min(n, m) + 1)} & \text{if } |n - m| = 1, \\ 3^{|n - m| - 2} & \text{if } |n - m| \ge 2, \end{cases}$$

$(\mathbb{N}, \Theta)$ is a finite-valued $\Theta$-complete JS-metric space (with $\kappa = 1$), $T(n) = \{n + 1\}$ satisfies $H_\Theta(Tn, Tm) \le \frac{1}{2} N_\Theta(n, m)$ for all $n, m \in \mathbb{N}$ and satisfies ASFPP ($\sup_{v \in Tn} \Theta(n, v) = 2^{-(n+1)} \to 0$), yet $T$ has **no fixed point at all**.

5. **Theorem 4b — Necessity of Finite $\Theta$ (`counterexample_infinite_distance_nonunique`).** On $\mathrm{Bool}$ with extended distance $\Theta(b, b) = 0$ and $\Theta(\mathrm{false}, \mathrm{true}) = \infty$, $T(b) = \{b\}$ satisfies $H_\Theta(Tu, Tv) \le \alpha N_\Theta(u, v)$ for every $\alpha \in (0, 1)$ and has ASFPP, yet has **two distinct strict fixed points**.

---

## 3. Method and Proof Strategy

1. **Necessity ($\implies$) and Uniqueness.** If $Tz = \{z\}$ and $\Theta(z, z) > 0$, then $H_\Theta(Tz, Tz) = \Theta(z, z) = N_\Theta(z, z) > 0$ gives $\Theta(z, z) \le \psi(\Theta(z, z)) < \Theta(z, z)$, a contradiction. Hence $\Theta(z, z) = 0$, giving ASFPP immediately. For two strict fixed points $z_1, z_2$, $H_\Theta(Tz_1, Tz_2) = \Theta(z_1, z_2) = N_\Theta(z_1, z_2) < \infty$ forces $\Theta(z_1, z_2) = 0$ and $z_1 = z_2$ by $(a_1)$.

2. **Cauchyness of an ASFPP Sequence via $(a_4^u)$ and Compactness.** Pick $(u_n)$ with $D(u_n) := \sup_{v \in Tu_n} \Theta(u_n, v) < 1/(n+1) \to 0$. Suppose $(u_n)$ is not $\Theta$-Cauchy: there exist $\varepsilon_0 > 0$ and pairs $(x_k, y_k) = (u_{n_k}, u_{m_k})$ with $n_k, m_k \ge k$ and $\Theta(x_k, y_k) \ge \varepsilon_0$. Picking $a_k \in Tx_k$ and $b_k \in Ty_k$ with $\Theta(a_k, b_k) < \Theta^*(a_k, Ty_k) + 1/(k+1) \le H_\Theta(Tx_k, Ty_k) + 1/(k+1) \le \psi(N_\Theta(x_k, y_k)) + 1/(k+1)$, two applications of $(a_4^u)$ (using $\Theta(x_k, a_k) \to 0$ and $\Theta(y_k, b_k) \to 0$) yield

$$\Theta(x_k, y_k) - \Theta(a_k, b_k) \to 0 \qquad \text{and} \qquad t_k - \Theta(x_k, y_k) \to 0,$$

where $t_k := N_\Theta(x_k, y_k) \ge \varepsilon_0$. Hence $\limsup_{k \to \infty}(t_k - \psi(t_k)) \le 0$. Since $\liminf_{t \to \infty}(t - \psi(t)) \ge c > 0$ for $t \ge R$, the tail of $(t_k)$ must lie in the compact interval $[\varepsilon_0, R]$. Extracting a convergent subsequence $t_{k_j} \to t^* \in [\varepsilon_0, R]$ and invoking upper semicontinuity of $\psi$ at $t^* > 0$ yields $t^* \le \psi(t^*) < t^*$, contradiction.

3. **Limit is a Strict Fixed Point (without requiring $\psi(0) = 0$).** By $\Theta$-completeness, $u_n \to z$. If $u_n = z$ infinitely often, $D(z) = 0$ gives $Tz = \{z\}$ immediately. Otherwise $u_n \ne z$ eventually, so $N_\Theta(u_n, z) \ge \Theta(u_n, z) > 0$. Uniform shift continuity $(a_4^u)$ implies $|\Theta^*(x_n, A) - \Theta^*(y_n, A)| \to 0$ (`distSet_shift_tendsto_zero`), whence $N_\Theta(u_n, z) \to L := \Theta^*(z, Tz)$. If $L > 0$, upper semicontinuity at $L$ contradicts $L \le \psi(L) < L$; hence $L = 0$ and $N_\Theta(u_n, z) \to 0$. Since $N_\Theta(u_n, z) > 0$, $0 \le \psi(N_\Theta(u_n, z)) < N_\Theta(u_n, z) \to 0$ (even without assuming $\psi(0) = 0$!), so $H_\Theta(Tu_n, Tz) \to 0$. For any $w \in Tz$, picking $q_n \in Tu_n$ with $\Theta(w, q_n) \to 0$ and applying $(a_4^u)$ twice gives $\Theta(z, w) = 0$, hence $w = z$ and $Tz = \{z\}$.

---

## 4. Scope and Limitations

- **Exact scope:** This work completely resolves **Problem 3** and **Problem 4** of Pourrazi et al. [2, Section 5] by establishing the exact pair of sharp well-posed constraints—finiteness of $\Theta$ and uniform vanishing-pair shift continuity $(a_4^u)$—proving sufficiency in full generality and proving necessity of both constraints via explicit counterexamples.
- **Limitations / distinct open problem:** Note that Pourrazi et al. [2] also recall **Amini-Harandi's separate open problem** (Problem 1 / Problem 2 in [2, Sections 1 & 4]: existence of a *non-strict* fixed point $x \in Tx$ for general multivalued quasi-contractions in complete metric spaces with $\alpha \in (1/2, 1)$ *without* ASFPP). That separate question is **not** claimed here; this submission specifically and completely settles Problems 3 and 4 of [2, Section 5].

---

## 5. Reproduction Instructions

All theorems and counterexamples are formally checked in Lean 4.36.0 with zero `sorry` and zero extra axioms:

```bash
# 1. Compile, kernel-recheck (leanchecker), and axiom-audit the Lean 4 proof:
python3 tools/lean_check.py --require-compile \
  solutions/FORM-20622/js-strict-fixed-points/JSStrictFixedPoint.lean

# 2. Run the exact rational Python verification script:
python3 solutions/FORM-20622/js-strict-fixed-points/check.py
```

---

## 6. References

1. M. Jleli and B. Samet, *A generalized metric space and related fixed point theorems*, Fixed Point Theory and Applications **2015** (2015), 61, https://doi.org/10.1186/s13663-015-0312-7.
2. S. Pourrazi, F. Khojasteh, M. Javahernia, and H. Khandani, *An Affirmative Answer to Quasi-Contractions' Open Problem under Some Local Constraints in JS-metric Spaces*, Mathematical Modelling and Analysis **24** (2019), no. 3, 445–456, https://doi.org/10.3846/mma.2019.027.
3. F. Khojasteh, A. F. Roldán López de Hierro, and S. Moradi, *On quasi-contractive multivalued mappings' open problem in complete metric spaces*, Mathematical Methods in the Applied Sciences **41** (2018), no. 17, 7147–7157, https://doi.org/10.1002/mma.4729.
4. S. Moradi and F. Khojasteh, *Endpoints of multi-valued generalized weak contraction mappings*, Nonlinear Analysis **74** (2011), no. 6, 2170–2174, https://doi.org/10.1016/j.na.2010.11.021.
