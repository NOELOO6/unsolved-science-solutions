# Complete Affirmative Resolution of Asadi–Karapınar–Salimi's Open Question on Chatterjea Contractions in $M$-Metric Spaces (`FORM-21822`)

## Abstract

In *New extension of $p$-metric spaces with some fixed-point results on $M$-metric spaces* (*J. Inequal. Appl.* **2014**, 2014:18), M. Asadi, E. Karapınar, and P. Salimi introduced **$M$-metric spaces** as a genuine generalization of Matthews' partial metric spaces, established Banach and Kannan fixed-point theorems, and left the **Chatterjea fixed-point theorem** (Theorem 3.3) explicitly open for the full contractive range $k \in [0, 1/2)$. Subsequent works—including Monfared–Azhini–Asadi (2016) and Kumrod–Sintunavarat (*Arab J. Math. Sci.* **24**, 2018, 116–130, catalogued as `FORM-21822`)—obtained only partial answers (either restricting $k$ to subintervals such as $[0, (\sqrt{3}-1)/2)$ or imposing auxiliary assumptions).

We resolve the **unrestricted open question (Asadi–Karapınar–Salimi 2014, Theorem 3.3)** completely and affirmatively for the **entire sharp range $k \in [0, 1/2)$**, with no auxiliary hypotheses whatsoever. In fact, the same theorem holds even under *weak completeness* (where only $\tau_m$-convergence $m(x_n, a) - m_{x_n, a} \to 0$ is assumed without $M_{x_n, a} - m_{x_n, a} \to 0$). The complete proof—alongside endpoint sharpness at $k = 1/2$ and a strict separation example on $([0, \infty), (x+y)/2)$ with optimal constant $k = 4/9 \in ((\sqrt{3}-1)/2, 1/2)$—is formally verified in Lean 4.36 with zero `sorry` and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`).

---

## 1. Problem Statement and Definitions

Following Asadi, Karapınar, and Salimi [1, Definitions 1.2 and 2.1], let $X$ be a nonempty set and $m : X \times X \to [0, \infty)$. Put

$$m_{xy} := \min\{m(x, x),\, m(y, y)\}, \qquad M_{xy} := \max\{m(x, x),\, m(y, y)\}.$$

The pair $(X, m)$ is an **$M$-metric space** if for all $x, y, z \in X$:
- $(m1)$ $m(x, x) = m(y, y) = m(x, y) \iff x = y$;
- $(m2)$ $m_{xy} \le m(x, y)$;
- $(m3)$ $m(x, y) = m(y, x)$;
- $(m4)$ $m(x, y) - m_{xy} \le \bigl(m(x, z) - m_{xz}\bigr) + \bigl(m(z, y) - m_{zy}\bigr)$.

Its canonical associated ordinary metric is $m^w(x, y) := m(x, y) - 2 m_{xy} + M_{xy}$. A sequence $(x_n)$ is **$m$-Cauchy** if both $\lim_{n, j \to \infty}(m(x_n, x_j) - m_{x_n, x_j})$ and $\lim_{n, j \to \infty}(M_{x_n, x_j} - m_{x_n, x_j})$ exist and are finite. The space $(X, m)$ is **complete** if every $m$-Cauchy sequence $(x_n)$ converges to some $a \in X$ satisfying both

$$\lim_{n \to \infty}\bigl(m(x_n, a) - m_{x_n, a}\bigr) = 0 \qquad \text{and} \qquad \lim_{n \to \infty}\bigl(M_{x_n, a} - m_{x_n, a}\bigr) = 0.$$

**Open Problem (Asadi–Karapınar–Salimi [1, Theorem 3.3]; Kumrod–Sintunavarat [2, `FORM-21822`]).** Let $(X, m)$ be a complete $M$-metric space and let $T : X \to X$ satisfy the **Chatterjea contraction condition**: there exists $k \in [0, 1/2)$ such that

$$m(Tx, Ty) \le k \bigl(m(x, Ty) + m(Tx, y)\bigr) \qquad \forall x, y \in X.$$

Does $T$ necessarily have a unique fixed point?

---

## 2. Main Results

1. **Theorem 1 — Uniform Orbit-Diameter Bound (`MMetricSpace.chatterjea_orbit_diameter_bound`) & Geometric Tail Contraction (`MMetricSpace.chatterjea_tail_diameter_geometric`).** For *any* $M$-metric space $(X, m)$, *any* Chatterjea contraction $(T, k)$ with $0 \le k < 1/2$, and *any* $x_0 \in X$ with Picard orbit $x_n = T^{[n]}(x_0)$:

$$m(x_i, x_j) \le (2k)^n \cdot \frac{m(x_0, T x_0) + m(x_0, x_0)}{1 - 2k} \qquad \forall n \in \mathbb{N},\;\forall i, j \ge n.$$

In particular, $(x_n)$ is $m$-Cauchy with $\lim_{i, j \to \infty} m(x_i, x_j) = 0$ and $\lim_{n \to \infty} m(x_n, x_n) = 0$ (`chatterjea_orbit_mCauchy`).

2. **Theorem 2 — Complete Resolution of Asadi–Karapınar–Salimi Theorem 3.3 (`MMetricSpace.asadi_chatterjea_fixed_point`).** Let $(X, m)$ be any nonempty complete $M$-metric space and $T : X \to X$ be a Chatterjea contraction with $0 \le k < 1/2$. Then:
   - $T$ has a **unique fixed point** $b \in X$;
   - $m(b, b) = 0$;
   - every periodic point of $T$ ($T^{[p]}(x) = x$ for $p \ge 1$) equals $b$;
   - for every $x \in X$, the Picard orbit $(T^{[n]}(x))$ is $m$-Cauchy and converges to $b$ in $\tau_m$, in $m$ (with explicit geometric rate $m(T^{[n]}(x), b) \le \bigl(\frac{k}{1-k}\bigr)^n m(x, b)$), and in the associated metric $m^w$.

3. **Theorem 3 — Weak-Completeness Strengthening (`MMetricSpace.asadi_chatterjea_weak_complete_fixed_point`).** Even if one assumes only $\tau_m$-completeness (every $m$-Cauchy sequence has a limit $a$ with $m(x_n, a) - m_{x_n, a} \to 0$, without requiring $M_{x_n, a} - m_{x_n, a} \to 0$), the point $b := T a$ is still the unique fixed point of $T$ with $m(b, b) = 0$.

4. **Theorem 4a — Sharpness at $k = 1/2$ (`sharpness_at_half`).** On $(\mathbb{N}, m(i, j) = |i - j|)$ (a complete $M$-metric space), $T(n) = n + 1$ satisfies $m(Ti, Tj) \le \frac{1}{2}(m(i, Tj) + m(Ti, j))$ for all $i, j \in \mathbb{N}$ and has no fixed point.

5. **Theorem 4b — Strict Separation Beyond Partial Metric Spaces and Earlier Partial Ranges (`non_partial_beyond_sqrt3_minus_1_over_2`).** On $X = [0, \infty)$ with Asadi et al.'s canonical non-partial $M$-metric $m(x, y) = \frac{x + y}{2}$ (which fails $p$-metric axiom $(p2)$ since $m(1, 0) = 1/2 < 1 = m(1, 1)$), the map $T(x) = \frac{4}{5} x$ satisfies the exact Chatterjea identity with optimal constant $k = \frac{4}{9} \approx 0.4444 \in \bigl(\frac{\sqrt{3}-1}{2}, \frac{1}{2}\bigr)$ and fails Chatterjea's inequality for every $k' < 4/9$.

---

## 3. Method and Proof Strategy

Previous attempts tried to prove $m(x_{n+1}, x_{n+2}) \le r \, m(x_n, x_{n+1})$ in one step via $(m4)$ on $m(x_n, x_{n+2})$. Because $M$-metrics permit $m(x_{n+1}, x_{n+1}) > m(x_n, x_{n+1})$, the extra self-distance term $m_{x_n, x_{n+2}} + m(x_{n+1}, x_{n+1}) - m_{x_n, x_{n+1}} - m_{x_{n+1}, x_{n+2}}$ can be as large as $2k \max(d_n, d_{n+1})$, causing the one-step ratio $\frac{k + 2k^2}{1 - k}$ to reach $1$ at $k = (\sqrt{3} - 1)/2 \approx 0.3660$.

Our proof bypasses one-step recursion completely by bounding the **two-index prefix diameter** directly:

1. **Prefix maximum bound.** For any $N \in \mathbb{N}$, let $D_N := \max_{0 \le i, j \le N} m(x_i, x_j)$ and choose $i_0, j_0 \le N$ with $m(x_{i_0}, x_{j_0}) = D_N$.
   - If $i_0 \ge 1$ and $j_0 \ge 1$, Chatterjea on $(x_{i_0 - 1}, x_{j_0 - 1})$ gives $D_N \le k(m(x_{i_0 - 1}, x_{j_0}) + m(x_{i_0}, x_{j_0 - 1})) \le 2k D_N$, forcing $D_N = 0$.
   - If $i_0 = j_0 = 0$, then $D_N = m(x_0, x_0) \le \frac{m(x_0, x_1) + m(x_0, x_0)}{1 - 2k}$.
   - If $i_0 = 0$ and $j_0 \ge 1$ (or symmetrically $i_0 \ge 1, j_0 = 0$), applying $(m4)$ to $(x_0, x_{j_0})$ through $x_1$ and noting $m_{x_0, x_{j_0}} \le m(x_0, x_0)$ yields

$$D_N = m(x_0, x_{j_0}) \le m(x_0, x_1) + m(x_1, x_{j_0}) + m(x_0, x_0).$$

   Applying Chatterjea to $(x_0, x_{j_0 - 1})$ gives $m(x_1, x_{j_0}) \le k(m(x_0, x_{j_0}) + m(x_1, x_{j_0 - 1})) \le 2k D_N$. Rearranging yields

$$(1 - 2k) D_N \le m(x_0, x_1) + m(x_0, x_0) \implies D_N \le C := \frac{m(x_0, x_1) + m(x_0, x_0)}{1 - 2k}.$$

   Since $N$ is arbitrary, $m(x_i, x_j) \le C$ for all $i, j \in \mathbb{N}$.

2. **Geometric tail collapse.** By induction on $n$, if $m(x_i, x_j) \le (2k)^n C$ for all $i, j \ge n$, then for all $i, j \ge n + 1$, Chatterjea on $(x_{i-1}, x_{j-1})$ immediately gives

$$m(x_i, x_j) \le k \bigl(m(x_{i-1}, x_j) + m(x_i, x_{j-1})\bigr) \le k \bigl((2k)^n C + (2k)^n C\bigr) = (2k)^{n+1} C.$$

   Since $2k < 1$, both $m(x_i, x_j) \to 0$ and $M_{x_i, x_j} \to 0$ uniformly, so $(x_n)$ is $m$-Cauchy.

3. **Fixed point under weak or full completeness.** Let $a \in X$ satisfy $m(x_n, a) - m_{x_n, a} \to 0$. Because $m_{x_n, a} \le m(x_n, x_n) \to 0$, we obtain $m(x_n, a) \to 0$. Combining $(m4)$ through $x_{n+1}$, Chatterjea on $(x_n, a)$, and $(m4)$ through $a$ yields

$$m(a, Ta) - m_{a, Ta} \le k \bigl(m(a, Ta) - m_{a, Ta}\bigr) \implies m(a, Ta) = m_{a, Ta}.$$

   Then $m(Ta, Ta) \le 2k \, m(a, Ta) = 2k \, m_{a, Ta} \le 2k \, m(Ta, Ta)$ forces $m(Ta, Ta) = 0$ and $m(a, Ta) = 0$. Setting $b := Ta$, we have $m(b, b) = 0$, $m(a, b) = 0$, and applying Chatterjea to $(a, b)$ together with $(m4)$ through $b$ gives

$$m(b, Tb) \le k \, m(a, Tb) \le k\bigl(m(b, Tb) + m(Tb, Tb)\bigr) \le k(1 + 2k) m(b, Tb).$$

   Since $k(1 + 2k) < 1$ for all $k \in [0, 1/2)$, $m(b, Tb) = 0$ and $m(Tb, Tb) = 0$, so $Tb = b$ by $(m1)$. Uniqueness follows from $m(b, c) \le 2k \, m(b, c)$ and $m(b, b) = m(c, c) = 0$.

---

## 4. Scope and Limitations

- **Exact scope:** This contribution resolves the exact unrestricted Theorem 3.3 of Asadi–Karapınar–Salimi [1] (the open question partially addressed by Kumrod–Sintunavarat [2] in `FORM-21822`) for every nonempty complete (and even weakly complete) $M$-metric space and every $k \in [0, 1/2)$.
- **Limitations / boundary conditions:**
  1. As formally proved in `sharpness_at_half`, the strict inequality $k < 1/2$ cannot be relaxed to $k = 1/2$, even in complete ordinary metric spaces.
  2. In `asadi_chatterjea_weak_complete_fixed_point`, under weak completeness alone ($\tau_m$-limits without $M_{x_n, a} - m_{x_n, a} \to 0$), a $\tau_m$-limit $a$ with $m(a, a) > 0$ need not satisfy $T a = a$ (since $\tau_m$ is non-Hausdorff), yet its image $b = T a$ is always the unique fixed point and satisfies $m(b, b) = 0$. Under standard $M$-completeness [1, Definition 2.1(3)], $a$ itself satisfies $m(a, a) = 0$ and $T a = a$.
  3. Extensions to non-symmetric quasi-$M$-metric spaces or $M_b$-metric spaces with triangle constant $s > 1$ are outside the scope of Asadi et al.'s original Theorem 3.3 and are not claimed here.

---

## 5. Reproduction Instructions

All theorems are formally checked in Lean 4.36.0 with zero `sorry` and zero extra axioms:

```bash
# 1. Compile, kernel-recheck (leanchecker), and axiom-audit the Lean 4 proof:
python3 tools/lean_check.py --require-compile \
  solutions/FORM-21822/m-metric-chatterjea/MMetricChatterjea.lean

# 2. Run the exact rational Python verification script:
python3 solutions/FORM-21822/m-metric-chatterjea/check.py
```

---

## 6. References

1. M. Asadi, E. Karapınar, and P. Salimi, *New extension of $p$-metric spaces with some fixed-point results on $M$-metric spaces*, Journal of Inequalities and Applications **2014** (2014), 18, https://doi.org/10.1186/1029-242X-2014-18.
2. P. Kumrod and W. Sintunavarat, *Partial answers of the Asadi et al.'s open question on $M$-metric spaces with numerical results*, Arab Journal of Mathematical Sciences **24** (2018), no. 2, 116–130, https://doi.org/10.1016/j.ajmsc.2018.02.001.
3. S. K. Chatterjea, *Fixed-point theorems*, C. R. Acad. Bulgare Sci. **25** (1972), 727–730.
4. H. Monfared, M. Azhini, and M. Asadi, *Ćirić-type contraction in $M$-metric spaces*, Journal of Linear and Topological Algebra **5** (2016), no. 4, 241–250.
