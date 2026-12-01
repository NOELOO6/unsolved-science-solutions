# Complete Affirmative Resolution of Problem 2 of Berinde and Choban: Contractions on Complete $F$-Symmetric Spaces (`FORM-20492`)

## Abstract

In *Generalized distances and their associate metrics. Impact on fixed point theory* (*Creat. Math. Inform.* 22, 2013, 23–32) and the follow-up paper *Two open problems in the fixed point theory of contractive type mappings on quasimetric spaces* (*Carpathian J. Math.* 33(2), 2017, 169–180; `arXiv:1701.00519`, catalogued as `FORM-20492`), V. Berinde and M. M. Choban posed two open problems concerning fixed points of contractions on generalized distance spaces. While their 2017 paper completely answered Problem 1 (in the negative, via Example 3.2) and gave only a partial answer to **Problem 2** under an extra local $b$-metric inequality (Theorem 2.6), the unrestricted Problem 2 remained open in that work:

> **Problem 2 (Berinde–Choban 2013; Choban–Berinde 2017).** Let $g : X \to X$ be a contraction of a complete $F$-symmetric space $(X, d)$. Is it true that $g$ has fixed points?

We give a direct, elementary, self-contained **affirmative resolution** of Problem 2 — and of a strictly stronger asymmetric and nonlinear Matkowski-contraction generalization — formally verified in Lean 4.36 with zero `sorry`, zero custom axioms, and only the standard axioms (`propext`, `Classical.choice`, `Quot.sound`). We also formally prove two sharpness theorems: (a) the complete $F$-symmetric space $([0, 1], e^{-1/|x-y|})$ violates the local $b$-metric hypothesis of Choban–Berinde Theorem 2.6 for every $\delta > 0$ and $a \ge 1$ while admitting a global $(1/2)$-contraction, and (b) in the asymmetric $F$-distance setting, omitting the $H$-distance separation axiom allows fixed-point-free $(1/2)$-contractions (formalizing Example 3.2).

---

## 1. Problem Statement and Definitions

Following Choban and Berinde [2, Section 1], let $X$ be a nonempty set and $d : X \times X \to \mathbb{R}$ be a function.

- **Distance space:** $(X, d)$ satisfies $(i_m)$ $d(x, y) \ge 0$ for all $x, y \in X$, and $(ii_m)$ $d(x, y) + d(y, x) = 0 \iff x = y$.
- **Symmetric space:** a distance space satisfying $(iii_m)$ $d(x, y) = d(y, x)$ for all $x, y \in X$.
- **$F$-distance (Fréchet distance) space:** a distance space satisfying condition $(F)$:

$$\forall \varepsilon > 0,\;\exists \delta > 0,\;\forall x, y, z \in X,\quad d(x, y) \le \delta \;\land\; d(y, z) \le \delta \implies d(x, z) \le \varepsilon.$$

- **$F$-symmetric space:** a symmetric space satisfying $(F)$.
- **$H$-distance space:** for any distinct $x, y \in X$, there exists $\delta > 0$ such that $d(x, z) + d(y, z) \ge \delta$ for all $z \in X$.
- **Convergence, Cauchy sequences, completeness:** a sequence $(x_n)_{n \in \mathbb{N}}$ converges to $a \in X$ if $\lim_{n \to \infty} d(a, x_n) = 0$; it is Cauchy (fundamental) if $\lim_{n, m \to \infty} d(x_n, x_m) = 0$; $(X, d)$ is complete if every Cauchy sequence converges to some point in $X$.
- **$\lambda$-contraction:** $g : X \to X$ satisfies $d(g(x), g(y)) \le \lambda \, d(x, y)$ for all $x, y \in X$, for some $0 \le \lambda < 1$.
- **Matkowski contraction:** $g : X \to X$ satisfies $d(g(x), g(y)) \le \psi(d(x, y))$ for all $x, y \in X$, where $\psi : \mathbb{R} \to \mathbb{R}$ is monotone, $\psi(t) \le t$ for $t \ge 0$, $\psi(t) < t$ for $t > 0$, and for every $t \ge 0$ and $\varepsilon > 0$ there exists $K \in \mathbb{N}$ with $\psi^{[K]}(t) \le \varepsilon$.

**Goal (Problem 2 of [1, 2]).** Determine unconditionally whether every $\lambda$-contraction on a nonempty complete $F$-symmetric space $(X, d)$ has a fixed point, without assuming the extra local $b$-metric inequality $d(x, z) \le a[d(x, y) + d(y, z)]$ of [2, Theorem 2.6].

---

## 2. Main Results

1. **Theorem 1 (`DistanceSpace.fdistance_picard_cauchy`).** Let $(X, d)$ be *any* (possibly asymmetric) $F$-distance space and let $(g, \psi)$ be a Matkowski contraction on $(X, d)$. Then for every $x_0 \in X$, the Picard orbit $x_n = g^{[n]}(x_0)$ is a Cauchy sequence.
2. **Theorem 2 (`DistanceSpace.fhdistance_matkowski_fixed_point`).** Let $(X, d)$ be any nonempty complete $F$-distance space that is also an $H$-distance space, and let $(g, \psi)$ be a Matkowski contraction. Then:
   - $g$ has a unique fixed point $b \in X$;
   - every periodic point of $g$ ($g^{[k]}(x) = x$ with $k \ge 1$) equals $b$;
   - for every $x \in X$, the Picard orbit $(g^{[n]}(x))_{n \in \mathbb{N}}$ is Cauchy and converges to $b$.
3. **Theorem 3 — Resolution of Problem 2 (`SymmetricSpace.problem2_complete_fsymmetric_contraction`).** Every $F$-symmetric space is an $H$-distance space (`SymmetricSpace.fsymmetric_isHDistance`), and every $\lambda$-contraction ($0 \le \lambda < 1$) is a Matkowski contraction with $\psi(t) = \lambda t$. Consequently, on every nonempty complete $F$-symmetric space $(X, d)$, every $\lambda$-contraction $g : X \to X$ possesses a **unique fixed point** $b \in X$, has no non-fixed periodic points, and satisfies

$$d\bigl(b, g^{[n]}(x)\bigr) \le \lambda^n \, d(b, x) \quad \forall x \in X,\;\forall n \in \mathbb{N}.$$

4. **Theorem 4a — Strict Separation from Choban–Berinde Theorem 2.6 (`expInvSymmSpace_not_local_bmetric`, `expInvSymmSpace_half_isContraction`).** On $X = [0, 1]$ equipped with

$$d(x, y) := \begin{cases} 0 & \text{if } x = y, \\ \exp(-1 / |x - y|) & \text{if } x \ne y, \end{cases}$$

the space $(X, d)$ is a complete $F$-symmetric space, $g(x) = x / 2$ is a global $(1/2)$-contraction on $(X, d)$, yet there exist **no** $\delta > 0$ and $a \ge 1$ such that $d(x, y) \le \delta \land d(y, z) \le \delta \implies d(x, z) \le a[d(x, y) + d(y, z)]$.
5. **Theorem 4b — Necessity of Symmetry / $H$-Distance (`asymmetric_complete_fdistance_no_fixed_point`).** On $X = \mathbb{N}$ with $d(n, m) = 2^{-m}$ ($n \ne m$) and $d(n, n) = 0$, $(X, d)$ is a complete quasimetric space (hence a complete $F$-distance space with $\delta(\varepsilon) = \varepsilon / 2$), and $g(n) = n + 1$ is a $(1/2)$-contraction with no fixed point.

---

## 3. Method and Proof Strategy

The obstacle in a general $F$-symmetric (or $F$-distance) space is the complete absence of a linear triangle inequality or local $b$-metric constant $a$: summing geometric series $\sum \lambda^n$ is impossible because the modulus $\delta(\varepsilon)$ in $(F)$ can vanish arbitrarily fast as $\varepsilon \to 0^+$ (for instance, $\delta(\varepsilon) \sim \varepsilon^2$ for $d(x, y) = e^{-1/|x-y|}$).

Instead of appealing to Frink metrization [3] (which yields a uniformly equivalent metric for which $g$ need not remain a contraction), we use a direct **$K$-iterate bootstrapping induction** on the orbit index gap $t = m - n$:

1. **Nested $(F)$-moduli.** Fix $\varepsilon > 0$ and put $\varepsilon' = \varepsilon / 2$. Apply $(F)$ three times to obtain $0 < \delta_3 \le \delta_2 \le \delta_1 \le \varepsilon'$ such that

$$d(u, v) \le \delta_i \;\land\; d(v, w) \le \delta_i \implies d(u, w) \le \delta_{i-1} \qquad (i = 1, 2, 3,\;\delta_0 := \varepsilon').$$

2. **Fixed jump length $K$ and $K$-step chain modulus $\eta$.** Choose a fixed $K \in \mathbb{N}$ such that $\psi^{[K]}(\varepsilon') \le \delta_3$ (for $\psi(t) = \lambda t$, simply $\lambda^K \varepsilon' \le \delta_3$). By a $K$-step induction on $(F)$ (`fdistance_chain_bound`), there exists $0 < \eta \le \delta_3$ such that any $K$-step chain $z_0, \dots, z_K$ with $d(z_i, z_{i+1}) \le \eta$ satisfies $d(z_0, z_K) \le \delta_3$.
3. **Tail threshold $N$.** Choose $N \in \mathbb{N}$ such that $\psi^{[N]}(d(x_0, g(x_0))) \le \eta$ and $\psi^{[N]}(d(g(x_0), x_0)) \le \eta$. Because $\psi$ is monotone and $\psi(s) \le s$ on $[0, \infty)$, every single forward and backward step $d(x_r, x_{r+1})$ and $d(x_{r+1}, x_r)$ for $r \ge N$ is at most $\eta$. Hence every forward and backward $K$-step jump satisfies

$$d(x_r, x_{r+K}) \le \delta_3 \quad \text{and} \quad d(x_{r+K}, x_r) \le \delta_3 \qquad (\forall r \ge N).$$

4. **Bootstrapping induction on $t \ge 0$.** Fix $n \ge N$; we prove $d(x_n, x_{n+t}) \le \delta_1$ for all $t \in \mathbb{N}$ by induction on $t$ (and symmetrically $d(x_{n+t}, x_n) \le \delta_1$). The base $t = 0$ is $d(x_n, x_n) = 0 \le \delta_1$. Assuming $d(x_n, x_m) \le \delta_1$ where $m = n + t \ge N$:
   - From $d(x_n, x_m) \le \delta_1$ and $d(x_m, x_{m+1}) \le \eta \le \delta_1$, condition $(F)$ at $\varepsilon'$ gives $d(x_n, x_{m+1}) \le \varepsilon'$.
   - Applying $g^{[K]}$ yields $d(x_{n+K}, x_{m+1+K}) \le \psi^{[K]}(d(x_n, x_{m+1})) \le \psi^{[K]}(\varepsilon') \le \delta_3$.
   - Combining $d(x_n, x_{n+K}) \le \delta_3$ and $d(x_{n+K}, x_{m+1+K}) \le \delta_3$ via $(F)$ at $\delta_2$ gives $d(x_n, x_{m+1+K}) \le \delta_2$.
   - Combining $d(x_n, x_{m+1+K}) \le \delta_2$ and $d(x_{m+1+K}, x_{m+1}) \le \delta_3 \le \delta_2$ via $(F)$ at $\delta_1$ closes the induction: $d(x_n, x_{m+1}) \le \delta_1$.

Thus $d(x_n, x_m) \le \delta_1 \le \varepsilon' < \varepsilon$ for all $n, m \ge N$, proving $(x_n)$ is Cauchy. Completeness supplies a limit $b$, contraction continuity gives $x_{n+1} \to g(b)$, and the $H$-distance property (automatic for every $F$-symmetric space) enforces uniqueness of limits, hence $g(b) = b$.

### Proof of Sharpness (Theorem 4a)

For $d(x, y) = e^{-1/|x-y|}$ on $[0, 1]$, given $\delta > 0$ and $a \ge 1$, pick $t \in (0, 1/2]$ small enough that $e^{-1/t} < \delta$ and $1/(2t) \ge \max(2a, 1) + 1$. Setting $x = 0, y = t, z = 2t$ gives $d(x, y) = d(y, z) = e^{-1/t} \le \delta$, whereas

$$\frac{d(x, z)}{d(x, y) + d(y, z)} = \frac{e^{-1/(2t)}}{2 e^{-1/t}} = \frac{1}{2} e^{1/(2t)} > \frac{1}{2} \left(\frac{1}{2t} + 1\right) > a,$$

refuting the local $b$-metric hypothesis of [2, Theorem 2.6] for every $(\delta, a)$. Meanwhile, for all distinct $x, y \in [0, 1]$, $|x - y| \le 1$ implies $e^{-1/|x-y|} \le e^{-1} < 1/2$, so

$$d(x/2, y/2) = e^{-2/|x-y|} = e^{-1/|x-y|} \cdot d(x, y) \le \frac{1}{2} d(x, y).$$

---

## 4. Scope, Limitations, and Literature Context

- **Exact scope:** This proof settles Problem 2 of Berinde–Choban (2013) [1] and Choban–Berinde (2017) [2] in full generality for nonempty complete $F$-symmetric spaces (and nonempty complete asymmetric $F$-distance + $H$-distance spaces, and nonlinear Matkowski contractions).
- **Limitations / boundary conditions:**
  1. The **nonempty** hypothesis is implicit in [1, 2] ("Let $X$ be a non-empty set") and explicit in Lean (`[Nonempty X]`).
  2. As proved in Theorem 4b (`asymmetric_complete_fdistance_no_fixed_point`), in the asymmetric setting ($d(x, y) \ne d(y, x)$), dropping the $H$-distance axiom breaks the existence of fixed points even for complete quasimetric spaces.
  3. Weakening uniform condition $(F)$ to the pointwise local condition $(N)$ (an $N$-symmetric space) is outside the scope of Problem 2 and is not claimed here; our $K$-iterate induction genuinely requires the uniform modulus $\delta(\varepsilon)$ independent of the basepoint.
- **Relation to prior literature:** Uniformly regular symmetric spaces ($F$-symmetric spaces) trace back to Fréchet and the Chittenden–Frink metrization theorem [3]. Related fixed-point principles for nonlinear contractions in semimetric spaces with regular écart / $f$-quasimetric spaces were studied by Jachymski, Matkowski, and Świątkowski [4] and later by Zhukovskiy [5]. The present contribution directly and self-containedly answers the exact open Problem 2 left unresolved in Choban–Berinde [2] via an elementary $K$-iterate argument without metrization, together with a complete Lean 4 kernel-verified formalization and formal separation from [2, Theorem 2.6].

---

## 5. Reproduction Instructions

All theorems are verified in Lean 4.36.0 against Mathlib with zero `sorry` and zero extra axioms:

```bash
# 1. Compile, kernel-recheck (leanchecker), and axiom-audit the Lean 4 proof:
python3 tools/lean_check.py --require-compile \
  solutions/FORM-20492/f-symmetric-contractions/FSymmetricFixedPoint.lean

# 2. Run the companion exact/numerical sanity check:
python3 solutions/FORM-20492/f-symmetric-contractions/check.py
```

---

## 6. References

1. V. Berinde and M. M. Choban, *Generalized distances and their associate metrics. Impact on fixed point theory*, Creative Mathematics and Informatics **22** (2013), no. 1, 23–32.
2. M. M. Choban and V. Berinde, *Two open problems in the fixed point theory of contractive type mappings on quasimetric spaces*, Carpathian Journal of Mathematics **33** (2017), no. 2, 169–180; arXiv preprint `arXiv:1701.00519`, https://doi.org/10.37193/cjm.2017.02.04.
3. A. H. Frink, *Distance functions and the metrization problem*, Bulletin of the American Mathematical Society **43** (1937), 133–142.
4. J. Jachymski, J. Matkowski, and T. Świątkowski, *Nonlinear contractions on semimetric spaces*, Journal of Applied Analysis **1** (1995), no. 2, 125–134.
5. E. S. Zhukovskiy, *The fixed points of contractions of $f$-quasimetric spaces*, Siberian Mathematical Journal **59** (2018), no. 6, 1063–1072, https://doi.org/10.1134/S0037446618060095.
