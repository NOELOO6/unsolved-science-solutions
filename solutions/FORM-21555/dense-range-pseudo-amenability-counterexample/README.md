# Refutation of Yong Zhang's Question 8 on Dense-Range Homomorphisms for Pseudo-Amenable and Pseudo-Contractible Banach Algebras (FORM-21555)

## 1. Problem Statement

In Yong Zhang's survey *"Solved and unsolved problems in generalized notions of amenability for Banach algebras"* (*Banach Center Publications* **91**, 2010, pp. 441–454; arXiv:1207.4511), **Question 8** (p. 8 / p. 448) asks:

> **Question 8 (Zhang 2010).** *If there is a Banach algebra homomorphism $T : A \to B$ such that $T(A)$ is dense in $B$, and if $A$ is approximately amenable (resp. pseudo-amenable etc.), is $B$ approximately amenable (resp. pseudo-amenable etc.)?*

Recall that a Banach algebra $A$ is:
- **pseudo-amenable** (`PseudoAmenable`) if there exists a net $(u_\alpha)$ in the projective tensor product $A \hat\otimes_\gamma A$ (an *approximate diagonal*) such that $a \cdot u_\alpha - u_\alpha \cdot a \to 0$ in projective norm and $\pi(u_\alpha)a \to a$, $a\pi(u_\alpha) \to a$ for all $a \in A$, where $\pi : A \hat\otimes_\gamma A \to A$ is the diagonal product map;
- **pseudo-contractible** (`PseudoContractible`) if $(u_\alpha)$ can be chosen to be *central*, i.e. $a \cdot u_\alpha = u_\alpha \cdot a$ in $A \hat\otimes_\gamma A$ for all $\alpha$ and $a \in A$;
- **boundedly** (resp. **sequentially**) pseudo-amenable / pseudo-contractible if in addition the multiplier seminorms are uniformly bounded ($\|a \cdot u_\alpha - u_\alpha \cdot a\|_\gamma \le K\|a\|$, $\|\pi(u_\alpha)a\| \le K\|a\|$, $\|a\pi(u_\alpha)\| \le K\|a\|$) (resp. the net is indexed by $\mathbb{N}$).

Notice that classical **amenability** (B. E. Johnson 1972) always transfers across continuous homomorphisms with dense range (because a bounded approximate diagonal pushes forward to a bounded approximate diagonal, and uniform boundedness lifts convergence from $T(A)$ to $\overline{T(A)} = B$). In contrast, pseudo-amenability and pseudo-contractibility allow *unbounded* approximate diagonals whose images $\pi(u_\alpha)$ form an *unbounded* approximate identity.

---

## 2. Main Results

We answer **Question 8 of Zhang (2010) in the negative** for **all six pseudo-amenability and pseudo-contractibility classes simultaneously** via an explicit separable commutative Hilbert-space operator algebra counterexample, and we pair the refutation with three sharp positive transfer theorems delineating the exact boundary of dense-range inheritance.

### Theorem A (Main Refutation — `zhang_question8_refuted_pseudo`)

There exist separable commutative complex Banach algebras $A = \ell^1(\mathbb{N}, \mathbb{C})$ (with pointwise multiplication, `L1Pointwise`) and $B \subset B(\ell^2(\mathbb{N}, \mathbb{C}))$ (`BAlg`), together with a continuous ($\|T\| \le 2$), injective Banach algebra homomorphism $T : A \to B$ (`homT`) with **dense range** in $B$, such that:

1. **$A$ satisfies the strongest pseudo-amenability/pseudo-contractibility property:** $A$ is **sequentially boundedly pseudo-contractible** (`L1Pointwise.l1Pointwise_seq_bounded_pseudo_contractible`), and hence is sequentially pseudo-contractible, boundedly pseudo-contractible, pseudo-contractible, sequentially pseudo-amenable, boundedly pseudo-amenable, and pseudo-amenable (`L1Pointwise.l1Pointwise_all_pseudo_classes`).
2. **$B$ contains a nonzero total annihilator** $b \in B$ ($\|b\|_{\mathrm{op}} = 1 \ne 0$, $bx = xb = 0$ for all $x \in B$; `bOp_mem_BSubmodule`, `bElt_ne_zero`, `bElt_mul_eq_zero`, `mul_bElt_eq_zero`).
3. **$B$ admits no left or right approximate identity** indexed by any directed net (`bAlg_no_left_approx_id`, `bAlg_no_right_approx_id`).
4. **$B$ fails all six pseudo-amenability and pseudo-contractibility classes** (`bAlg_not_all_pseudo_classes`), and furthermore $B$ is **neither approximately contractible** (`bAlg_not_approximately_contractible`), **nor approximately amenable** (`bAlg_not_approximately_amenable`), **nor even weak\*-approximately amenable** (`bAlg_not_weakStar_approximately_amenable`).

### Theorem B (Sharp Positive Companions — Boundary of Question 8)

To pinpoint why the counterexample works and what hypotheses restore transfer:

1. **Bounded approximate identities always transfer** (`dense_range_preserves_bounded_left_approx_id`): If $T : A \to B$ is a continuous Banach algebra homomorphism with dense range and $A$ has a bounded left (or right) approximate identity, then so does $B$. Thus the unboundedness of the approximate identity of $\ell^1(\mathbb{N})$ is strictly necessary for the annihilator mechanism.
2. **Surjectivity restores both pseudo-contractibility and pseudo-amenability** (`surjective_preserves_pseudo_contractible`, `surjective_preserves_pseudo_amenable`): If $T : A \to B$ is a continuous **surjective** Banach algebra homomorphism and $A$ is pseudo-contractible (resp. pseudo-amenable), then so is $B$. Hence dense range vs. surjectivity is the exact sharp threshold.
3. **Symmetric derivations (and commutative weak amenability) always transfer** (`dense_range_preserves_symmetric_derivation_vanishing`): If $T : A \to B$ is a continuous homomorphism with dense range and every continuous derivation from $A$ into a symmetric Banach $A$-bimodule vanishes, then every continuous derivation from $B$ into a symmetric Banach $B$-bimodule vanishes.

---

## 3. Method and Mathematical Construction

### 3.1. Domain Algebra $A = \ell^1(\mathbb{N}, \mathbb{C})$

Equip $A = \ell^1(\mathbb{N}, \mathbb{C})$ with coordinatewise multiplication $(a \cdot c)_n = a_n c_n$ and the $\ell^1$-norm $\|a\|_1 = \sum_{n=0}^\infty |a_n|$. Since $|a_n c_n| \le |a_n| \|c\|_1$, $A$ is a separable commutative complex Banach algebra (the canonical example highlighted by Zhang 2010, pp. 3 and 6).

For each $N \in \mathbb{N}$, define the finite-rank projective tensor
$$u_N = \sum_{k=0}^{N-1} e_k \otimes e_k \in A \hat\otimes_\gamma A \qquad (\text{`L1Pointwise.diagRep N`}),$$
where $e_k$ is the $k$-th standard basis idempotent. For every $a \in A$ and every $k < N$,
$$a e_k = a_k e_k = e_k a,$$
so $(a \cdot u_N) - (u_N \cdot a) = \sum_{k < N} (a_k e_k \otimes e_k - e_k \otimes a_k e_k) = 0$ identically in $A \hat\otimes_\gamma A$ (by $\mathbb{C}$-bilinearity on every Banach space $E$). Moreover, $\pi(u_N) = \sum_{k < N} e_k$, so
$$\|\pi(u_N) a - a\|_1 = \sum_{n=N}^\infty |a_n| \longrightarrow 0 \qquad \text{and} \qquad \|\pi(u_N) a\|_1 = \sum_{n=0}^{N-1} |a_n| \le \|a\|_1.$$
Thus $(u_N)$ is a sequential, central, multiplier-bounded (with constant $K = 1$) approximate diagonal for $A$.

### 3.2. Target Algebra $B \subset B(\ell^2(\mathbb{N}, \mathbb{C}))$ via Oblique Projections

Let $H = \ell^2(\mathbb{N}, \mathbb{C})$ with standard orthonormal basis $\{e_k\}_{k \ge 0}$. For each $n \in \mathbb{N}$, define the rank-one operator $q_n \in B(H)$ (`q n`) by
$$q_n(x) = \langle e_1 + e_{n+2}, x \rangle_{\mathbb{C}} (e_0 + e_{n+2}) = (x_1 + x_{n+2})(e_0 + e_{n+2}).$$

Direct calculation establishes:
1. **Orthogonal idempotents (`q_mul`):** Because $(e_0 + e_{m+2})_1 = 0$ and $(e_0 + e_{m+2})_{n+2} = \delta_{n,m}$,
   $$q_n q_m = \delta_{n,m} q_n \qquad \forall\, n, m \in \mathbb{N}.$$
2. **Uniform operator norm (`q_norm`):** By orthogonality of $e_1 \perp e_{n+2}$ and $e_0 \perp e_{n+2}$,
   $$\|q_n\|_{\mathrm{op}} = \|e_1 + e_{n+2}\|_2 \, \|e_0 + e_{n+2}\|_2 = \sqrt{2} \cdot \sqrt{2} = 2.$$

Let $B_0 = \operatorname{span}_{\mathbb{C}}\{q_n : n \in \mathbb{N}\}$ (`BSpan`) and let $B = \overline{B_0}^{\|\cdot\|_{\mathrm{op}}} \subset B(H)$ (`BAlg`). Because multiplication is continuous and $B_0$ is a commutative subalgebra of $B(H)$, $B$ is a separable commutative complex Banach algebra.

### 3.3. The Continuous Injective Dense-Range Homomorphism $T : A \to B$

Define $T : \ell^1(\mathbb{N}, \mathbb{C}) \to B$ (`homT`) by the absolutely convergent operator series
$$T(c) = \sum_{n=0}^{\infty} c_n q_n.$$

- **Boundedness (`homT_norm_le`):** $\|T(c)\|_{\mathrm{op}} \le \sum_{n=0}^\infty |c_n| \|q_n\|_{\mathrm{op}} = 2 \|c\|_1$, so $\|T\| \le 2$.
- **Multiplicativity (`homT_mul`):** Passing to the limit on partial sums using $q_n q_m = \delta_{n,m} q_n$ gives $T(a \cdot c) = T(a) T(c)$.
- **Injectivity (`homT_injective`):** For every $k \in \mathbb{N}$, evaluating $T(c)$ on the basis vector $e_{k+2}$ isolates the $k$-th term:
  $$T(c)(e_{k+2}) = c_k (e_0 + e_{k+2}), \qquad \langle e_0, T(c)(e_{k+2}) \rangle_{\mathbb{C}} = c_k.$$
- **Dense range (`homT_denseRange`):** $T(e_k) = q_k$, hence $B_0 \subseteq T(A) \subseteq B = \overline{B_0}$.

### 3.4. Emergence of the Nonzero Annihilator $b \in B$ via Cesàro Averages

Define the rank-one operator $b \in B(H)$ (`bOp`) by
$$b(x) = \langle e_1, x \rangle_{\mathbb{C}} e_0 = x_1 e_0.$$
Clearly $\|b\|_{\mathrm{op}} = \|e_1\|_2 \|e_0\|_2 = 1 \ne 0$ (`bOp_norm`, `bOp_ne_zero`).

Consider the Cesàro averages $a^{(N)} = \frac{1}{N} \sum_{n=0}^{N-1} q_n = T\!\left(\frac{1}{N}\sum_{n=0}^{N-1} e_n\right) \in T(A) \subseteq B$ (`avgOp N`). Setting $v_N = \frac{1}{N}\sum_{n=0}^{N-1} e_{n+2} \in H$ (with $\|v_N\|_2 = 1/\sqrt{N}$) and letting $P_N(x) = \sum_{n=0}^{N-1} x_{n+2} e_{n+2}$ be the orthogonal projection onto $\operatorname{span}\{e_2, \dots, e_{N+1}\}$ (with $\|P_N\|_{\mathrm{op}} \le 1$), the difference $D_N = a^{(N)} - b$ admits the exact 3-term decomposition (`avgOp_sub_bOp_eq`):
$$a^{(N)} - b = (e_0 \otimes v_N^*) + (v_N \otimes e_1^*) + \frac{1}{N} P_N.$$
By the triangle inequality (`avgOp_sub_bOp_norm_le`),
$$\|a^{(N)} - b\|_{\mathrm{op}} \le \frac{1}{\sqrt{N}} + \frac{1}{\sqrt{N}} + \frac{1}{N} \le \frac{3}{\sqrt{N}} \longrightarrow 0 \qquad (N \to \infty).$$
*(In fact, decomposing $H$ into $\operatorname{span}\{e_0, e_1, \sqrt{N}\,v_N\}$ and its complement shows the exact closed-form squared operator norm is $\|a^{(N)} - b\|_{\mathrm{op}}^2 = \frac{2N + 1 + \sqrt{4N + 1}}{2N^2} < \frac{3}{N}$ for all $N \ge 1$, equalling $\varphi^2 = \frac{3+\sqrt{5}}{2}$ at $N=1$; verified in `check.py`.)*

Since $B$ is closed, $b \in B$ (`bOp_mem_BSubmodule`). Yet for every $n \in \mathbb{N}$:
$$b(q_n(x)) = (x_1 + x_{n+2}) b(e_0 + e_{n+2}) = 0, \qquad q_n(b(x)) = q_n(x_1 e_0) = 0,$$
so $b q_n = q_n b = 0$ (`bOp_mul_q`, `q_mul_bOp`). By linearity and continuity onto $B = \overline{\operatorname{span}}\{q_n\}$,
$$b \cdot x = x \cdot b = 0 \qquad \forall\, x \in B \qquad (\text{`bElt_mul_eq_zero`, `mul_bElt_eq_zero`}).$$

### 3.5. Collapse of All Approximate Identities, Pseudo-Amenability, and Derivations

1. **No approximate identity (`bAlg_no_left_approx_id`, `bAlg_no_right_approx_id`):** For any directed net $(u_i)$ in $B$, $u_i b = 0$ constantly, so $u_i b$ cannot converge to $b \ne 0$. Since every approximate diagonal $(w_i)$ in $B \hat\otimes_\gamma B$ yields a two-sided approximate identity $\pi(w_i)$, $B$ fails all six pseudo-amenability and pseudo-contractibility classes (`bAlg_not_all_pseudo_classes`).
2. **Failure of approximate contractibility (`bAlg_not_approximately_contractible`):** Equip $X = B$ with the left multiplication action and trivial right action ($a \cdot x = ax$, $x \cdot a = 0$; `leftZeroBimodule`). Then $D = \mathrm{id}_B : B \to X$ is a continuous derivation, yet for any net $(x_i)$ in $X$, $b \cdot x_i - x_i \cdot b = b x_i - 0 = 0 \not\to b = D(b)$.
3. **Failure of weak\*-approximate amenability and approximate amenability (`bAlg_not_weakStar_approximately_amenable`, `bAlg_not_approximately_amenable`):** Take the dual pre-bimodule $X = B^*$ with $a \cdot f = 0$, $(f \cdot a)(y) = f(ay)$ (`dualLeftZeroPreBimodule`), whose dual $X^* = B^{**}$ makes the canonical evaluation map $\iota : B \to B^{**}$ (`bidualEval`) a continuous derivation. Using the explicit separating functional $f_0 \in B^*$ defined by $f_0(S) = \langle e_0, S(e_1) \rangle_{\mathbb{C}}$ (`sepFunctional`), we have $f_0(b) = 1$ (`sepFunctional_bElt`), whereas $(f_0 \cdot b)(y) = f_0(by) = 0$ and $b \cdot f_0 = 0$, so for every net $(\Phi_i) \subset B^{**}$,
   $$(b \cdot \Phi_i - \Phi_i \cdot b)(f_0) = \Phi_i(f_0 \cdot b) - \Phi_i(b \cdot f_0) = 0 \not\to 1 = \iota(b)(f_0).$$

---

## 4. Formal Verification and Exact Computation

### 4.1. Lean 4 Formalization (`DenseRangePseudoAmenability.lean`)

The entire construction, refutation, and positive companion suite is formally verified in Lean 4.36.0 + Mathlib with zero `sorry`, zero `axiom`, zero `admit`, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`). Key formalized definitions and theorems:

| Component | Lean Declaration | Role |
|---|---|---|
| Exact definitions | `ProjTensorRep`, `ProjEquiv`, `projNorm`, `IsApproxDiag`, `IsCentralApproxDiag`, `IsMultiplierBounded`, `PseudoAmenable`, `BoundedlyPseudoAmenable`, `SequentiallyPseudoAmenable`, `PseudoContractible`, `BoundedlyPseudoContractible`, `SequentiallyPseudoContractible`, `ApproximatelyContractible`, `ApproximatelyAmenable`, `WeakStarApproximatelyAmenable` | Exact formalization of Zhang (2010), Definitions 1.1–1.3 |
| Domain algebra $A$ | `L1Pointwise`, `L1Pointwise.l1Pointwise_seq_bounded_pseudo_contractible`, `L1Pointwise.l1Pointwise_all_pseudo_classes` | $\ell^1(\mathbb{N}, \mathbb{C})$ satisfies all 6 pseudo classes |
| Target algebra $B$ | `H`, `q`, `q_mul`, `q_norm`, `bOp`, `bOp_norm`, `avgOp_sub_bOp_eq`, `avgOp_sub_bOp_norm_le`, `bOp_mem_BSubmodule`, `bElt_mul_eq_zero` | Construction of $B \subset B(\ell^2(\mathbb{N}))$ and total annihilator $b \in B$ |
| Homomorphism $T$ | `homT`, `homT_mul`, `homT_norm_le`, `homT_injective`, `homT_denseRange` | Continuous, injective, dense-range homomorphism $T : A \to B$ |
| Main refutation | `bAlg_no_left_approx_id`, `bAlg_not_all_pseudo_classes`, `bAlg_not_approximately_contractible`, `bAlg_not_weakStar_approximately_amenable`, `bAlg_not_approximately_amenable`, `zhang_question8_refuted_pseudo` | Negative answer to Question 8 for all 6 pseudo classes |
| Positive companions | `dense_range_preserves_bounded_left_approx_id`, `surjective_preserves_pseudo_contractible`, `surjective_preserves_pseudo_amenable`, `dense_range_preserves_symmetric_derivation_vanishing` | Exact sharpness boundaries (b.a.i., surjectivity, symmetric derivations) |

### 4.2. Exact Rational Sanity Verification (`check.py`)

`check.py` uses Python's `fractions.Fraction` (zero external dependencies) on finite truncations $\mathbb{C}^{N+2}$ ($N = 1, \dots, 100$) to independently verify:
- $q_n q_m = \delta_{n,m} q_n$, $\|q_n\|_{\mathrm{op}} = 2$, $b q_n = q_n b = b^2 = 0$, $\|b\|_{\mathrm{op}} = 1$;
- multiplicativity, commutativity, and exact coordinate recovery (injectivity) of $T$;
- exact action of $D_N = a^{(N)} - b$, exact minimal polynomial of $D_N^* D_N$ on $\operatorname{span}\{e_1, \sum_{n < N} e_{n+2}\}$, and the exact norm formula $\|a^{(N)} - b\|_{\mathrm{op}}^2 = \frac{2N + 1 + \sqrt{4N + 1}}{2N^2} < \frac{3}{N}$;
- explicit dual separation $f_0(b) = 1$ with $f_0(bx) = 0$.

---

## 5. Scope and Limitations

1. **Approximate-amenability half of Question 8 remains open:** Our counterexample settles Question 8 in the negative for all six pseudo-amenability and pseudo-contractibility classes (`PseudoAmenable`, `BoundedlyPseudoAmenable`, `SequentiallyPseudoAmenable`, `PseudoContractible`, `BoundedlyPseudoContractible`, `SequentiallyPseudoContractible`), since the domain algebra $A = \ell^1(\mathbb{N}, \mathbb{C})$ (pointwise) is sequentially boundedly pseudo-contractible and sequentially boundedly pseudo-amenable. However, $A = \ell^1(\mathbb{N}, \mathbb{C})$ is *not* approximately amenable (Ghahramani–Loy 2004; Zhang 2010, Sec. 2). Whether a continuous non-surjective dense-range homomorphism $T : A \to B$ from an *approximately amenable* (or *approximately contractible*) Banach algebra $A$ necessarily forces $B$ to be approximately amenable remains open.
2. **Other questions in Zhang (2010):** The survey poses 17 numbered open questions overall; Questions 1–7 and 9–17 are not addressed by this work.
3. **Universe polymorphism in definitions:** In the Lean formalization, `PseudoAmenable`, `PseudoContractible`, `ApproximatelyContractible`, `ApproximatelyAmenable`, and `WeakStarApproximatelyAmenable` quantify over index sets $\iota$ and Banach bimodules $X$ in the same universe as $A$ (matching standard Banach-algebra theory where separable/small-net indices live in `Type 0`), while `bAlg_no_left_approx_id`, `bAlg_no_right_approx_id`, and `bAlg_no_approx_diag_any_net` are proved uniformly for directed nets in **any** universe `Type*`.

---

## 6. Reproduction

Run the Lean 4.36 compiler, kernel rechecker (`leanchecker`), and axiom audit from the repository root:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/FORM-21555/dense-range-pseudo-amenability-counterexample/DenseRangePseudoAmenability.lean
```

Run the independent exact-arithmetic verification script:

```bash
python3 submissions/solutions/FORM-21555/dense-range-pseudo-amenability-counterexample/check.py
```

---

## 7. References

1. **Yong Zhang**, *"Solved and unsolved problems in generalized notions of amenability for Banach algebras"*, Banach Center Publications **91** (2010), 441–454. DOI: `10.4064/bc91-0-26`; arXiv:1207.4511.
2. **F. Ghahramani and R. J. Loy**, *"Generalized notions of amenability"*, Journal of Functional Analysis **208** (2004), 229–260.
3. **F. Ghahramani and Y. Zhang**, *"Pseudo-amenable and pseudo-contractible Banach algebras"*, Mathematical Proceedings of the Cambridge Philosophical Society **142** (2007), 111–123.
4. **F. Ghahramani, R. J. Loy, and Y. Zhang**, *"Generalized notions of amenability, II"*, Journal of Functional Analysis **254** (2008), 1776–1810.
5. **B. E. Johnson**, *"Cohomology in Banach Algebras"*, Memoirs of the American Mathematical Society **127** (1972).
6. **F. Naderi and Y. Zhang**, *"Generalized amenability in quantum groups"*, arXiv:2609.17451 (2026).
