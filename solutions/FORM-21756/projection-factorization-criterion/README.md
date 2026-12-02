# Exact Spectral Characterization and Constructive Bézout–Euclidean Lifting for Factorization by Projection in Dual Quaternions, Dual Split Quaternions, and Twisted Dual Algebras

**Problem ID:** `FORM-21756`  
**Target Open Question:** Section 6.5 (Equation (11)) of Zijia Li, Daniel F. Scharler, and Hans-Peter Schröcker, *"Factorization results for left polynomials in some associative real algebras: State of the art, applications, and open questions"*, *Journal of Computational and Applied Mathematics* **349** (2019), 508–522 ([arXiv:1803.06194](https://arxiv.org/abs/1803.06194)).

---

## 1. Problem Statement

Let $C(t) = A(t) + B(t)\varepsilon \in \mathbb{DH}[t]$ (respectively $\mathbb{DS}[t]$ or a degenerate Clifford algebra $C\ell_{(p,q,1)}[t] = C\ell_{(p,q,0)}[t] \oplus C\ell_{(p,q,0)}[t]\varepsilon$) be a monic left polynomial of degree $n$ whose primal part factors into monic linear factors

$$A(t) = (t - a_0)(t - a_1)\cdots(t - a_{n-1}) \in D[t],$$

with dual perturbation $\deg B < n$. Importantly, $C(t)$ need **not** be a motion polynomial (i.e. its norm polynomial $\nu(C)$ need not lie in $\mathbb{R}[t]$).

In Section 6.5 (Eq. (11)) of Li–Scharler–Schröcker (2019), the authors propose **factorization by projection**: lift the primal factorization to

$$C(t) = \prod_{i=0}^{n-1} (t - a_i - b_i\varepsilon), \qquad b_0, \dots, b_{n-1} \in D.$$

Expanding the dual part yields a square linear system for $(b_0, \dots, b_{n-1}) \in D^n$:

$$L_\alpha(b_0, \dots, b_{n-1}) := \sum_{i=0}^{n-1} L_i(t)\, b_i\, \alpha(R_i(t)) = -B(t),$$

where $L_i(t) = \prod_{j < i}(t - a_j)$, $R_i(t) = \prod_{j > i}(t - a_j)$, and $\alpha : D \to D$ is the twisting algebra endomorphism satisfying $\varepsilon a = \alpha(a)\varepsilon$ ($\alpha = \mathrm{id}$ for $\mathbb{DH}$, $\mathbb{DS}$, even Clifford subalgebras $C\ell_{(p,q,1)}^+$, and matrix dual rings $M_m(k)[\varepsilon]$; $\alpha =$ grade involution for full degenerate Clifford algebras $C\ell_{(p,q,1)}$).

The authors explicitly ask for:

> *"sufficient criteria for existence of factorizations, that is, solvability of the system of linear equations arising from (11)"* (Section 6.5, p. 520).

---

## 2. Main Results

We give a complete algebraic and spectral resolution of the solvability of the Eq. (11) lifting system, formally verified in Lean 4.36 ([ProjectionFactorization.lean](ProjectionFactorization.lean)) with zero `sorry`s and standard axioms only.

### Theorem A (Two-Block Twisted Noncommutative Sylvester Lemma)
Let $k$ be any commutative ring, $D$ any associative unital $k$-algebra, and $A_1, A_2 \in D[t]$ monic left polynomials of degrees $d_1, d_2$. Suppose there exist $\tilde{A}_1, \tilde{A}_2 \in D[t]$ and central polynomials $M_1, M_2 \in k[t]$ such that $A_1 \tilde{A}_1 = M_1$, $\tilde{A}_2 A_2 = A_2 \tilde{A}_2 = M_2$ (under the canonical central map $k[t] \to D[t]$), and $M_1, M_2$ are coprime in $k[t]$ ($p M_1 + q M_2 = 1$). Then the Sylvester map

$$(U, V) \longmapsto U A_2 + A_1 V, \qquad D[t]_{<d_1} \times D[t]_{<d_2} \longrightarrow D[t]_{<d_1+d_2}$$

is **bijective**, with explicit constructive inverse given by noncommutative right monic division:

$$\tilde{A}_1 p B = G A_2 + V \quad (\deg V < d_2), \qquad U = A_1 G + B q \tilde{A}_2.$$

### Theorem B (General Constructive Sufficiency & Unique Lifting for Twisted Dual Algebras)
Let $k$ be any commutative ring, $D$ any nontrivial associative $k$-algebra, and $\alpha : D \to_{\mathrm{alg}[k]} D$ any $k$-algebra endomorphism. Let $a_0, \dots, a_{n-1} \in D$, and suppose there exist central annihilating polynomials $m_0, \dots, m_{n-1} \in k[t]$ with $m_i(a_i) = 0$ that are **pairwise coprime** in $k[t]$. Then:
1. The Eq. (11) twisted lifting operator $L_\alpha : D^n \to D[t]_{<n}$ is **bijective**.
2. Every dual perturbation $C(t) = \prod_{i=0}^{n-1}(t - a_i) + B(t)\varepsilon \in D_\alpha[\varepsilon][t]$ with $\deg B < n$ (including all non-motion polynomials) admits a **unique** lifted factorization $\prod_{i=0}^{n-1}(t - a_i - b_i\varepsilon)$, computed constructively by recursively applying Theorem A.

In particular, this applies simultaneously to $\mathbb{DH}[t]$ (with $m_i(t) = \nu(t - a_i) \in \mathbb{R}[t]$), $\mathbb{DS}[t]$ (with $m_i(t) = \nu(t - a_i) \in \mathbb{R}[t]$), dual matrix rings $M_m(k)[\varepsilon][t]$ (with $m_i(t) = \chi_{a_i}(t)$), and all degenerate Clifford algebras $C\ell_{(p,q,1)}[t]$ with grade involution $\alpha$ (because $\alpha$ fixes the center $\mathbb{R}$, so $m_i(\alpha(a_i)) = \alpha(m_i(a_i)) = 0$).

### Theorem C (Matrix Cokernel Obstruction & Exact Non-Adjacent Necessity)
Let $K$ be any field, $D = M_m(K)$, and $\alpha = \mathrm{id}$. If there exist indices $0 \le p < q < n$ (adjacent **or non-adjacent**), a scalar $\lambda \in K$, and nonzero vectors $v, w \in K^m$ such that $v^\top a_p = \lambda v^\top$ and $a_q w = \lambda w$, then:
1. On the sub-block $a_{\mathrm{mid}} = (a_p, a_{p+1}, \dots, a_q)$, the nonzero linear functional $\Lambda(P) := v^\top P(\lambda) w$ vanishes identically on the image of $L_{\mathrm{mid}}$.
2. By equal finite dimension $(q - p + 1)m^2$, $L_{\mathrm{mid}}$ admits a nonzero kernel element $b_{\mathrm{mid}}$, which pads by zeros outside $[p, q]$ to a **nonzero kernel element** of the full operator $L$.
3. Consequently, $L$ is neither injective nor surjective.

### Theorem D (Exact Necessary and Sufficient Spectral Criterion for $\mathbb{DH}[t]$ and $\mathbb{DS}[t]$)
For any primal roots $a_0, \dots, a_{n-1} \in \mathbb{H}$ (respectively $\mathbb{S}$), the Eq. (11) projection lifting system is **bijective** (uniquely solvable for every dual part $B$ with $\deg B < n$) **if and only if** the real norm polynomials

$$\nu(t - a_i) = t^2 - 2\operatorname{re}(a_i)t + \nu(a_i) \in \mathbb{R}[t] \qquad (0 \le i < n)$$

are **pairwise coprime** in $\mathbb{R}[t]$.

Equivalently:
- For $\mathbb{DH}[t]$, bijectivity holds $\iff$ no two primal roots $a_p, a_q$ ($p < q$) are conjugate in $\mathbb{H}$ (equivalently, $\nu(t - a_p)$ and $\nu(t - a_q)$ share no complex root, i.e., do not have the same real part and norm).
- For $\mathbb{DS}[t] \cong M_2(\mathbb{R})[\varepsilon][t]$, bijectivity holds $\iff$ no two primal roots $a_p, a_q$ ($p < q$) share a complex eigenvalue (equivalently $\gcd(\nu(t - a_p), \nu(t - a_q)) = 1$ in $\mathbb{R}[t]$).

---

## 3. Proof Method & Concrete Applications

### Constructive Algorithm & Proof Architecture
1. **Recursive Splitting (`liftingList`)**: Writing $a = a_0 :: a_{\mathrm{rest}}$ and $b = b_0 :: b_{\mathrm{rest}}$, the lifting operator obeys the exact two-block identity
   $$L_\alpha(a_0 :: a_{\mathrm{rest}};\, b_0 :: b_{\mathrm{rest}}) = b_0\,\alpha(A_{\mathrm{rest}}) + (t - a_0)\,L_\alpha(a_{\mathrm{rest}};\, b_{\mathrm{rest}}).$$
   Two-sided central factorization of $m_i(t)$ by $(t - a_i)$ (proved directly via telescoping sums for $t^r - a^r$) yields two-sided adjoints $\tilde{A}_1$ for $t - a_0$ and $\tilde{A}_2$ (reversed product) for $\alpha(A_{\mathrm{rest}})$. Theorem A then solves uniquely for $b_0$ and the reduced dual part $V = L_\alpha(a_{\mathrm{rest}};\, b_{\mathrm{rest}})$ using a single central Bézout identity in $k[t]$ and one noncommutative right monic division in $D[t]$.
2. **Exact Spectral Descent ($\mathbb{H}, \mathbb{S} \hookrightarrow M_2(\mathbb{C})$)**: If $\nu(t - a_p)$ and $\nu(t - a_q)$ are not coprime in $\mathbb{R}[t]$, an elementary quadratic elimination (requiring no complex analysis) produces a common root $\lambda \in \mathbb{C}$, hence left and right nullvectors $v, w \in \mathbb{C}^2$ of $\lambda I - \rho(a_p)$ and $\lambda I - \rho(a_q)$. Theorem C yields a nonzero complex kernel tuple $b_{\mathbb{C}} \in M_2(\mathbb{C})^n$. Using the unique real/imaginary splitting $M = \rho(h_1) + i\rho(h_2)$ of $M_2(\mathbb{C})$ over $\rho(\mathbb{H})$ (and entrywise real/imaginary splitting over $\mathbb{S} \cong M_2(\mathbb{R})$), at least one of $b_1, b_2$ is a nonzero kernel tuple over $\mathbb{H}$ (resp. $\mathbb{S}$).

### Concrete Examples & Verification Highlights
- **Non-Motion Cubic Lifting in $\mathbb{DH}[t]$**: For primal roots $(a_0, a_1, a_2) = (\mathbf{i}, 1+\mathbf{j}, 2\mathbf{k})$ (pairwise coprime norms $t^2+1, t^2-2t+2, t^2+4$) and non-motion dual part $B(t) = (1+\mathbf{i}) + (\mathbf{j}-2\mathbf{k})t + (3+\mathbf{i}+\mathbf{k})t^2$ ($\nu(C) \notin \mathbb{R}[t]$), the Bézout–Euclidean algorithm computes the exact unique lift:
  $$b_0 = \tfrac{1}{15}(2, 4, 6, -8),\quad b_1 = \tfrac{1}{30}(-3, -67, 15, -1),\quad b_2 = \tfrac{1}{30}(-91, 29, -27, -13).$$
- **Example 7 of Li–Scharler–Schröcker (`example7_no_factorization`)**: $C(t) = t^2 + \varepsilon \in \mathbb{DH}[t]$ has **no** monic linear factorization at all — the unique primal roots are $a_0 = a_1 = 0$, and the cokernel obstruction yields $L(b_0, b_1) = (b_0 + b_1)t$, which has zero constant term and cannot match $B = -1$.
- **Example 8 Exact Sign Observation & Obstruction (`example8_printed_order_no_lift`)**: Direct expansion of the printed factors $(t - \mathbf{k} + \varepsilon(a\mathbf{i} + (b-1)\mathbf{j}))(t + \mathbf{k} - \varepsilon(a\mathbf{i} + b\mathbf{j}))$ gives $t^2 + 1 - \varepsilon(\mathbf{j}t + \mathbf{i})$ rather than the printed $t^2 + 1 - \varepsilon(\mathbf{j}t - \mathbf{i})$. Moreover, our cokernel functional at $\lambda = i$ proves that the primal ordering $(t - \mathbf{k})(t + \mathbf{k})$ **cannot** lift $B = \mathbf{i} - \mathbf{j}t$ for any $(b_0, b_1) \in \mathbb{H}^2$, whereas swapping the primal factors to $(t + \mathbf{k})(t - \mathbf{k})$ gives the exact 2-parameter family $(t + \mathbf{k} + \varepsilon(a\mathbf{i} + (b-1)\mathbf{j}))(t - \mathbf{k} - \varepsilon(a\mathbf{i} + b\mathbf{j})) = t^2 + 1 - \varepsilon(\mathbf{j}t - \mathbf{i})$.
- **Non-Adjacent Conjugate Obstruction (`nonAdjacent_conjugate_kernel`)**: For $(a_0, a_1, a_2) = (\mathbf{i}, 1+\mathbf{j}, \mathbf{i})$, even though the conjugate roots are separated by $1+\mathbf{j}$, $L$ has rank $10 < 12$ with explicit integer kernel witness $b_0 = 1 - \mathbf{i} - \mathbf{j},\; b_1 = 0,\; b_2 = -(1 - \mathbf{i} - \mathbf{j})$.
- **Non-Simple Algebra Caveat (`nonSimple_product_bijective`)**: In $D = \mathbb{R} \times \mathbb{R} \cong C\ell_{(1,0,0)}$, $a_0 = (1, 0)$ and $a_1 = (0, 1)$ share the identical minimal polynomial $t(t - 1)$, yet $L$ is bijective because eigenvalues are disjoint on each simple factor $\mathbb{R}$. This shows precisely why simplicity of $D$ is essential for the necessity direction of Theorem D; for finite semisimple products $\prod_r D_r$, the exact criterion is factorwise pairwise coprimality.

---

## 4. Scope and Limitations

- **Targeted Question:** Li–Scharler–Schröcker (2019) Section 6 presents five distinct open problem areas (Sections 6.1–6.5). This work resolves the Section 6.5 (Eq. (11)) linear solvability criterion for factorization by projection when the primal part factors as $A(t) = \prod_{i=0}^{n-1}(t - a_i)$ with $\deg B < n$. It does not address the unrelated open questions in Sections 6.1–6.4 (e.g., general non-Euclidean factorizations over $C\ell_{(p,q,0)}$ without a primal factorization).
- **Singular Systems (Specific vs. Universal $B$):** Theorem D characterizes when the Eq. (11) operator $L$ is *bijective* (solvable for *every* dual part $B$ of degree $< n$). When two norm polynomials fail to be coprime, $L$ is singular (rank $< 4n$), so a *specific* dual part $B$ may still admit an infinite affine family of lifts (as in Examples 8 and 9) if and only if $B$ lies in the image of $L$ (satisfying all cokernel annihilators such as $\Lambda(B) = 0$). Also, when a primal polynomial $A(t)$ admits *multiple* distinct factorizations (e.g. $t^2 + 1 = (t - \mathbf{k})(t + \mathbf{k}) = (t + \mathbf{k})(t - \mathbf{k})$), one primal ordering can be obstructed while another lifts $B$, as demonstrated in Example 8 above.
- **Twisted Necessity:** Theorem B establishes full sufficiency for arbitrary twisted algebras $D_\alpha[\varepsilon]$ (including all $C\ell_{(p,q,1)}$ with grade involution $\alpha$), whereas Theorem C and Theorem D establish necessity for the untwisted case $\alpha = \mathrm{id}$ ($\mathbb{DH}$, $\mathbb{DS}$, $C\ell_{(p,q,1)}^+$, $M_m(K)[\varepsilon]$). Extending necessity to non-simple or non-trivially twisted Clifford algebras $C\ell_{(p,q,1)}$ decomposes according to the Wedderburn–Artin simple blocks and the action of $\alpha$ on their central spectra.

---

## 5. Verification and Reproduction

### Lean 4 Formal Proof
Verify [ProjectionFactorization.lean](ProjectionFactorization.lean) (Lean 4.36.0 + Mathlib, zero `sorry`, zero custom axioms, kernel-rechecked via `leanchecker`):

```bash
python3 /path/to/unsolved-science/tools/lean_check.py --require-compile ProjectionFactorization.lean
```

### Exact Rational Verification Script
Run the pure-stdlib Python exact arithmetic verification script [check.py](check.py), which executes the constructive Bézout–Euclidean lifting algorithm on a non-motion cubic in $\mathbb{DH}[t]$, a twisted degenerate Clifford quadratic in $C\ell_{(0,2,1)}[t]$, a dual split-quaternion quadratic in $\mathbb{DS}[t]$, Examples 7–9, the non-adjacent conjugate kernel, and the $C\ell_{(1,0,0)} \cong \mathbb{R}\times\mathbb{R}$ caveat:

```bash
python3 check.py
```

---

## 6. References

1. Z. Li, D. F. Scharler, and H.-P. Schröcker, *"Factorization results for left polynomials in some associative real algebras: State of the art, applications, and open questions"*, *Journal of Computational and Applied Mathematics* **349** (2019), 508–522. DOI: [10.1016/j.cam.2018.09.045](https://doi.org/10.1016/j.cam.2018.09.045), [arXiv:1803.06194](https://arxiv.org/abs/1803.06194).
2. G. Hegedüs, J. Schicho, and H.-P. Schröcker, *"Factorization of rational curves in the Study quadric and revolute linkages"*, *Mechanism and Machine Theory* **69** (2013), 142–152.
3. Z. Li, J. Schicho, and H.-P. Schröcker, *"Factorization of motion polynomials"*, *Journal of Symbolic Computation* **92** (2019), 190–202.
4. Z. Li, D. F. Scharler, and H.-P. Schröcker, *"Factorization of split quaternion polynomials"*, *Journal of Symbolic Computation* **95** (2019), 159–171.
5. W. E. Roth, *"The equations $AX - YB = C$ and $AX - XB = C$ in matrices"*, *Proceedings of the American Mathematical Society* **3** (1952), 392–396.
