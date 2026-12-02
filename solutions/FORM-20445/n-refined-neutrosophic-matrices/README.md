# Complete Resolution of the Four Open Questions of Abobala (2021) on Refined and $n$-Refined Neutrosophic Matrices (`FORM-20445`)

## Problem Statement

In M. Abobala, *"A Review On Recent Developments of Neutrosophic Matrix Theory and Open Problems"* (HAL preprint `hal-03222504`, 2021), Section **Future Research Directions** (pp. 18–19) poses four open questions concerning refined ($n = 2$) and general $n$-refined neutrosophic matrices over the $n$-refined neutrosophic ring $R_n(I) = \{a_0 + a_1 I_1 + \cdots + a_n I_n : a_k \in R\}$ with Smarandache–Abobala indeterminacy multiplication $I_i I_j = I_{\min(i,j)}$ ($1 \le i, j \le n$):

1. **Open Question 1:** How can refined neutrosophic matrices ($n = 2$) be represented by AH-linear transformations? Describe these transformations.
2. **Open Question 2:** How can general $n$-refined neutrosophic matrices be represented by AH-linear transformations? Describe these transformations.
3. **Open Question 3:** Find an algorithm to compute the eigenvalues and eigenvectors of $n$-refined neutrosophic matrices.
4. **Open Question 4:** Determine the necessary and sufficient conditions for the diagonalization of $n$-refined neutrosophic matrices.

We resolve all four open questions completely and unconditionally in Lean 4 (`NRefinedNeutrosophicMatrices.lean`) with an independent exact rational Python verifier (`check.py`), and we also identify and formally refute two false statements in the source survey (Theorem 55(a) on determinant invertibility and Theorem 27 / Example 28 on basis construction), providing their exact corrected theorems.

## Method and Main Results

### 1. Canonical Ring Isomorphism $\Phi_n : R_n(I) \xrightarrow{\sim} R^{n+1}$ (`Section 1`)
Defining multiplication directly from the Smarandache–Abobala law $I_i I_j = I_{\min(i,j)}$ (`indMul`), we prove that Abobala's canonical sequence map (Definition 49),
$$M_0(X) = a_0, \qquad M_j(X) = a_0 + \sum_{k=j}^n a_k \quad (1 \le j \le n),$$
is a ring isomorphism `RefinedRing.canonRingEquiv : RefinedRing R n ≃+* (Fin (n + 1) → R)` for every commutative ring $R$ and every $n \in \mathbb{N}$, with explicit telescoping inverse `RefinedRing.ofCanon`:
$$\Phi_n^{-1}(y_0, \dots, y_n) = y_0 + (y_n - y_0) I_n + \sum_{j=1}^{n-1} (y_j - y_{j+1}) I_j.$$
This recovers Remark 50, Theorem 51, and lifts to a matrix ring isomorphism `matCanonRingEquiv : Matrix α α (RefinedRing R n) ≃+* (Fin (n + 1) → Matrix α α R)` satisfying $\det(X) = \Phi_n^{-1}(\det M_0(X), \dots, \det M_n(X))$ (`det_eq_ofCanon`, Definition 54 & Theorem 55(b),(c)).

### 2. Refutation and Correction of Abobala's Theorem 55(a) (`Section 2`)
Theorem 55(a) of Abobala (2021) asserts that a square $n$-refined neutrosophic matrix $X$ is invertible if and only if $\det X \neq 0$. We formally refute this for every $n \ge 1$, every $m \ge 1$, and every field $F$ (`refutation_theorem55a`): the matrix $X = I_1 \cdot U_m$ satisfies $\det X = I_1 \neq 0$, yet $M_0(X) = 0$ is singular so $X$ is non-invertible ($\det X$ is a nonzero zero-divisor). The exact corrected characterization (`matrix_isUnit_iff_forall_det_ne_zero`) is:
$$X \text{ is invertible} \iff \det X \in (F_n(I))^\times \iff \forall j \in \{0, \dots, n\},\; \det(M_j(X)) \neq 0.$$

### 3. Resolution of Open Questions 1 & 2 (`Section 3`)
For any $R$-modules $V, W$ (finite- or infinite-dimensional), given $(n+1)$ classical $R$-linear maps $g_0, \dots, g_n : V \to W$, we define the **full $n$-refined AH-linear transformation** `RefinedMod.fullAHLinear g : RefinedMod V n →ₗ[RefinedRing R n] RefinedMod W n` acting on canonical components by $G_0 = g_0$ and $G_j = g_0 + \sum_{k=j}^n g_k$ ($1 \le j \le n$):
- For $n = 1$, this recovers Abobala's Theorem 21 verbatim (`fullAHLinear_n1_formula`).
- **Open Question 1 ($n = 2$):** `fullAHLinear_n2_formula` gives the exact explicit refined formula:
  $$f(x_0 + x_1 I_1 + x_2 I_2) = g_0(x_0) + \big[(g_0+g_1+g_2)(x_0+x_1+x_2) - (g_0+g_2)(x_0+x_2)\big] I_1 + \big[(g_0+g_2)(x_0+x_2) - g_0(x_0)\big] I_2.$$
- **Open Question 2 (all $n \in \mathbb{N}$):** Using the orthogonal idempotents $e_j = \Phi_n^{-1}(\delta_j)$ (avoiding the basis gap in Abobala's Theorem 29), `fullAHLinearEquiv` and `every_linearMap_is_unique_fullAHLinear` prove that **every** $R_n(I)$-linear map $T : V_n(I) \to W_n(I)$ is **uniquely** a full $n$-refined AH-linear transformation.
- **Matrix Representation Bijection (`matrix_represents_fullAHLinear_iff`):** $M = A_0 + \sum_{k=1}^n A_k I_k \in M_{q \times p}(R_n(I))$ represents `fullAHLinear g` if and only if $A_k$ is the classical matrix of $g_k$ for every $k \in \{0, \dots, n\}$, and composition corresponds to $n$-refined matrix multiplication (`fullAHLinear_comp`).
- **Refutation & Correction of Theorem 27 / Example 28:** We formally prove (`refutation_theorem27_example28`) that Abobala's 4-vector set $\{l_{11}, l_{22}, l_{12}, l_{21}\} \subset \mathbb{R}^2(I)$ is linearly dependent ($l_{11} + l_{22} - l_{12} - l_{21} = 0$), and construct the genuine rank-$|\iota|$ free $R_n(I)$-basis `RefinedMod.refinedBasis`.

### 4. Resolution of Open Question 3 (`Section 4`)
Over any field $F$, we classify both **regular eigenpairs** ($\forall j, c_j(v) \neq 0$, needed for diagonalization) and **weak eigenpairs** (merely $v \neq 0$):
- **Exact Regular Algorithm (`isRegularEigenpair_iff`, `exists_regularEigenvector_iff_charRoot`, `buildRegularEigenpair`):**
  $$(\exists v \text{ regular},\; X v = \Lambda v) \iff \det(\Lambda I_m - X) = 0 \iff \forall j \in \{0, \dots, n\},\; c_j(\Lambda) \in \operatorname{Spec}_F(M_j(X)).$$
  To compute all regular eigenpairs of $X$: (1) compute the $(n+1)$ canonical matrices $M_0(X), \dots, M_n(X) \in M_m(F)$; (2) compute each classical spectrum $\operatorname{Spec}_F(M_j(X))$ and eigenspaces; (3) combine arbitrary tuples $(\mu_0, \dots, \mu_n) \in \prod_{j=0}^n \operatorname{Spec}_F(M_j(X))$ and $(v_0, \dots, v_n)$ via $\Lambda = \Phi_n^{-1}(\mu)$ and $v = \Phi_n^{-1}(v_0, \dots, v_n)$.
- **Sharp Spectrum Bound (`regular_spectrum_card_sharp`):** $|\operatorname{Spec}_{\mathrm{reg}}(X)| = \prod_{j=0}^n |\operatorname{Spec}_F(M_j(X))| \le m^{n+1}$, with equality attained for every $n \ge 0, m \ge 1$ by $\operatorname{diag}(0, 1, \dots, m-1)$.
- **Weak Spectrum Dichotomy (`exists_weakEigenvector_iff_not_isUnit`, `infinite_weak_eigenvalues`):** $\Lambda$ admits a nonzero eigenvector $v \neq 0$ iff $\det(\Lambda I_m - X)$ is not a unit in $F_n(I)$ iff *at least one* $c_j(\Lambda) \in \operatorname{Spec}_F(M_j(X))$, producing an infinite weak spectrum whenever $F$ is infinite and $n \ge 1$.

### 5. Resolution of Open Question 4 (`Section 5`)
- **Master Necessary & Sufficient Diagonalization Criterion (`isDiagonalizable_refined_iff`, `isDiagonalizable_iff_regular_eigenbasis`):** $X \in M_m(R_n(I))$ is diagonalizable over $R_n(I)$ if and only if **every** canonical component matrix $M_0(X), \dots, M_n(X) \in M_m(R)$ is classically diagonalizable over $R$ (equivalently, over a field $F$, there exists an invertible $P \in GL_m(F_n(I))$ whose columns are regular eigenvectors of $X$). Constructively, $P = \Phi_n^{-1}(P_0, \dots, P_n)$ and $D = \Phi_n^{-1}(D_0, \dots, D_n)$.
- **Componentwise Diagonalizability Fails in Both Directions (`componentwise_diag_not_sufficient`, `componentwise_diag_not_necessary`):** For every $n \ge 1$, explicit $2 \times 2$ matrices over $\mathbb{Q}_n(I)$ prove that individual diagonalizability of $A_0, \dots, A_n$ is **neither sufficient nor necessary** for diagonalizability of $X = A_0 + \sum_{k=1}^n A_k I_k$.
- **Non-Uniqueness of Diagonal Form Up to Permutation (`diagonal_form_nonunique`):** For every $n \ge 1$, $\operatorname{diag}(0, 1)$ is similar over $\mathbb{Q}_n(I)$ to $\operatorname{diag}(I_n, 1 - I_n)$, whose diagonal entries are disjoint from $\{0, 1\}$.
- **Real Symmetric Spectral Theorem & Cayley–Hamilton (`real_symmetric_orthogonally_diagonalizable`, `cayley_hamilton_refined`):** Every symmetric $X \in M_m(\mathbb{R}_n(I))$ is orthogonally diagonalizable over $\mathbb{R}_n(I)$, and every $X \in M_m(R_n(I))$ satisfies its characteristic polynomial.

## Limitations and Scope

- The formalization targets the standard Smarandache–Abobala $n$-refined neutrosophic ring with idempotent-minimum law $I_i I_j = I_{\min(i,j)}$ as explicitly defined in Abobala (2021), Definitions 44–54 and Remark 50. Alternative variants introduced in later literature—such as $n$-cyclic refined neutrosophic rings ($I_i I_j = I_{(i+j) \bmod n}$)—have a different algebraic structure and are outside the scope of the four questions posed in `FORM-20445`.
- Because $R_n(I) \cong R^{n+1}$ contains zero divisors for $n \ge 1$, the eigenvalue problem splits into regular eigenpairs (matching $\det(\Lambda I - X) = 0$) and weak eigenpairs (matching non-unit $\det(\Lambda I - X)$); both are completely characterized in Section 4.

## Reproduction

All proofs and checks are deterministic and self-contained:

```bash
# 1. Verify the Lean 4 proof (complete kernel-checked proof, standard axioms only):
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  solutions/FORM-20445/n-refined-neutrosophic-matrices/NRefinedNeutrosophicMatrices.lean

# 2. Run the independent stdlib-only exact rational (Fraction) verifier:
python3 solutions/FORM-20445/n-refined-neutrosophic-matrices/check.py
```

## References

1. M. Abobala, *"A Review On Recent Developments of Neutrosophic Matrix Theory and Open Problems"*, HAL preprint `hal-03222504`, 2021.
2. M. Abobala, *"On Some Algebraic Properties of $n$-Refined Neutrosophic Elements and $n$-Refined Neutrosophic Linear Equations"*, Mathematical Problems in Engineering, Hindawi, 2021.
3. M. Abobala, *"On the Representation of Neutrosophic Matrices by Neutrosophic Linear Transformations"*, Journal of Mathematics, Hindawi, 2021.
4. F. Smarandache and M. Abobala, *"$n$-Refined Neutrosophic Rings"*, International Journal of Neutrosophic Science, Vol. 6, pp. 83–90, 2020.
5. F. Smarandache, *"Refined Literal Indeterminacy and the Multiplication Law of Sub-Indeterminacies"*, Neutrosophic Sets and Systems, Vol. 9, 2015.
