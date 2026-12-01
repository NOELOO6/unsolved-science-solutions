# Exact Vector-Coordinate Sum-of-Squares Degree 8 for the Mutually Unbiased Bases Counting Bound

## Abstract

In $\mathbb{C}^d$ ($d \ge 2$), at most $d + 1$ mutually unbiased bases (MUBs) can exist, yet determining the tight threshold in non-prime-power dimensions—starting with $d = 6$, where the existence of $4$ through $7$ MUBs is open—remains a central problem in quantum information theory. In *Randomstrasse101: Open Problems of 2025* (Problem 23, Entry 11, [arXiv:2603.29571](https://arxiv.org/html/2603.29571v1)), Bandeira et al. asked whether low-degree vector-coordinate Sum-of-Squares (SoS) relaxations detect the counting bound $m \le d + 1$. Shreyhaan Sarkar ([arXiv:2606.13903](https://arxiv.org/html/2606.13903v1)) answered the stated degree-$4$ question in the negative for both vector-coordinate formulations using independent Haar-random bases, while proving a degree-$4$ counting refutation in centered *projector* coordinates.

We determine the **exact** refutation degree in vector coordinates: for every $d \ge 2$ and every $m > d + 1$, the first SoS degree refuting $m$ proposed MUBs in $\mathbb{C}^d$ is **eight**, for **both** vector-coordinate formulations (the quartic overlap-equality system $|x^* y|^2 = 1/d$ and the $2 \times 2$ Hermitian PSD matrix-localizer system $H(x^* y) \succeq 0$).

First, we extend the independent Haar $U(d)$ moment construction through **degree $7$** for both formulations and arbitrary $m$. For the matrix-localizer tests, decomposing degree-$\le 2$ coordinate polynomials by independent scalar-phase charges and applying Schur's lemma to the irreducible adjoint representation of $U(d)$ on traceless $d \times d$ matrices yields the exact operator norm $\|P_L(c\,\cdot)|_L\| = 1/\sqrt{d}$ for all $d \ge 2$ (including $d = 2$). In particular, $7$ proposed MUBs in $\mathbb{C}^6$ survive both relaxations through degree $7$. Second, at **degree $8$**, tracking polynomial degrees in the symmetric-tensor frame-potential identity on $\operatorname{Sym}^2(\mathbb{C}^d)$ produces an explicit degree-$8$ equality SoS refutation for every $m > d + 1$. Third, we prove that every feasible normalized degree-$8$ moment functional for the $2 \times 2$ Hermitian PSD formulation is forced to satisfy all degree-$8$ overlap equalities, and we establish Archimedean interiority of $1$ in the truncated degree-$8$ cone to eliminate duality gaps and yield an **actual** degree-$8$ SoS refutation for the matrix formulation as well.

This solution is submitted to Unsolved Science as [PR #3033](https://github.com/Okidoki9903/unsolved-science/pull/3033) (open; only a spec audit currently exists on `main`). The counting obstruction applies strictly to $m > d + 1$; refuting $m \le d + 1$ (such as $4$ or $7$ MUBs in $\mathbb{C}^6$) remains open.

---

## 1. Introduction, Prior Work, and Degree Thresholds

Two orthonormal bases $\{u_1, \dots, u_d\}$ and $\{v_1, \dots, v_d\}$ of $\mathbb{C}^d$ are **mutually unbiased** if $|u_a^* v_b|^2 = 1/d$ for all $a, b \in \{1, \dots, d\}$. A family of $m$ pairwise mutually unbiased bases is encoded naturally either by rank-$1$ projectors $P_v = v v^*$ or directly by the $m$ unitary matrices $U^{(1)}, \dots, U^{(m)} \in U(d)$ whose columns are the basis vectors.

| Formulation / hierarchy | Variables | Known / established SoS refutation threshold for $m > d + 1$ | Reference |
| :--- | :--- | :--- | :--- |
| Centered projector coordinates | Rank-$1$ projectors | Refutes $m > d + 1$ at **degree $4$** | Sarkar [2] |
| Vector coordinates (equality system) | Unitary columns, $\lvert x^* y \rvert^2 = 1/d$ | Feasible through degree $4$ (Sarkar [2]); **feasible through degree $7$ (all $m$), first refuted at exact degree $8$ ($m > d + 1$)** | **This work** ([PR #3033](https://github.com/Okidoki9903/unsolved-science/pull/3033)) |
| Vector coordinates ($2 \times 2$ PSD localizer) | Unitary columns, $H(x^* y) \succeq 0$ | Feasible through degree $4$ (Sarkar [2]); **feasible through degree $7$ (all $m$), first refuted at exact degree $8$ ($m > d + 1$)** | **This work** ([PR #3033](https://github.com/Okidoki9903/unsolved-science/pull/3033)) |
| Noncommutative polynomial optimization | Noncommutative operators | Distinct noncommutative hierarchy (not vector-coordinate commutative SoS) | Gribling–Polak [3] |

**Main Theorem.** *Let $d \ge 2$ be any integer.*
1. *(Degree-$7$ Feasibility.) For every integer $m \ge 1$, the independent Haar product measure on $U(d)^m$ induces a feasible normalized degree-$7$ moment functional for both the vector-coordinate equality system and the $2 \times 2$ Hermitian PSD matrix-localizer system. In particular, neither relaxation can refute any number of proposed MUBs (including $m = 7$ in $d = 6$) at degree $\le 7$.*
2. *(Exact Degree-$8$ Refutation.) For every $m > d + 1$, both vector-coordinate systems admit an exact degree-$8$ Sum-of-Squares refutation of $-1$.*

---

## 2. Vector-Coordinate Formulations and Degree Conventions

The real variables are the real and imaginary parts of the entries of $m$ square $d \times d$ complex matrices $U^{(1)}, \dots, U^{(m)}$ ($2md^2$ real variables in total); complex polynomials abbreviate pairs of real-coordinate polynomials. In both vector-coordinate formulations from Randomstrasse101 Problem 23 [1], column orthonormality is imposed entrywise as quadratic equations:

$$(U^{(\alpha)})^* U^{(\alpha)} = I_d \qquad (\alpha = 1, \dots, m),$$

meaning the real and imaginary parts of each entry of $(U^{(\alpha)})^* U^{(\alpha)} - I_d$ vanish.

For each column $x = U^{(\alpha)} e_a$ of one basis and $y = U^{(\beta)} e_b$ of another ($\alpha \neq \beta$), set

$$c := x^* y, \qquad \tau := \frac{1}{\sqrt{d}}.$$

The two systems differ in how they encode mutual unbiasedness:
1. **Equality formulation:** imposes the quartic real polynomial equations $|c|^2 - \tau^2 = 0$ for all cross-basis column pairs $(x, y)$.
2. **Matrix-inequality formulation:** replaces the quartic equalities by the quadratic $2 \times 2$ Hermitian positive semidefinite (PSD) matrix inequalities

$$H(c) := \begin{pmatrix} \tau & c \\ \bar{c} & \tau \end{pmatrix} \succeq 0$$

for all cross-basis column pairs $(x, y)$. (On actual unitary matrices, $H(c) \succeq 0 \iff |c|^2 \le \tau^2$, and summing $|x^* U^{(\beta)} e_b|^2 = \|x\|^2 = 1 = d\tau^2$ over $b = 1, \dots, d$ forces $|c|^2 = \tau^2$.)

### Degree-$D$ SoS Cone and Dual Moment Functional

At degree budget $D$, the SoS cone bounds each additive term separately:
- **Ordinary squares:** $|f|^2 = (\operatorname{Re} f)^2 + (\operatorname{Im} f)^2$ with $\deg f \le \lfloor D/2 \rfloor$;
- **Equality ideal multiples:** $q \cdot h$ with $\deg q + \deg h \le D$ for each defining real polynomial equality $h = 0$ (so $\deg q \le D - 2$ for column equations, and $\deg q \le D - 4$ for quartic cross-overlap equalities in the equality system);
- **Matrix-localizer terms:** $v^* H(c) v$ for complex polynomial test vectors $v = (f_1, f_2)^T$ with $\deg f_1, \deg f_2 \le \lfloor (D - 2)/2 \rfloor$ (so $\deg v \le 2$ for $D \in \{6, 7\}$, and $\deg v \le 3$ for $D = 8$).

Dually, a **normalized degree-$D$ moment functional** $E$ is a linear functional on real polynomials of degree $\le D$ (extended $\mathbb{C}$-linearly to complex polynomials) with $E[1] = 1$ that is nonnegative on all allowed squares and matrix-localizer terms and vanishes on all allowed equality multiples.

---

## 3. Degree-7 Feasibility Lower Bound from Independent Haar Bases

Let $U^{(1)}, \dots, U^{(m)}$ be independent Haar-distributed random matrices in $U(d)$, and define $E[p] := \mathbb{E}[p(U^{(1)}, \dots, U^{(m)})]$. Because $E$ is the expectation of a probability measure supported on $U(d)^m$, $E[1] = 1$, $E[|f|^2] \ge 0$ for all polynomials $f$, and all column equations $(U^{(\alpha)})^* U^{(\alpha)} = I_d$ vanish identically.

### Theorem 1A (Degree-7 Equality Feasibility)

*For every $d \ge 2$ and $m \ge 1$, the independent Haar expectation $E$ satisfies $E[q \cdot (|c|^2 - 1/d)] = 0$ for every cross-basis overlap $c = x^* y$ and every polynomial $q$ of degree at most $3$. Thus $E$ is feasible for the equality system through degree $7$.*

**Proof.** Let $U, V$ denote the two distinct bases containing columns $x, y$, and set $g := |c|^2 - 1/d$. Conditional on $U$, the column $y$ of $V$ is uniformly distributed on the unit sphere $S^{2d-1} \subset \mathbb{C}^d$, so $\mathbb{E}[|x^* y|^2 \mid U] = \|x\|^2 / d = 1/d$; symmetrically $\mathbb{E}[|x^* y|^2 \mid V] = 1/d$. Hence $\mathbb{E}[g \mid U] = \mathbb{E}[g \mid V] = 0$.

Now let $q$ be any coordinate monomial of degree $\le 3$:
- **Odd degree ($\deg q \in \{1, 3\}$):** Simultaneous sign negation $U^{(\alpha)} \mapsto -U^{(\alpha)}$ preserves product Haar measure and fixes $g$, while negating $q$, so $\mathbb{E}[q g] = 0$.
- **Degree $0$:** $\mathbb{E}[g] = 0$.
- **Degree $2$:** Independent scalar phase rotations $U^{(\alpha)} \mapsto e^{i\theta_\alpha} U^{(\alpha)}$ preserve product Haar measure and fix $g = |x^* y|^2$. Any degree-$2$ monomial whose net phase (unconjugated minus conjugated entries) is nonzero in at least one basis averages to $0$ under the independent phase rotations. The remaining zero-charge degree-$2$ monomials must pair one unconjugated entry and one conjugated entry from the **same** basis $W$. If $W \in \{U, V\}$, conditioning on $W$ gives $\mathbb{E}[q(W) g] = \mathbb{E}[q(W)\,\mathbb{E}[g \mid W]] = 0$; if $W \notin \{U, V\}$, independence of $W$ from $(U, V)$ gives $\mathbb{E}[q(W) g] = \mathbb{E}[q(W)]\,\mathbb{E}[g] = 0$. $\square$

### Theorem 1B (Degree-7 Matrix-Localizer Feasibility via Exact Multiplier Norm)

Let $L$ be the finite-dimensional complex Hilbert space of coordinate polynomials of degree at most $2$, restricted to $U(d)^m$ and equipped with the product-Haar $L^2$ inner product $\langle f_1, f_2 \rangle := \mathbb{E}[\bar{f}_1 f_2]$. Let $P_L : L^2(U(d)^m) \to L$ denote orthogonal projection onto $L$.

### Proposition 1 (Exact Quadratic Multiplier Operator Norm)

*For every $d \ge 2$, every $m \ge 2$, and every cross-basis inner product $c = x^* y$,*

$$\big\|P_L(c\,\cdot)\big|_L\big\|_{L \to L} = \frac{1}{\sqrt{d}}.$$

**Consequence for degree-$6$ and degree-$7$ matrix localizers:** For every test vector $v = (f_1, f_2)^T \in L^2$ (covering all allowed matrix localizers of degrees $6$ and $7$), Cauchy–Schwarz and $2ab \le a^2 + b^2$ give

$$\mathbb{E}[v^* H(c) v] = \tau(\|f_1\|_2^2 + \|f_2\|_2^2) + 2\operatorname{Re}\langle f_1, P_L(c f_2) \rangle \ge \tau(\|f_1\|_2^2 + \|f_2\|_2^2) - 2\tau\|f_1\|_2 \|f_2\|_2 = \tau(\|f_1\|_2 - \|f_2\|_2)^2 \ge 0.$$

**Proof of Proposition 1.** Write $U, V$ for the two distinguished bases and $x = U e_a$, $y = V e_b$, so $c = \sum_{k=1}^d \bar{U}_{ka} V_{kb}$.

#### Step 1: Decomposition by Independent Scalar Phases

Assign to each coordinate monomial its **charge vector** $r = (r_1, \dots, r_m) \in \mathbb{Z}^m$, where $r_\alpha$ counts unconjugated entries of $U^{(\alpha)}$ minus conjugated entries of $U^{(\alpha)}$. Under independent scalar phase rotations $U^{(\alpha)} \mapsto e^{i\theta_\alpha} U^{(\alpha)}$, distinct charge sectors $L_r \subset L$ are pairwise orthogonal in $L^2$. Multiplication by $c = x^* y$ shifts the charge vector by $s := (-1, +1)$ on the $(U, V)$ coordinates and $0$ on all other bases, and $P_L$ preserves each charge sector. Hence it suffices to bound $\|P_L(c\,\cdot)|_{L_r}\| \le 1/\sqrt{d}$ separately for every charge $r$ such that both $L_r$ and $L_{r + s}$ are nonzero.

Every nonzero charge $r$ realized by a degree-$\le 2$ monomial has $\|r\|_1 \in \{1, 2\}$, and its monomials depend *only* on the bases $\alpha$ with $r_\alpha \neq 0$. Consider first the case where **both** $r \neq 0$ and $r + s \neq 0$:
- At least one of the four integers $r_U, r_V, r_U - 1, r_V + 1$ must vanish. Indeed, if all four were nonzero, then $\|r\|_1 \le 2$ and $\|r + s\|_1 \le 2$ would force $r_U, r_V, r_U - 1, r_V + 1 \in \{-1, +1\}$, which is impossible since $a \in \{-1, 1\}$ and $a - 1 \in \{-1, 1\}$ has no integer solution (certified in [MubDegree.lean](MubDegree.lean), theorem `shifted_charge`).
- If $r_U = 0$ (resp. $r_V = 0$), every $f \in L_r$ is independent of $U$ (resp. $V$). Conditioning on all bases other than $U$ (resp. $V$) gives $\mathbb{E}[|c|^2 \mid \text{other bases}] = 1/d$, so $\|P_L(c f)\|_2 \le \|c f\|_2 = \|f\|_2 / \sqrt{d}$.
- If $(r + s)_U = 0$ or $(r + s)_V = 0$, taking the adjoint $P_{L_r}(\bar{c}\,\cdot)|_{L_{r + s}}$ places the omitted distinguished basis on the input side and yields the identical norm bound $1/\sqrt{d}$.

It remains only to bound the **input charge-$0$** block $L_0 \to L_s$, since the **output charge-$0$** block $L_{-s} \to L_0$ is the adjoint of $L_0 \to L_{-s}$ with $\bar{c} = y^* x$ (symmetric under swapping $U \leftrightarrow V$).

#### Step 2: Zero-Charge Input and the Irreducible Adjoint Representation of $U(d)$

Every polynomial in $L_0$ decomposes orthogonally as

$$L_0 = \mathbb{C}\cdot 1 \;\oplus\; \mathcal{H}_U^{(0)} \;\oplus\; \mathcal{H}_V^{(0)} \;\oplus\; \bigoplus_{W \neq U, V} \mathcal{H}_W^{(0)},$$

where $\mathcal{H}_W^{(0)}$ consists of centered ($\mathbb{E}[f] = 0$) zero-charge quadratic polynomials depending only on basis $W$:
- **Extra bases ($W \notin \{U, V\}$):** For any $f \in \mathcal{H}_W^{(0)}$ and any $g \in L_s$ (which depends only on $U$ and $V$), independence gives $\langle g, c f \rangle = \mathbb{E}[\bar{g} c]\,\mathbb{E}[f] = 0$, so $P_L(c f) = 0$.
- **Constant input ($1$):** $c \cdot 1 = c \in L_s$ has $\|c\|_2 = 1/\sqrt{d}$, immediately giving the lower bound $\|P_L(c\,\cdot)|_L\| \ge 1/\sqrt{d}$. Moreover, for any $f \in \mathcal{H}_U^{(0)}$, $\langle c, c f \rangle = \mathbb{E}[\mathbb{E}[|c|^2 \mid U] f(U)] = \frac{1}{d}\mathbb{E}[f(U)] = 0$, and symmetrically for $f \in \mathcal{H}_V^{(0)}$. Hence $c$ is orthogonal to the images of $\mathcal{H}_U^{(0)}$ and $\mathcal{H}_V^{(0)}$.

Now analyze the combined operator $T = T_U + T_V : \mathcal{H}_U^{(0)} \oplus \mathcal{H}_V^{(0)} \to L_s$. By Haar entry orthogonality ($\mathbb{E}[\bar{U}_{ip} U_{i'p'}] = \frac{1}{d}\delta_{ii'}\delta_{pp'}$) and independence of $U$ and $V$, the $d^4$ monomials

$$e_{i,p,j,r} := d\,\bar{U}_{ip} V_{jr} \qquad (1 \le i, p, j, r \le d)$$

form an orthonormal basis of $L_s$. Expanding $c = \sum_{k=1}^d \bar{U}_{ka} V_{kb}$ and integrating out the independent basis gives, for $f_U \in \mathcal{H}_U^{(0)}$ and $f_V \in \mathcal{H}_V^{(0)}$,

$$\langle e_{i,p,j,r},\, c f_U \rangle = d\sum_{k=1}^{d} \mathbb{E}[\bar{V}_{jr} V_{kb}]\,\mathbb{E}[U_{ip}\bar{U}_{ka} f_U(U)] = \mathbf{1}_{r = b}\,\mathbb{E}[U_{ip}\bar{U}_{ja} f_U(U)],$$

$$\langle e_{i,p,j,r},\, c f_V \rangle = d\sum_{k=1}^{d} \mathbb{E}[U_{ip}\bar{U}_{ka}]\,\mathbb{E}[\bar{V}_{jr} V_{kb} f_V(V)] = \mathbf{1}_{p = a}\,\mathbb{E}[V_{ib}\bar{V}_{jr} f_V(V)].$$

Define the $d$ traceless $d \times d$ matrices $A_p := E_{pa} - \frac{\delta_{pa}}{d} I$ ($p = 1, \dots, d$), where $E_{pa}$ is the $(p, a)$ matrix unit, and symmetrically $\widetilde{A}_r := E_{br} - \frac{\delta_{br}}{d} I$ ($r = 1, \dots, d$). Because $(U E_{pa} U^*)_{ij} = U_{ip}\bar{U}_{ja}$ and $(U I U^*)_{ij} = \delta_{ij}$ is constant while $\mathbb{E}[f_U] = 0$, we have

$$\mathbb{E}[U_{ip}\bar{U}_{ja} f_U(U)] = \mathbb{E}\!\left[(U A_p U^*)_{ij}\,f_U(U)\right], \qquad \mathbb{E}[V_{ib}\bar{V}_{jr} f_V(V)] = \mathbb{E}\!\left[(V \widetilde{A}_r V^*)_{ij}\,f_V(V)\right].$$

Note that $\{A_p\}_{p=1}^d$ are pairwise orthogonal in the Hilbert–Schmidt inner product $\langle X, Y \rangle_{HS} = \operatorname{tr}(X^* Y)$, with squared norms

$$\|A_p\|_{HS}^2 = \begin{cases} 1, & p \neq a, \\ 1 - \frac{1}{d}, & p = a, \end{cases}$$

and identically for $\{\widetilde{A}_r\}_{r=1}^d$ relative to $r = b$.

#### Step 3: Irreducibility of the Adjoint Action and Exact Covariance

Let $\mathcal{H}_0 := \{X \in \mathbb{C}^{d \times d} : \operatorname{tr}(X) = 0\}$ equipped with $\langle \cdot, \cdot \rangle_{HS}$, of complex dimension $D := d^2 - 1$. The conjugation representation $\pi(U) X := U X U^*$ of $U(d)$ on $\mathcal{H}_0$ is unitary and **irreducible**:
- Let $\mathcal{W} \subseteq \mathcal{H}_0$ be any nonzero $U(d)$-invariant subspace. If $\mathcal{W}$ contains a matrix with a nonzero off-diagonal entry $X_{kl}$ ($k \neq l$), averaging $D_\theta X D_\theta^*$ against $e^{-i(\theta_k - \theta_l)}$ over diagonal unitaries $D_\theta = \operatorname{diag}(e^{i\theta_1}, \dots, e^{i\theta_d})$ isolates $E_{kl} \in \mathcal{W}$. Conjugating by permutation matrices puts *every* off-diagonal unit $E_{ij}$ ($i \neq j$) into $\mathcal{W}$, and conjugating $E_{kl}$ by a two-coordinate unitary rotation in the $(k, l)$ plane produces $E_{kk} - E_{ll} \in \mathcal{W}$, spanning all of $\mathcal{H}_0$.
- If instead $\mathcal{W}$ contains a nonzero traceless diagonal matrix, two distinct diagonal entries differ, so a two-coordinate rotation in that plane creates a nonzero off-diagonal entry, reducing to the first case.

Hence for any $A, A' \in \mathcal{H}_0$, the $U(d)$-intertwining operator $M_{A, A'} := \int_{U(d)} |\pi(U) A\rangle\langle \pi(U) A'|\,dU$ is a scalar multiple of $I_{\mathcal{H}_0}$ by Schur's lemma. Comparing traces yields $\operatorname{tr}(M_{A, A'}) = \langle A', A \rangle_{HS}$, so $M_{A, A'} = \frac{1}{D}\langle A', A \rangle_{HS}\,I_{\mathcal{H}_0}$. Equivalently, for all $B, B' \in \mathcal{H}_0$,

$$\mathbb{E}_U\!\left[\langle B', U A U^* \rangle_{HS}\,\overline{\langle B, U A' U^* \rangle_{HS}}\right] = \frac{\langle A', A \rangle_{HS}\,\langle B', B \rangle_{HS}}{D}.$$

For any array $B = (B^{(p, r)})_{p, r = 1}^d$ of $d \times d$ coefficient matrices in $L_s$, the adjoint $T_U^*$ maps $B$ to $(T_U^* B)(U) = \sum_{p=1}^d \overline{\langle B^{(p, b)}, U A_p U^* \rangle_{HS}}$. Projecting each $B^{(p, b)}$ onto its traceless part $B^{(p, b)}_0$ does not change the inner product with $U A_p U^* \in \mathcal{H}_0$ and is a contraction ($\|B^{(p, b)}_0\|_{HS} \le \|B^{(p, b)}\|_{HS}$). Using the pairwise orthogonality of $\{A_p\}$ and the Schur covariance formula gives

$$\langle B, T_U T_U^* B \rangle = \|T_U^* B\|_{L^2}^2 = \sum_{p=1}^{d} \frac{\|A_p\|_{HS}^2}{D}\,\|B^{(p, b)}_0\|_{HS}^2 \le \sum_{p=1}^{d} \frac{\|A_p\|_{HS}^2}{D}\,\|B^{(p, b)}\|_{HS}^2,$$

and symmetrically

$$\langle B, T_V T_V^* B \rangle = \|T_V^* B\|_{L^2}^2 = \sum_{r=1}^{d} \frac{\|\widetilde{A}_r\|_{HS}^2}{D}\,\|B^{(a, r)}_0\|_{HS}^2 \le \sum_{r=1}^{d} \frac{\|\widetilde{A}_r\|_{HS}^2}{D}\,\|B^{(a, r)}\|_{HS}^2.$$

Because $\mathcal{H}_U^{(0)}$ and $\mathcal{H}_V^{(0)}$ are orthogonal, $T T^* = T_U T_U^* + T_V T_V^*$ is block-diagonal across all $d^2$ output column sectors $(p, r)$:
- **Nonshared sectors** ($p \neq a, r = b$ or $p = a, r \neq b$): only one term contributes, with squared norm at most $\frac{1}{D} = \frac{1}{d^2 - 1} \le \frac{1}{d}$ for all $d \ge 2$ (`single_channel` in [MubDegree.lean](MubDegree.lean)).
- **Shared sector** $(p, r) = (a, b)$: both terms contribute, with squared norm at most $\frac{2(1 - 1/d)}{D} = \frac{2(d - 1)}{d(d^2 - 1)} = \frac{2}{d(d + 1)} \le \frac{1}{d}$ for all $d \ge 2$ (`common_channel` in [MubDegree.lean](MubDegree.lean)).
- **Remaining sectors** ($p \neq a, r \neq b$): block vanishes identically.

Therefore $\|T\|^2 = \|T T^*\| \le 1/d$, proving $\|P_L(c\,\cdot)|_L\| = 1/\sqrt{d}$ for every $d \ge 2$. $\square$

---

## 4. Degree-8 Equality SoS Refutation via the Symmetric-Tensor Frame Potential

### Theorem 2 (Degree-8 Equality Refutation for $m > d + 1$)

*For every $d \ge 2$ and every $m > d + 1$, the vector-coordinate equality system admits an exact degree-$8$ Sum-of-Squares refutation.*

**Proof.** For each of the $md$ basis columns $v \in \mathbb{C}^d$, form the symmetric tensor square $w_v := v \otimes v \in \operatorname{Sym}^2(\mathbb{C}^d)$, where $\dim_{\mathbb{C}} \operatorname{Sym}^2(\mathbb{C}^d) = s := d(d + 1)/2$, and define the $s \times s$ Hermitian matrix of degree-$4$ polynomials

$$G := \sum_{v} w_v w_v^*.$$

In any orthonormal basis of $\operatorname{Sym}^2(\mathbb{C}^d)$, the diagonal entries $G_{ii}$ are real degree-$4$ polynomials and $G_{ij} = \overline{G_{ji}}$, so the Cauchy–Schwarz trace defect is an explicit **degree-$8$ sum of squares**:

$$s\operatorname{tr}(G^2) - (\operatorname{tr} G)^2 = \sum_{1 \le i < j \le s} (G_{ii} - G_{jj})^2 + 2s \sum_{1 \le i < j \le s} \Big((\operatorname{Re} G_{ij})^2 + (\operatorname{Im} G_{ij})^2\Big).$$

We reduce $\operatorname{tr}(G)$ and $\operatorname{tr}(G^2)$ modulo the degree-$8$ truncated equality ideal $I_{\le 8}^{\mathrm{eq}}$, tracking every product degree.

**Trace term.** Since $\operatorname{tr}(G) = \sum_v \|v \otimes v\|^2 = \sum_v (v^* v)^2$, we have

$$(\operatorname{tr} G)^2 - (md)^2 = (\operatorname{tr} G + md)\sum_v (v^* v + 1)(v^* v - 1).$$

Each summand multiplies a polynomial of degree $6$ by the quadratic column equation $v^* v - 1 = 0$, so $(\operatorname{tr} G)^2 \equiv (md)^2 \pmod{I_{\le 8}^{\mathrm{eq}}}$.

**Squared-trace (frame potential) term.** We expand $\operatorname{tr}(G^2) = \sum_{u, v} |\langle u \otimes u, v \otimes v \rangle|^2 = \sum_{u, v} |u^* v|^4$ into three pair types:
- *Same column ($u = v$, $md$ pairs):* $|v^* v|^4 - 1 = \big((v^* v)^2 + 1\big)(v^* v + 1)(v^* v - 1) \in I_{\le 8}^{\mathrm{eq}}$ (degree $6 \times$ degree $2$).
- *Distinct columns of the same basis:* $|u^* v|^4 = |u^* v|^2 \big((\operatorname{Re}(u^* v))^2 + (\operatorname{Im}(u^* v))^2\big) \in I_{\le 8}^{\mathrm{eq}}$ (degree $6 \times$ degree $2$).
- *Columns of distinct bases ($m(m - 1) d^2$ pairs):* $|u^* v|^4 - \frac{1}{d^2} = \big(|u^* v|^2 + \frac{1}{d}\big)\big(|u^* v|^2 - \frac{1}{d}\big) \in I_{\le 8}^{\mathrm{eq}}$ (degree $4 \times$ degree $4$).

Summing all pairs yields $\operatorname{tr}(G^2) \equiv md + m(m - 1) \pmod{I_{\le 8}^{\mathrm{eq}}}$.

Combining both reductions (certified in [MubDegree.lean](MubDegree.lean), theorems `frame_defect` and `overcomplete_negative`) gives

$$s\operatorname{tr}(G^2) - (\operatorname{tr} G)^2 \equiv \frac{d(d + 1)}{2}\big(md + m(m - 1)\big) - (md)^2 = \frac{md(d - 1)(d + 1 - m)}{2} \pmod{I_{\le 8}^{\mathrm{eq}}}.$$

Whenever $d \ge 2$ and $m > d + 1$, the right-hand side is a strictly negative constant. Dividing by its absolute value produces an explicit degree-$8$ SoS refutation of $-1$. $\square$

---

## 5. Degree-8 Matrix-Localizer Conversion and Actual SoS Refutation

We now show that at degree $8$, the $2 \times 2$ Hermitian PSD formulation is just as strong as the equality formulation—both at the moment level and as an exact SoS proof without duality gap.

### Lemma 3 (Degree-8 Matrix Moments Force All Degree-8 Overlap Equalities)

*Let $E$ be any feasible normalized degree-$8$ moment functional for the $2 \times 2$ Hermitian PSD formulation. Then for every cross-basis overlap $c = x^* y$ and every polynomial $q$ of degree at most $4$, $E[q \cdot (\tau^2 - |c|^2)] = 0$. Consequently, no feasible normalized degree-$8$ matrix moment functional exists when $m > d + 1$.*

**Proof.** Fix a basis matrix $V$ and define the row-orthogonality residual $R := V V^* - I_d$.

#### Step 1: Vanishing of $R$ Against Degree-$\le 4$ Polynomials

Because $V$ is square, cyclic invariance of the trace yields the exact polynomial identity

$$\sum_{i, j = 1}^{d} |R_{ij}|^2 = \operatorname{tr}\!\big((V V^* - I_d)^2\big) = \operatorname{tr}\!\big((V^* V - I_d)^2\big).$$

The right-hand side is a degree-$4$ combination of the quadratic column equations $V^* V - I_d = 0$, so its expectation under $E$ is $0$. Since each $|R_{ij}|^2$ is a sum of squares of real quadratic polynomials, $E[|R_{ij}|^2] \ge 0$ forces $E[|R_{ij}|^2] = 0$ termwise. By Cauchy–Schwarz for the degree-$8$ moment matrix, for every polynomial $h$ of degree at most $4$,

$$|E[R_{ij} h]|^2 \le E[|R_{ij}|^2]\,E[|h|^2] = 0 \implies E[R_{ij} h] = 0.$$

#### Step 2: Sum of Overlap Defects Against Affine Squares

Fix a column $x$ of another basis $U \neq V$, put $c_j := x^* V e_j$, and define $g_j := \tau^2 - |c_j|^2$ for $j = 1, \dots, d$. Then

$$\sum_{j=1}^{d} g_j = d\tau^2 - \sum_{j=1}^{d} |x^* V e_j|^2 = 1 - x^* V V^* x = (1 - x^* x) - x^* R x.$$

For every affine polynomial $f$ ($\deg f \le 1$), $(1 - x^* x)|f|^2$ is a degree-$4$ multiple of the column equation $1 - x^* x = 0$, while in $x^* R x |f|^2 = \sum_{i,j} R_{ij} (\bar{x}_i x_j |f|^2)$ each coefficient multiplying $R_{ij}$ has degree at most $4$. Step 1 therefore yields

$$E\!\left[\left(\sum_{j=1}^{d} g_j\right) |f|^2\right] = 0.$$

#### Step 3: Null-Vector Localizer Evaluation and Polarization

Set $a_j := (\tau, -\bar{c}_j)^T$. Direct multiplication (certified in [MubDegree.lean](MubDegree.lean), theorem `localizer_kernel`) gives

$$H(c_j) a_j = \begin{pmatrix} \tau & c_j \\ \bar{c}_j & \tau \end{pmatrix} \begin{pmatrix} \tau \\ -\bar{c}_j \end{pmatrix} = \begin{pmatrix} \tau^2 - |c_j|^2 \\ 0 \end{pmatrix} = \begin{pmatrix} g_j \\ 0 \end{pmatrix}.$$

For any affine $f$, the test vector $f a_j$ has degree at most $1 + 2 = 3$ (legal at SoS degree $8$), and localizer positivity yields

$$E\big[(f a_j)^* H(c_j) (f a_j)\big] = \tau\,E\big[|f|^2 g_j\big] \ge 0 \qquad (j = 1, \dots, d).$$

Summing over $j = 1, \dots, d$ produces $0$ by Step 2, forcing $E[|f|^2 g_j] = 0$ for every $j$ and every affine $f$.

Finally, let $h$ be any polynomial of degree at most $3$, so $(h, 0)^T$ is also a legal degree-$\le 3$ localizer test vector. Applying Cauchy–Schwarz to the Hermitian positive semidefinite sesquilinear form $(u, w) \mapsto E[u^* H(c_j) w]$ with $u = f a_j$ and $w = (h, 0)^T$ gives

$$\big|E[\bar{f} h g_j]\big|^2 = \big|E[(f a_j)^* H(c_j) (h, 0)^T]\big|^2 \le E[(f a_j)^* H(c_j) (f a_j)] \cdot E[(\bar{h}, 0) H(c_j) (h, 0)^T] = 0,$$

so $E[\bar{f} h g_j] = 0$ for all $\deg f \le 1$ and $\deg h \le 3$. Every polynomial $q$ of degree $\le 4$ is a linear combination of products $\bar{f} h$ with $\deg f \le 1$ and $\deg h \le 3$ (take $f = 1$ for degree $\le 3$, and split off one variable for degree $4$). Thus $E[q g_j] = 0$ for all $\deg q \le 4$. Therefore $E$ obeys all degree-$8$ equality constraints, which is impossible when $m > d + 1$ by Theorem 2. $\square$

### Theorem 3 (Truncated-Cone Interiority and Actual Degree-8 Matrix SoS Refutation)

*For every $d \ge 2$ and every $m > d + 1$, the $2 \times 2$ Hermitian PSD formulation admits an actual degree-$8$ Sum-of-Squares refutation (i.e., $-1$ belongs to the degree-$8$ SoS cone $C$, with no duality gap).*

**Proof.** Let $V_8$ be the finite-dimensional real vector space of real coordinate polynomials of degree at most $8$, and let $C \subset V_8$ be the convex cone generated by degree-$\le 8$ sums of squares, degree-$\le 8$ Hermitian matrix-localizer terms $v^* H(c) v$ ($\deg v \le 3$), and the degree-$\le 8$ truncated column ideal $I_{\le 8}^{\mathrm{col}}$.

Let $\{X_\ell\}$ denote all $2md^2$ real scalar coordinates of $U^{(1)}, \dots, U^{(m)}$. Summing the diagonal column equations $\sum_{i=1}^d |U^{(\alpha)}_{i,a}|^2 - 1 = 0$ over all $m$ bases and $d$ columns shows $S := md - \sum_\ell X_\ell^2 \in I_{\le 8}^{\mathrm{col}}$.

For any coordinate monomial $a$ of degree $k \le 4$, expanding $(\sum_\ell X_\ell^2)^k$ produces $a^2$ plus a sum of squares of degree-$k$ monomials, while $(md)^k - (\sum_\ell X_\ell^2)^k = S \sum_{r=0}^{k-1} (md)^{k-1-r}(\sum_\ell X_\ell^2)^r \in I_{\le 8}^{\mathrm{col}}$ has degree $2k \le 8$; hence $(md)^k - a^2 \in C$. For any monomial $M$ of degree at most $8$, factoring $M = a b$ with $\deg a, \deg b \le 4$ gives

$$(md)^{\deg a} + (md)^{\deg b} \pm 2ab = \big((md)^{\deg a} - a^2\big) + \big((md)^{\deg b} - b^2\big) + (a \pm b)^2 \in C.$$

Because every basis monomial of $V_8$ is bounded above and below in $C$ by a constant multiple of $1$, the constant polynomial $1$ is an **interior point** of $C$ in $V_8$.

Suppose for contradiction that $-1 \notin C$. We first verify that $-1 \notin \overline{C}$: pick an open ball $B(1, \delta) \subset C$ around $1$. If $-1 \in \overline{C}$, then for any $0 < \varepsilon < 1$ there exists $y \in C$ with $\|y - (-1)\| < \varepsilon \delta$, so $z := 1 + \frac{1}{\varepsilon}(-1 - y) \in B(1, \delta) \subset C$; by convexity of the cone $C$, $y + \varepsilon z = -(1 - \varepsilon) \in C$, and dividing by $1 - \varepsilon > 0$ gives $-1 \in C$, a contradiction.

Thus $-1 \notin \overline{C}$. Applying finite-dimensional hyperplane separation to the closed convex cone $\overline{C}$ and the point $-1 \notin \overline{C}$ yields a nonzero linear functional $\tilde{E} : V_8 \to \mathbb{R}$ such that $\tilde{E}(p) \ge 0$ for all $p \in C$. Because $1 \in \operatorname{int}(C)$ and $\tilde{E} \neq 0$, we must have $\tilde{E}(1) > 0$. Normalizing $E := \tilde{E} / \tilde{E}(1)$ produces a feasible normalized degree-$8$ matrix moment functional, contradicting Lemma 3 for $m > d + 1$. Therefore $-1 \in C$. $\square$

---

## 6. Verification Breakdown and Reproducing the Certificates

| Component | Verification method | Scope and artifacts |
| :--- | :--- | :--- |
| Charge exclusion, channel bounds ($d \ge 2$), frame-defect polynomial, negativity for $m > d + 1$, localizer null-vector multiplication | **Lean 4 (Mathlib)** | [MubDegree.lean](MubDegree.lean): `shifted_charge`, `single_channel`, `common_channel`, `frame_defect`, `overcomplete_negative`, `localizer_kernel`. |
| Charge transition enumeration, exact single-qubit Clifford adjoint twirl, frame-defect & monomial-factorization checks | **Exact rational Python** (`fractions.Fraction`) | [check.py](check.py): `126` nonzero charge transitions ($m = 2 \dots 8$), `81` exact adjoint covariance entries on the $24$ single-qubit Clifford rotations, `1015` exact frame/dimension/monomial checks ($d = 2 \dots 30$). |
| General-$d$ Schur's lemma, Haar degree-$7$ feasibility, degree-$8$ localizer conversion, truncated-cone separation | **Analytic proof** | Sections 3–5 above. |
| Refuting $m \le d + 1$ (e.g., $4$–$7$ MUBs in $\mathbb{C}^6$) | **Open** | Beyond the $m > d + 1$ counting bound; $7$ proposed MUBs in $\mathbb{C}^6$ survive both vector-coordinate relaxations through degree $7$. |

To replay the exact finite checker using only the Python 3 standard library:

```sh
python3 check.py
```

Observed output:

```text
126 nonzero charge transitions, 81 exact adjoint covariance entries, 1015 exact frame and dimension cases passed
```

---

## References

1. A. S. Bandeira, D. Dmitriev, K. Lucca, P. Nizić-Nikolac, and A. Rödder, *Randomstrasse101: Open Problems of 2025* (Entry 11 / Problem 23), [arXiv:2603.29571](https://arxiv.org/html/2603.29571v1).
2. S. Sarkar, *Degree-Four Vector-Coordinate SoS Cannot Detect the MUB Upper Bound* (§§3–9), [arXiv:2606.13903](https://arxiv.org/html/2606.13903v1).
3. S. Gribling and S. Polak, *Mutually unbiased bases: polynomial optimization and symmetry*, Quantum **8** (2024), 1318 · [Quantum](https://quantum-journal.org/papers/q-2024-04-30-1318/).
4. Unsolved Science submission for `ARXC-30005`, [PR #3033](https://github.com/Okidoki9903/unsolved-science/pull/3033) (open).
5. Local verification artifacts in this directory: [MubDegree.lean](MubDegree.lean) and [check.py](check.py).
