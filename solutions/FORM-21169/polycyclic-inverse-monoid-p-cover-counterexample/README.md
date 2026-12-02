# Negative Resolution of Open Problem 2 of Mahmoudi–Renshaw (2008) / Qiao–Wei (2014): An Infinite Inverse Monoid with a Cyclic Act Admitting No $(P)$-Cover

## 1. Problem Statement and Background

In their foundational paper *"On covers of cyclic acts over monoids"* (*Semigroup Forum* **77**(2), 2008, pp. 325–338), M. Mahmoudi and J. Renshaw initiated the study of strongly flat covers and Condition $(P)$-covers of right $S$-acts over a monoid $S$, and posed several open problems. In *"On some open problems of Mahmoudi and Renshaw"* (*Bull. Korean Math. Soc.* **51**(4), 2014, pp. 1015–1022, `doi:10.4134/BKMS.2014.51.4.1015`), H. Qiao and C. Wei answered Open Problems 1 and 5 (constructing cyclic acts without $(P)$-covers over free monoids and arbitrary cardinalities of $(P)$-covers and strongly flat covers), and then explicitly investigated **Open Problem 2** (p. 1021):

> **Open Problem 2 (Mahmoudi–Renshaw 2008; Qiao–Wei 2014, p. 1021):** *Do infinite inverse semigroups (monoids) have the property that all cyclic $S$-acts have a $(P)$-cover?*

Recall the exact definitions (Stenström 1971; Mahmoudi–Renshaw 2008; Qiao–Wei 2014, pp. 1016, 1021):

- **Inverse monoid:** A monoid $S$ that is regular ($\forall x \in S,\; \exists y \in S,\; x y x = x \wedge y x y = y$) and whose idempotents commute ($\forall e, f \in S,\; e^2 = e \wedge f^2 = f \implies e f = f e$); equivalently, every element $x \in S$ has a unique inverse $x^{-1} \in S$.
- **Condition $(P)$:** A right $S$-act $C$ satisfies *Condition $(P)$* if for all $c, c' \in C$ and $s, t \in S$,
  $$c \cdot s = c' \cdot t \implies \exists c'' \in C,\; \exists u, v \in S,\quad c = c'' \cdot u \;\wedge\; c' = c'' \cdot v \;\wedge\; u s = v t.$$
- **Cover / coessential epimorphism (Definitions 1.1 and 1.2):** An $S$-epimorphism $f : C \to A$ is a *cover* of $A$ if $C$ has no proper subact $B \subsetneq C$ such that $f|_B$ is onto $A$ (equivalently, $f$ is *coessential*: for any $S$-act $B$ and $S$-homomorphism $g : B \to C$, surjectivity of $f \circ g$ implies surjectivity of $g$). When $C$ satisfies Condition $(P)$ (resp. is strongly flat), $f : C \to A$ is called a *$(P)$-cover* (resp. *strongly flat cover*).

Qiao and Wei (2014) proved three partial positive results for infinite inverse monoids $S$:
1. **Proposition 2.17:** If $u u^{-1} \in [1]_\rho$ for every $u \in [1]_\rho$, then $S/\rho$ has a $(P)$-cover.
2. **Corollary 2.19:** The 1-element cyclic act $\{\Theta\}$ always has a $(P)$-cover.
3. **Theorem 2.21:** If every left unitary submonoid of $S$ is right unitary, then every cyclic right $S$-act has a $(P)$-cover.

The general case of Open Problem 2 remained open.

### Main Result

We answer **Open Problem 2 in the negative**: there exist an infinite inverse monoid $P_2$ (the rank-2 polycyclic inverse monoid) and a cyclic right $P_2$-act $A$ that admits **no $(P)$-cover** (in any universe, under either Definition 1.1 or Definition 1.2) and hence **no strongly flat cover** either. Every definition and proof step is formally machine-checked in Lean 4 (`PolycyclicInverseMonoidPCover.lean`, theorems `polyAct_no_PCover`, `polyAct_no_coessential_PCover`, `polyAct_no_stronglyFlatCover`, and `mahmoudi_renshaw_open_problem_2_disproved`).

---

## 2. Method and Counterexample Construction

### 2.1. The Rank-2 Polycyclic Inverse Monoid $P_2$

Let $\Sigma = \{\mathsf{false}, \mathsf{true}\}$ be the two-letter alphabet and let $\Sigma^*$ denote the free monoid of finite binary words (`List Bool`). Define
$$P_2 := \{0\} \cup \bigl\{ (u, v) : u, v \in \Sigma^* \bigr\}$$
(representing $u v^{-1}$ with generators $a = (\mathsf{false}, \varepsilon)$, $b = (\mathsf{true}, \varepsilon)$ obeying $a^{-1} a = b^{-1} b = 1$ and $a^{-1} b = b^{-1} a = 0$). Multiplication is given by $0 \cdot x = x \cdot 0 = 0$ and
$$(u_1, v_1) \cdot (u_2, v_2) := \begin{cases}
(u_1 w, v_2) & \text{if } u_2 = v_1 w \text{ for some } w \in \Sigma^*, \\
(u_1, v_2 w) & \text{if } v_1 = u_2 w \text{ for some } w \in \Sigma^*, \\
0 & \text{otherwise.}
\end{cases}$$

1. **Monoid axioms via faithful partial bijections:** Assign to each $x \in P_2$ the partial map $\phi_x : \Sigma^* \rightharpoonup \Sigma^*$ sending $v s \mapsto u s$ for $x = (u, v)$ (and undefined elsewhere, with $\phi_0$ everywhere undefined). Direct case analysis shows $\phi_{x y} = \phi_x \circ \phi_y$ (`Poly₂.eval_mul`) and $x \mapsto \phi_x$ is injective (`Poly₂.eval_injective`). Associativity and identity (`1 = (\varepsilon, \varepsilon)`) follow immediately from Kleisli composition of partial functions.
2. **Inverse monoid axioms and infiniteness:** Setting $(u, v)^{-1} := (v, u)$ and $0^{-1} := 0$ satisfies $x x^{-1} x = x$ and $x^{-1} x x^{-1} = x^{-1}$. Comparing word lengths shows the idempotents of $P_2$ are precisely $0$ and the diagonal elements $(u, u)$ ($u \in \Sigma^*$), which pairwise commute (`Poly₂.diag_comm`): $(u, u)(v, v)$ equals $(v, v)$ if $u$ is a prefix of $v$, $(u, u)$ if $v$ is a prefix of $u$, and $0$ otherwise. Hence $P_2$ is an inverse monoid (with unique inverses, `poly2_unique_inverse`) and is infinite via $n \mapsto (\mathsf{true}^n, \varepsilon)$ (`poly2_infinite`).

### 2.2. The Cyclic Right $P_2$-Act $A$ and Its Stabilizer

Define the right congruence $\rho$ on $P_2$ identifying $(u, v) \mathrel{\rho} (u', v') \iff v = v'$ (with $0$ in its own singleton class). Because the second coordinate of $(u, v) \cdot s$ depends only on $v$ and $s$ (`proj_mul_congr`), the quotient is explicitly realized as
$$A := \{0\} \cup \Sigma^* \qquad (\texttt{PolyAct := Option (List Bool)}),$$
with projection $\pi(0) = 0$, $\pi(u, v) = v$, canonical section $\iota(0) = 0$, $\iota(v) = (\varepsilon, v)$, and right $P_2$-action $a \cdot s := \pi(\iota(a) \cdot s)$.

- **Cyclicity:** $A$ is cyclic with generator $a_0 := \varepsilon = \pi(1)$, since $a_0 \cdot \iota(a) = \pi(\iota(a)) = a$ for all $a \in A$ (`polyAct_cyclic`).
- **Exact stabilizer:** $a_0 \cdot s = a_0 \iff \pi(s) = \varepsilon \iff s = (u, \varepsilon)$ for some $u \in \Sigma^*$ (`stabilizer_iff`). Thus the stabilizer $T := [1]_\rho$ is isomorphic to the non-commutative rank-2 free monoid $\Sigma^*$.
- **Sharp failure of Qiao–Wei's extra hypotheses:** $T$ is a left unitary submonoid of $P_2$ (`stabilizer_leftUnitary`), yet $T$ is **not** right unitary (`stabilizer_not_rightUnitary`: $x = (\mathsf{false}, \varepsilon) \in T$ and $x^{-1} x = 1 \in T$, but $x^{-1} = (\varepsilon, \mathsf{false}) \notin T$) and fails Proposition 2.17 (`stabilizer_not_closed_mul_inv`: $x x^{-1} = (\mathsf{false}, \mathsf{false}) \notin T$).

### 2.3. Direct Proof That $A$ Admits No $(P)$-Cover

We prove directly from the definitions (without relying on Mahmoudi–Renshaw's criterion as a black box) that no right $P_2$-act $C$ satisfying Condition $(P)$ can admit a cover $f : C \to A$:

1. **Coessential generation:** Pick $c_0 \in C$ with $f(c_0) = a_0$. For any $t \in T$ (i.e., $a_0 \cdot t = a_0$), the subact $B_t := (c_0 \cdot t) \cdot P_2 \subseteq C$ maps onto $A$ because $f((c_0 \cdot t) \cdot \iota(a)) = (a_0 \cdot t) \cdot \iota(a) = a_0 \cdot \iota(a) = a$. Since $f$ is a cover, $B_t = C$ for every $t \in T$.
2. **Cyclicity of $C$ and two distinct-head stabilizers:** Taking $t = 1$ gives $C = c_0 \cdot P_2$. Taking $x = (\mathsf{false}, \varepsilon) \in T$ and $y = (\mathsf{true}, \varepsilon) \in T$ gives $c_0 \in B_x$ and $c_0 \in B_y$, so there exist $s_x, s_y \in P_2$ such that $r_1 := x s_x$ and $r_2 := y s_y$ satisfy $c_0 \cdot r_1 = c_0$ and $c_0 \cdot r_2 = c_0$. Applying $f$ places $r_1, r_2 \in T$, and multiplying out $x s_x$ and $y s_y$ yields
   $$r_1 = (w_1, \varepsilon) \quad\text{with } w_1 = \mathsf{false} \mathbin{::} p_1, \qquad r_2 = (w_2, \varepsilon) \quad\text{with } w_2 = \mathsf{true} \mathbin{::} p_2.$$
3. **Applying Condition $(P)$:** Since $c_0 \cdot (r_1 r_2) = c_0 = c_0 \cdot (r_2 r_1)$, Condition $(P)$ yields $c'' \in C$ and $u, v \in P_2$ such that $c_0 = c'' \cdot u$, $c_0 = c'' \cdot v$, and $u (r_1 r_2) = v (r_2 r_1)$.
4. **Pullback into the free monoid $T$ and contradiction:** Writing $c'' = c_0 \cdot z$ ($z \in P_2$) gives $c_0 \cdot (z u) = c_0$ and $c_0 \cdot (z v) = c_0$. Applying $f$ shows $z u, z v \in T$, so $z u = (\alpha, \varepsilon)$ and $z v = (\beta, \varepsilon)$ for some $\alpha, \beta \in \Sigma^*$. Multiplying $u(r_1 r_2) = v(r_2 r_1)$ on the left by $z$ gives
   $$(\alpha w_1 w_2,\; \varepsilon) = (z u)(r_1 r_2) = (z v)(r_2 r_1) = (\beta w_2 w_1,\; \varepsilon),$$
   hence $\alpha (w_1 w_2) = \beta (w_2 w_1)$ in $\Sigma^*$. Because $|w_1 w_2| = |w_2 w_1|$, cancelling the equal-length suffixes yields $w_1 w_2 = w_2 w_1$. Comparing the first letter of both sides gives $\mathsf{false} = \mathsf{true}$, contradiction.

Because every strongly flat act satisfies Condition $(P)$ and every coessential epimorphism (Definition 1.2) is a cover (Definition 1.1), $A$ has neither a $(P)$-cover nor a strongly flat cover.

### 2.4. Sharpness of Rank $n = 2$

In rank $n = 1$, the bicyclic monoid $P_1$ has the analogous stabilizer $T_1 = \{a^k : k \ge 0\} \cong (\mathbb{N}, +)$, which is commutative and therefore right reversible, so every cyclic act over $P_1$ with stabilizer inside $T_1$ avoids this obstruction. Thus rank $n = 2$ (and likewise every polycyclic monoid $P_n$ for $n \ge 2$) is sharp.

---

## 3. Limitations and Scope

- **Scope within Qiao–Wei (2014) and Mahmoudi–Renshaw (2008):** The present work resolves **Open Problem 2** of Mahmoudi–Renshaw (2008) / Qiao–Wei (2014, p. 1021) in the negative. Open Problems 1 and 5 of Mahmoudi–Renshaw (2008) were already answered by Qiao–Wei (2012, 2014) in the source paper itself. The broader program of characterizing *which* infinite inverse monoids have the property that all cyclic acts admit $(P)$-covers (beyond the sufficient conditions of Qiao–Wei Proposition 2.17 and Theorem 2.21, or the rank-1 bicyclic case) remains an interesting open direction.
- **Universe formulation:** `polyAct_no_PCover` and `polyAct_no_coessential_PCover` rule out $(P)$-covers `C : Type u` in **every** Lean universe `u`, while the summary statement `OpenProblem2Statement` is stated at `Type` (matching standard ZFC set-sized monoids and acts).
- **Computational verification script:** `check.py` exhaustively verifies the monoid, inverse-monoid, act, stabilizer, and suffix-commutativity obstruction axioms on bounded word lengths; the unbounded, all-words, all-acts theorem is proved deductively in Lean 4.

---

## 4. Verification and Reproduction

### Lean 4 Formal Verification

From the repository root, run:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck \
  submissions/solutions/FORM-21169/polycyclic-inverse-monoid-p-cover-counterexample/PolycyclicInverseMonoidPCover.lean
```

Key exported theorems in `MahmoudiRenshawOpenProblem2`:
- `poly2_isInverseMonoid : IsInverseMonoid Poly₂`
- `poly2_unique_inverse : ∀ x : Poly₂, ∃! y : Poly₂, x * y * x = x ∧ y * x * y = y`
- `polyAct_no_PCover : ∀ (C : Type u) [RightAct Poly₂ C] (f : C → PolyAct), SatisfiesCondP Poly₂ C → ¬ IsCover f`
- `polyAct_no_coessential_PCover` and `polyAct_no_stronglyFlatCover`
- `mahmoudi_renshaw_open_problem_2_disproved : ¬ OpenProblem2Statement`

Only the standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) are used (in fact, `polyAct_no_PCover` uses no choice at all beyond `propext`/`Quot.sound`).

### Python Verification Script

```bash
python3 submissions/solutions/FORM-21169/polycyclic-inverse-monoid-p-cover-counterexample/check.py
```

---

## 5. References

1. H. Qiao and C. Wei, *On some open problems of Mahmoudi and Renshaw*, Bulletin of the Korean Mathematical Society **51**(4) (2014), 1015–1022. `doi:10.4134/BKMS.2014.51.4.1015`
2. M. Mahmoudi and J. Renshaw, *On covers of cyclic acts over monoids*, Semigroup Forum **77**(2) (2008), 325–338. `doi:10.1007/s00233-008-9085-4`
3. H. S. Qiao and L. M. Wang, *On flatness covers of cyclic acts over monoids*, Glasgow Mathematical Journal **54**(1) (2012), 163–167. `doi:10.1017/S0017089511000504`
4. J. Isbell, *Perfect monoids*, Semigroup Forum **2**(2) (1971), 95–118.
5. B. Stenström, *Flatness and localization over monoids*, Mathematische Nachrichten **48** (1971), 315–334.
6. M. Kilp, U. Knauer, and A. V. Mikhalev, *Monoids, Acts and Categories*, De Gruyter Expositions in Mathematics **29**, Walter de Gruyter, Berlin, 2000.
7. M. Nivat and J.-F. Perrot, *Une généralisation du monoïde bicyclique*, C. R. Acad. Sci. Paris Sér. A–B **271** (1970), A824–A827.
