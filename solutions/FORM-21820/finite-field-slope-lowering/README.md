# Finite-Field Slope-Lowering: Complete Even-vs-Odd Quartic Conic Dichotomy, Exact $r^*(2^e) = 4$, Quintic Bounds, and Non-Desarguesian Planes

This directory extends the resolution of Question 6 of Urzúa (2022) (`FORM-21820`) from infinite fields to **finite projective planes** $\Pi$ of order $Q \ge 2$ and finite fields $\mathbb{F}_q$, establishing sharp Chern-excess floors, universal subplane obstructions, a universal constructive quintic bound **$r^*(q) \in \{4, 5\}$ for every prime power $q \ge 2$**, a **complete even-vs-odd dichotomy for $\mathbb{F}_q$-defined smooth dual conics over $\mathbb{F}_{q^4}$** (slope-lowering $\mathbb{P}^2(\mathbb{F}_q)$ **if and only if $q$ is even** — via the punctured elliptic quadric ovoid $Q^-(3, q) \setminus Q^+(3, q)$ proving **$r^*(2^e) = 4$** for all even $q = 2^e$, versus a universal odd-characteristic coclique barrier $\alpha(\Gamma_q) \le q^2 - q - 1$ forcing $\mathrm{exc} \ge +1 > 0$ for EVERY odd $q \ge 3$), improved non-Desarguesian dual-oval thresholds ($Q \ge q^5 + q^3$), a universal quartic Baer-involution obstruction, and exact minimal-field / Hall-plane witnesses.

## Main Theorems (Machine-Checked in Lean 4)

All results below are formalized with zero errors, zero `sorry`, zero `native_decide`, and standard axioms `[propext, Classical.choice, Quot.sound]` in:
- [FiniteFieldSlopeLowering.lean](FiniteFieldSlopeLowering.lean) (14 theorems: core finite-plane Chern excess, parity dichotomy, Baer + cubic obstructions, dual-line general position, Fano-11 over $\mathbb{F}_{16}$)
- [QuinticAndQuarticTheory.lean](QuinticAndQuarticTheory.lean) (**15 theorems**: universal quintic $r^*(q) \le 5$ Veronese–$\mathrm{PGL}_2(\mathbb{F}_q)$ construction, **universal exact quartic $r^*(2^e) = 4$ for ALL even prime powers via the punctured elliptic quadric ovoid $Q^-(3, q) \setminus Q^+(3, q)$**, **complete universal odd-characteristic untwisted-conic impossibility $\alpha(\Gamma_q) \le q^2 - q - 1$ & $\mathrm{exc} \ge +1$ for ALL odd prime powers $q \ge 3$**, non-Desarguesian dual-oval $Q \ge q^5 + q^3$ threshold, excess-equals-independence reduction, universal quartic Baer-involution obstruction)

and cross-checked with exact zero-float finite-field arithmetic in [check_finite_fields.py](check_finite_fields.py) and [check_quintic_quartic.py](check_quintic_quartic.py).

For any line arrangement $\mathcal{A}$ in a finite projective plane $\Pi$ of order $Q \ge 2$, the logarithmic Chern excess satisfies the exact identity (`chern_excess_eq`):
$$\mathrm{exc}(\mathcal{A}) := \bar{c}_1^2(\mathcal{A}) - 2\bar{c}_2(\mathcal{A}) = 3 - |\mathcal{A}| + \sum_{P \in \Pi} \max\!\big(0,\, m_P(\mathcal{A}) - 2\big).$$

### 1. Sharp Finite-Plane Chern Excess Bound & Parity Dichotomy
For **every** nontrivial line arrangement $\mathcal{A}$ in **any** finite projective plane $\Pi$ of order $Q \ge 2$ (Desarguesian or non-Desarguesian):
$$\bar{c}_1^2(\mathcal{A}) - 2\bar{c}_2(\mathcal{A}) \;\ge\; \begin{cases} 1 - Q & \text{if } Q \text{ is even,} \\ 2 - Q & \text{if } Q \text{ is odd.} \end{cases}$$
Equality is attained by dual hyperovals for even $Q$ (`excess_eq_one_sub_order_implies_hyperoval`) and dual ovals for odd $Q$ (`odd_order_no_hyperoval`, `excess_ge_two_sub_order_of_odd`).

### 2. Universal Subplane Obstruction ($Q \le q^3$ Impossible)
For **any** order-$q$ projective subplane $\Pi_0 \subset \Pi$ inside **any** order-$Q$ plane:
- **Baer obstruction ($Q \le q^2$, `subplane_baer_obstruction`):** $\mathrm{exc}(\mathcal{A}) \ge q^3 - q^2 - q + 1 \ge 3$.
- **Cubic obstruction ($Q \le q^3$, `subplane_no_low_slope_le_cube`):** $\mathrm{exc}(\mathcal{A}) \ge 0$ ($\bar{c}_1^2/\bar{c}_2 \ge 2$), ruling out $\mathbb{F}_q, \mathbb{F}_{q^2}, \mathbb{F}_{q^3}$ unconditionally and forcing $r^*(q) \ge 4$.

### 3. Universal Quintic-Extension Slope-Lowering ($r^*(q) \in \{4, 5\}$ for ALL Prime Powers $q \ge 2$)
In [QuinticAndQuarticTheory.lean](QuinticAndQuarticTheory.lean) (`universal_quintic_veronese_general_position`, `card_mobius_orbits`, `veronese_meet_on_subplane_implies_mobius`), for **every** prime power $q \ge 2$ (even or odd) and degree-5 extension $\mathbb{F}_{q^5}/\mathbb{F}_q$:
1. Every $t \in \mathbb{F}_{q^5} \setminus \mathbb{F}_q$ has degree $5 > 2$ (`quintic_no_quadratic_element`), so every Veronese line $L(t) = [1 : t : t^2]$ is exterior to $\mathbb{P}^2(\mathbb{F}_q)$ and no three are concurrent (`veronese_det_three_ne_zero`).
2. Two lines $L(t_1), L(t_2)$ meet on a line of $\mathbb{P}^2(\mathbb{F}_q)$ **only if** $t_1, t_2$ lie in the same $\mathrm{PGL}_2(\mathbb{F}_q)$-orbit (`veronese_meet_on_subplane_implies_mobius`).
3. $\mathrm{PGL}_2(\mathbb{F}_q)$ acts freely on $\mathbb{F}_{q^5} \setminus \mathbb{F}_q$, yielding **exactly $q^2 + 1$ conflict-isolated orbits** of size $q(q^2 - 1)$ (`mobius_orbit_card`, `card_mobius_orbits`).
4. Inside each orbit $\mathrm{PGL}_2(\mathbb{F}_q) \cdot t_i$:
   - **Odd $q$:** the affine half-Borel set $\{a t_i + b : a \in A, b \in \mathbb{F}_q\}$ ($|A| = (q-1)/2$, $a_1 + a_2 \neq 0$) yields $(q^2+1)\frac{q(q-1)}{2} \ge q^3 - q^2 - q + 2$ general-position exterior lines (and drives $\mathrm{exc}$ down to $-\Omega(q^4)$ when taking the full family!).
   - **Even $q$:** the scaling set $\{a t_i : a \in \mathbb{F}_q^\times\}$ yields $(q^2+1)(q-1) = q^3 - q^2 + q - 1 \ge q^3 - q^2 - q + 2$ general-position exterior lines.

Consequently, every $\mathbb{P}^2(\mathbb{F}_q)$ embeds into a minimal-size low-slope arrangement ($d = q^3 + 3$, $\mathrm{exc} = -1$) already inside $\mathbb{P}^2(\mathbb{F}_{q^5})$, narrowing the minimal extension degree to **$r^*(q) \in \{4, 5\}$ universally**.

### 4. Non-Desarguesian Dual-Oval Threshold ($Q \ge q^5 + q^3$) & Hall Plane $\mathcal{H}_{16}$
- **Non-Desarguesian dual-oval bound (`greedy_indep_set_card`, `dual_oval_general_plane_threshold`):** In **any** finite projective plane (Desarguesian or non-Desarguesian) of order $Q \ge q^5 + q^3$ containing an order-$q$ subplane and a dual oval $\mathcal{C}$, the exterior conflict graph has max degree $\le q^2 + q + 1$, guaranteeing a minimal-size low-slope extension ($d = q^3 + 3$, $\mathrm{exc} = -1$) and slashing the previous $Q \ge q^6$ threshold to $Q \ge q^5 + q^3$.
- **Dual-oval excess-equals-independence reduction (`graph_net_size_le_indep`):** Allowing triple points on $\bigcup \mathcal{L}_0$ within any dual oval never beats its maximum general-position subset ($\max_S (|S| - |E(G[S])|) = \alpha(G)$).
- **Non-Desarguesian Hall plane $\mathcal{H}_{16}$ (`check_quintic_quartic.py`):** Verified all $37{,}128$ line intersections of the derived Hall plane of order $Q = 16$, certified strict non-Desarguesianity ($167$ quadrangles violating the Fano axiom), and constructed an explicit minimal $11$-line low-slope extension of a Fano $7_3$ subplane inside $\mathcal{H}_{16}$ ($d = 11$, $t_2 = 34$, $t_3 = 7$, $\bar{c}_1^2 = 57$, $\bar{c}_2 = 29$, $\mathrm{exc} = -1$).

### 5. Exact Infinite-Family Determination $r^*(2^e) = 4$ (All Even Prime Powers!) & Quartic Obstructions
- **Universal Punctured Elliptic Quadric Ovoid Theorem (`quartic_no_quadratic_element`, `universal_quartic_even_char_r_star_eq_four`):** For **every** even prime power $q = 2^e \ge 2$ and any Artin–Schreier irreducible $x^2 + x + \delta$ over $\mathbb{F}_q$, the explicit punctured elliptic quadric ovoid
  $$\mathcal{O}_q := \left\{ \begin{pmatrix} a & 1 \\ a d + \delta a^2 + d^2 & d \end{pmatrix} : (a, d) \in \mathbb{F}_q^2,\; \delta a^2 + d^2 \neq 0 \right\} \subset \mathrm{GL}_2(\mathbb{F}_q)$$
  has exact cardinality $q^2 - q$ and satisfies the one-line characteristic-$2$ symplectic identity $\operatorname{tr}(M(a_1, d_1)\operatorname{adj}(M(a_2, d_2))) = \delta(a_1 + a_2)^2 + (a_1 + a_2)(d_1 + d_2) + (d_1 + d_2)^2 \neq 0$ for all $(a_1, d_1) \neq (a_2, d_2)$. Acting on the $q$ disjoint $\mathrm{PGL}_2(\mathbb{F}_q)$-orbits of $\mathbb{F}_{q^4} \setminus \mathbb{F}_{q^2}$ produces $q^3 - q^2 \ge q^3 - q^2 - q + 2$ Veronese exterior lines in complete general position (exact Chern excess $-(q - 1) \le -1$), proving **$r^*(2^e) = 4$ for EVERY even prime power $q = 2^e \ge 2$**!
- **Quartic Anti-Frobenius / Baer-Involution Obstruction (`quartic_baer_involution_conflict`):** In any quadratic tower $F \subseteq K_2 \subseteq K_4$ ($[K_2 : F] = 2$) with involution $\tau \in \operatorname{Gal}(K_4/K_2)$ (in particular $\mathbb{F}_q \subset \mathbb{F}_{q^2} \subset \mathbb{F}_{q^4}$, $\tau(x) = x^{q^2}$), **every** exterior line $L$ satisfies $L \neq L^\tau$ and $L \cap L^\tau \in \mathbb{P}^2(K_2) \subseteq \bigcup \mathcal{L}_0$. Thus no general-position exterior set in $\mathbb{P}^2(\mathbb{F}_{q^4})$ can contain any $\tau$-conjugate pair $\{L, L^{q^2}\}$.
- **Complete Even-vs-Odd Single-Conic Dichotomy (`odd_char_orthogonality_coclique_le`, `odd_char_untwisted_conic_excess_pos`) & Twisted-Conic Breakthrough ($r^*(3) = r^*(5) = r^*(7) = 4$):** On ANY $\mathbb{F}_q$-defined smooth dual conic in $\mathbb{P}^2(\mathbb{F}_{q^4})$ (projectively equivalent to $L(t) = [1 : t : t^2]$), $\mathrm{PGL}_2(\mathbb{F}_q)$ splits $\mathbb{F}_{q^4} \setminus \mathbb{F}_{q^2}$ into $q$ conflict-isolated orbits whose internal conflict graph is $\Gamma_q = \mathrm{Cay}(\mathrm{PGL}_2(\mathbb{F}_q), \operatorname{tr} = 0)$:
  - **Even $q = 2^e$ (`universal_quartic_even_char_r_star_eq_four`):** the symplectic ovoid $\mathcal{O}_q$ attains $q^2 - q$ per orbit ($|T| = q^3 - q^2$, $\mathrm{exc} = -(q - 1) \le -1$), proving $r^*(2^e) = 4$ universally.
  - **Every odd $q \ge 3$ (`odd_char_orthogonality_coclique_le`, `odd_char_untwisted_conic_excess_pos`):** double-counting on $\mathrm{PG}(3, q) = Q^+(3, q) \sqcup S \sqcup (V \setminus S)$ gives Cauchy–Schwarz $s \le q^2 - q$; at $s = q^2 - q$, the exact consecutive-integer variance identity $\sum_{p \in Q^+} (d(p) - (q - 2))(d(p) - (q - 1)) \ge 0$ forces $\sum_{p \in Q^+} d(p)^2 \ge s^2 + 2(q - 1) > s^2$, producing an instant contradiction in $V \setminus S$ and proving **$\alpha(\Gamma_q) \le q^2 - q - 1$** (sharp at $q = 3$: $\alpha(\Gamma_3) = 5$!). Summing over all $q$ orbits forces $|T| \le q^3 - q^2 - q$ and **$\mathrm{exc}(\mathcal{L}_0 \cup T) \ge +1 > 0$ for EVERY odd prime power $q \ge 3$** — establishing the complete if-and-only-if dichotomy: *an $\mathbb{F}_q$-defined smooth dual conic over $\mathbb{F}_{q^4}$ slope-lowers $\mathbb{P}^2(\mathbb{F}_q)$ if and only if $q$ is even*, and proving mathematically why twisting the conic is strictly necessary in odd characteristic!
  - **Twisted dual conics in odd characteristic** break both orbit fragmentation and $\tau$-symmetry:
    - over $\mathbb{F}_{81}$ ($q = 3$), an $\mathbb{F}_9$-twisted conic yields $17$ general-position lines ($d = 30$, $\mathrm{exc} = -1$, $r^*(3) = 4$);
    - over $\mathbb{F}_{625}$ ($q = 5$), the one-parameter conic $[1 : t : \omega t^2]$ ($\omega \in \mathbb{F}_{25} \setminus \mathbb{F}_5$) yields $97$ general-position lines ($d = 128$, $t_2 = 7663$, $t_6 = 31$, $\bar{c}_1^2 = 15129$, $\bar{c}_2 = 7565$, $\mathrm{exc} = -1$, **$r^*(5) = 4$**);
    - over $\mathbb{F}_{2401} = \mathbb{F}_7[x]/(x^4 - x - 3)$ ($q = 7$), the two-parameter $\mathbb{F}_{2401}$-twisted conic $[1 : \beta t : \alpha t^2]$ ($\beta = 1354, \alpha = 1284$, discovered via the quadratic-residue scaling quotient $(\mathbb{F}_7^\times)^2 = \{1, 2, 4\}$) yields $289$ general-position exterior lines ($d = 346$, $t_2 = 58089$, $t_8 = 57$, $\bar{c}_1^2 = 115597$, $\bar{c}_2 = 57799$, $\mathrm{exc} = -1$, **$r^*(7) = 4$**), establishing exact $r^*(q) = 4$ for every prime power $q \le 8$ and all $q = 2^e$!

| Base subplane $\Pi_0$ | Excluded fields | Minimal field / plane | Minimal line count $d$ | $(t_2, t_{q+1})$ | $(\bar{c}_1^2, \bar{c}_2)$ | Slope | Verification |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| Fano $7_3 = \mathbb{P}^2(\mathbb{F}_2)$ | $\operatorname{char} \neq 2$, $\mathbb{F}_2, \mathbb{F}_4, \mathbb{F}_8$ | **$\mathbb{F}_{16}$** ($r^*(2)=4$) & **Hall $\mathcal{H}_{16}$** | $11 = 7 + 4$ | $(34, 7)$ | $(57, 29)$ | $57/29 \approx 1.966$ | Lean 4 kernel + Python |
| $\mathbb{P}^2(\mathbb{F}_3)$ ($13_4$) | $\mathbb{F}_3, \mathbb{F}_9, \mathbb{F}_{27}$ | **$\mathbb{F}_{81}$** ($r^*(3)=4$) | $30 = 13 + 17$ | $(357, 13)$ | $(677, 339)$ | $677/339 \approx 1.997$ | Exact Python (twisted conic) |
| **$\mathbb{P}^2(\mathbb{F}_5)$ ($31_6$)** | $\mathbb{F}_5, \mathbb{F}_{25}, \mathbb{F}_{125}$ | **$\mathbb{F}_{625}$ ($r^*(5)=4$!)** | $128 = 31 + 97$ | $(7663, 31)$ | $(15129, 7565)$ | $15129/7565 \approx 1.9999$ | Exact Python on $[1 : t : \omega t^2]$ |
| **$\mathbb{P}^2(\mathbb{F}_7)$ ($57_8$)** | $\mathbb{F}_7, \mathbb{F}_{49}, \mathbb{F}_{343}$ | **$\mathbb{F}_{2401}$ ($r^*(7)=4$!)** | $346 = 57 + 289$ | $(58089, 57)$ | $(115597, 57799)$ | $115597/57799 < 2$ | Exact Python on $[1 : \beta t : \alpha t^2]$ |
| **All even $\mathbb{P}^2(\mathbb{F}_{2^e})$ ($e \ge 1$)** | $\mathbb{F}_q, \mathbb{F}_{q^2}, \mathbb{F}_{q^3}$ | **$\mathbb{F}_{q^4}$ (EXACT $r^*(2^e) = 4$!)** | $q^3 + 3$ (full: $q^3 + q + 1$) | $\mathrm{exc} = -1$ (full: $-(q-1)$) | $< 2$ | **Lean 4 (`QuinticAndQuarticTheory.lean`)** + Python ($q = 2, 4, 8$) |
| General odd $\mathbb{P}^2(\mathbb{F}_q)$ ($q \ge 9$) | $\mathbb{F}_q, \mathbb{F}_{q^2}, \mathbb{F}_{q^3}$ | **$\mathbb{F}_{q^4}$ or $\mathbb{F}_{q^5}$** ($r^*(q) \in \{4, 5\}$) | $q^3 + 3$ | $(\binom{q^3+3}{2} - (q^2+q+1)\binom{q+1}{2},\, q^2+q+1)$ | $\mathrm{exc} = -1$ | $< 2$ | **Lean 4 (`QuinticAndQuarticTheory.lean`)** |

## Reproduction

```bash
# Lean 4 verification (0 errors, 0 warnings, 0 sorry, standard axioms only)
lake env lean FiniteFieldSlopeLowering.lean
lake env lean QuinticAndQuarticTheory.lean

# Exact zero-float finite-field & Hall-plane verification
python3 check_finite_fields.py
python3 check_quintic_quartic.py
```
