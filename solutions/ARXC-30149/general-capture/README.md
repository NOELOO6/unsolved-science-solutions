# Universal Three-Cohort Absorption and Exact Seven-User Capture Optimality on an Anonymous Slotted Channel (`ARXC-30149`)

## Abstract

We push Michael J. Neely's anonymous slotted multiple-access channel capture conjecture ([arXiv:2110.09638](https://arxiv.org/pdf/2110.09638); Allerton 2022) beyond $N = 5$ in two directions: an **infinite-population structural theorem** for all $N \ge 3$, and the **complete exact resolution of $N = 7$** over all admissible real-feedback adaptive protocols.

1. **Universal Three-Cohort Absorption (Theorem 1, all $N \ge 3$):** For every integer $m \ge 1$ and every cohort partition $(3, n_1, \dots, n_m)$ with all $n_j \ge 2$ (arbitrarily many cohorts of arbitrary sizes $\ge 2$, including arbitrarily many $3$-cohorts), the exact optimal expected time to first capture—even under the full-action-matrix genie—is $z_3 \approx 1.78795491$. This simultaneously generalizes Neely's $(3, 3)$ bound and the merged $N = 5$ $(2, 3)$ bound ([PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354)) to every partition containing a $3$-cohort across all $N \ge 3$, immediately settling $(3, 4)$ and $(2, 2, 3)$ in $N = 7$, $(3, 5)$ and $(2, 3, 3)$ in $N = 8$, $(3, 6)$ and $(2, 3, 4)$ in $N = 9$, and infinitely many higher-$N$ states.
2. **Exact Real-Feedback Value of $(2, 5)$ via 1-Slot-Delayed Bellman Bootstrap (Theorem 2):** Under the full-action-matrix genie, the $(2, 5)$ cohort state achieves $\approx 1.9102 < 2$, so action-matrix conditioning alone cannot resolve $N = 7$. We introduce a rigorous **1-slot-delayed Bellman bootstrap** that leaves $K_1 = 2$ unrevealed through Slot 2 while preserving per-user independence under arbitrary persistent private randomness. Using the explicit bidegree-$(2, 5)$ polynomial potential $U(p, q) = 2 + \Psi(p, q)$, an exact algebraic collapse, AM–GM elimination of $(p, q)$, analytic convexity elimination of $r_1$, and a corner-safe quadratic contraction ($w_{11} \le (1 - Q_{\mathrm{ns}})^2$), we prove $V_{\mathrm{real}}(2, 5) = 2$.
3. **Exact Global Optimality for $N = 7$ (Theorem 3):** Combining Theorems 1 and 2 proves that every admissible real-feedback protocol for $N = 7$ initially anonymous users satisfies $\mathbb{E}[T] \ge z_7 \approx 2.2754313905$, matching Neely's recursive splitting protocol, attained at a unique algebraic probability $p_7^* \approx 0.16662853$ certified by Descartes' rule of signs (`----+++++++++` for all $z \in [1, 2]$).
4. **Formal Verification & Scope:** Every algebraic, calculus, Padé-log, Taylor-exponential, AM–GM, Bernstein-positivity (for $z_3$, $\Psi$, Case 1 middle strip, Case II slope, and Case 4 quartic), corner-contraction, and Descartes identity is formally verified in Lean 4.36 ([GeneralCapture.lean](GeneralCapture.lean), zero `sorry`, standard axioms only), alongside a zero-float `fractions.Fraction` Python certificate ([check_capture.py](check_capture.py)) running in under $0.5\text{ s}$. **Limitations:** Neely's unrestricted conjecture for general $N \ge 8$ remains open (this work constitutes a major reduction and exact $N = 7$ + all-$3$-cohort resolution, not a claim of all-$N$ closure).

---

## 1. Statement and Status Across Population Sizes

Consider $N$ initially indistinguishable (anonymous) users sharing a slotted multiple-access channel with **exact transmitter-count feedback** $K(t) \in \{0, 1, \dots, N\}$ observed publicly after each discrete slot $t = 1, 2, \dots$. Each user $i \in \{1, \dots, N\}$ holds an independent, identically distributed persistent private random tape $\omega_i$, and at slot $t$ decides whether to transmit ($1$) or remain silent ($0$) as a deterministic function of $(\omega_i, K(1), \dots, K(t-1))$. Capture occurs at the first slot $T := \inf\{t \ge 1 : K(t) = 1\}$; the objective is to minimize $\mathbb{E}[T]$.

Neely [1, 2] defined recursive splitting values $z_N$ ($z_1 = 1$, $z_2 = 2$, and recursively choosing a symmetric transmission probability $p_N^*$, restarting on $K \in \{0, N\}$, succeeding on $K = 1$, isolating a singleton on $K = N - 1$ for cost $1$, and silencing one side of any other split $(k, N-k)$ for cost $\min(z_k, z_{N-k})$), proved optimality for $N \in \{1, 2, 3, 4, 6\}$ via virtual users with enhanced capabilities, and conjectured optimality for all $N \ge 1$. Subsequent work ([PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354)) resolved $N = 5$.

| Population size $N$ | Optimal expected slots | Status | Attribution |
| :---: | :---: | :--- | :--- |
| $N = 1$ | $1$ | Proved optimal | Neely [1, 2] |
| $N = 2$ | $2$ | Proved optimal | Neely [1, 2] |
| $N = 3$ | $z_3 \approx 1.78795491$ | Proved optimal | Neely [1, 2] |
| $N = 4$ | $z_4 \approx 2.13454267$ | Proved optimal | Neely [1, 2] |
| $N = 5$ | $z_5 \approx 2.15575162$ | Proved optimal | NOELOO6 [3] |
| $N = 6$ | $z_6 \approx 2.26245841$ | Proved optimal | Neely [1, 2] |
| **$N = 7$** | **$z_7 \approx 2.27543139$** | **Proved optimal** | **This work (Theorems 1–3)** |
| All $(3, n_1, \dots, n_m)$, $n_j \ge 2$ | $z_3 \approx 1.78795491$ | **Proved optimal (all $N \ge 3$)** | **This work (Theorem 1)** |
| All even $(2m_1, \dots, 2m_r)$ | $\ge 2$ (tight when some $m_j = 1$) | Proved (Lean-formalized here) | Neely [1, 2]; Lean core in [GeneralCapture.lean](GeneralCapture.lean) |
| General $N \ge 8$ | Conjectured $z_N$ | **Open** | Remaining frontier (see Section 6) |

### Main Theorems

- **Theorem 1 (Universal Three-Cohort Absorption).** *For every $m \ge 1$ and every cohort partition $(3, n_1, \dots, n_m)$ with $n_j \ge 2$ for all $j = 1, \dots, m$, every admissible adaptive protocol—even when granted a full-action-matrix genie revealing every individual user's past action—satisfies $\mathbb{E}[T] \ge z_3$, attained by silencing all other cohorts and running the optimal three-user protocol on the triple.*
- **Theorem 2 (Exact Real-Feedback Value of $(2, 5)$).** *Starting from two distinguishable anonymous cohorts of sizes $2$ and $5$, every admissible adaptive protocol observing exact transmitter-count feedback $K(t) \in \{0, \dots, 7\}$ (with arbitrary memory and persistent independent private randomness per user) satisfies $\mathbb{E}[T] \ge 2$, attained by silencing the five-user cohort and running the optimal two-user protocol on the pair.*
- **Theorem 3 (Global Optimality for Seven Anonymous Users).** *Every admissible real-feedback protocol for $N = 7$ initially anonymous users satisfies $\mathbb{E}[T] \ge z_7$, where*

$$z_7 := \inf_{0 < p < 1} \frac{1 + 2\big[21p^2(1-p)^5 + 21p^5(1-p)^2\big] + z_3\big[35p^3(1-p)^4 + 35p^4(1-p)^3\big] + 7p^6(1-p)}{1 - p^7 - (1-p)^7}.$$

*The infimum is attained at a unique algebraic probability $p_7^* \approx 0.16662853$ with exact rational enclosure $2.2754310000 \le z_7 \le 2.2754313912$ ($\frac{2{,}275{,}431}{1{,}000{,}000} \le z_7 \le \frac{2{,}844{,}289{,}239}{1{,}250{,}000{,}000}$; numerically $z_7 \approx 2.2754313905$).*

---

## 2. Method Overview, Exact `z_3` Enclosure, and Virtual-User Baseline

### Exact Rational Enclosure of $z_3$

Let $A_3(q) := q^3 + (1 - q)^3$, $S_3(q) := 3q(1 - q)^2$, and $F_3(q, z) := 2 - z + (z - 1)A_3(q) - S_3(q)$. By definition $z_3 = \inf_{0 < q < 1} \frac{2 - A_3(q) - S_3(q)}{1 - A_3(q)}$ and $F_3(q, z_3) \ge 0$ for all $q \in [0, 1]$. Define the exact rationals

$$Z_{\mathrm{lo}} := \frac{893{,}977}{500{,}000} = 1.787954, \qquad Z_{\mathrm{hi}} := \frac{20{,}303{,}569}{11{,}355{,}750} \approx 1.7879549127.$$

- **Upper bound ($z_3 \le Z_{\mathrm{hi}}$):** Direct evaluation at $q = 103/250$ (`z3_upper_witness` in [GeneralCapture.lean](GeneralCapture.lean)).
- **Lower bound ($Z_{\mathrm{lo}} \le z_3$):** Exact cubic sum-of-squares factorization on $[0, 1]$ (`z3_lower_witness` in [GeneralCapture.lean](GeneralCapture.lean), independently re-certified in 11 Bernstein intervals in [check_capture.py](check_capture.py)):

$$F_3(q, Z_{\mathrm{lo}}) = \left(q - \frac{1{,}029{,}929}{2{,}500{,}000}\right)^2\!\left(\frac{14{,}730{,}081}{2{,}500{,}000} - 3q\right) + \left(\frac{11{,}414{,}492{,}721{,}679}{15{,}625{,}000{,}000{,}000{,}000{,}000} - \frac{1{,}076{,}379}{6{,}250{,}000{,}000{,}000}q\right) \ge 0.$$

### Neely's Two-Virtual-User Identity (All Even Partitions)

For completeness (and because it immediately settles $(2, 6)$ in $N = 8$, $(2, 8)$ in $N = 10$, and every all-even partition $(2m_1, \dots, 2m_r)$), grouping half of each even cohort into two indistinguishable enhanced virtual users sending $X_1, X_2 \in \mathbb{Z}_{\ge 0}$ packets with common law $(p_0, p_1, p_2, \dots)$ gives the one-slot Bellman identity (`neely_two_virtual_user_bellman` in [GeneralCapture.lean](GeneralCapture.lean)):

$$1 + 2\sum_{k \ge 0} p_k^2 + 1 \cdot \left(1 - \sum_{k \ge 0} p_k^2 - 2p_0 p_1\right) = 2 + (p_0 - p_1)^2 + \sum_{k \ge 2} p_k^2 \ge 2.$$

This argument requires $\gcd(n_1, \dots, n_r) \ge 2$ and therefore cannot apply to odd-size mixtures such as $(2, 5)$ or $(3, 4)$.

---

## 3. Proof of Theorem 1: Universal Three-Cohort Absorption (All $N \ge 3$)

### Potential Function and One-Slot Full-Genie Drift

Conditioning on the realized full binary action matrix $M_t \in \{0, 1\}^{N \times t}$ fixes all public feedback deterministically, so the event $\mathcal{E}_{M_t}$ factors across users' private tapes $\omega_1, \dots, \omega_N$; conditional on $M_t$, the private tapes remain mutually independent and users sharing identical action rows have identical conditional slot-$(t+1)$ transmission probabilities (action-matrix conditioning lemma, cf. [3]).

Define a bounded adapted potential $V_t$:
- $V_t = 0$ if capture has occurred ($T \le t$);
- $V_t = z_3$ if $T > t$ and the live cohort partition contains at least one $3$-cohort and no singleton ($1$-cohort);
- $V_t = 1$ for every other live partition.

Only states with $V_t = z_3$ are nontrivial. Suppose such a state has $k \ge 1$ cohorts of size $3$ (with transmission probabilities $q_1, \dots, q_k \in [0, 1]$) and $m \ge 0$ other cohorts of sizes $n_1, \dots, n_m \in \{2, 4, 5, \dots\}$ (with probabilities $p_1, \dots, p_m \in [0, 1]$). Designate one $3$-cohort with probability $q$ (chosen by the 4-case rule below), and let $P_0, P_1, R$ denote the probabilities that the remaining non-designated cohorts collectively produce $0$ transmitters, $1$ transmitter, and no singleton split, respectively.

If the designated $3$-cohort does not split (probability $A_3(q)$) and no non-designated cohort produces a singleton (probability $R$), then the next partition still contains a $3$-cohort and has no singleton ($V_{t+1} = z_3$); this event is disjoint from capture ($K_{t+1} = 1$, probability $S_* = P_0 S_3(q) + P_1 (1 - q)^3$). Every remaining outcome has $V_{t+1} \ge 1$. Thus $1 + \mathbb{E}[V_{t+1} \mid M_t] \ge z_3$ reduces to showing

$$2 - z_3 + (z_3 - 1) R A_3(q) - P_0 S_3(q) - P_1 (1 - q)^3 \ge 0.$$

If any non-designated cohort has transmission probability $1$, then $P_0 = P_1 = 0$ and the left-hand side is $\ge 2 - z_3 > 0$. Otherwise, every non-designated cohort $j$ has $p_j \in [0, 1)$ and finite odds $t_j := p_j / (1 - p_j) \ge 0$. Set

$$x_j := n_j \ln(1 + t_j), \qquad y_j := n_j t_j, \qquad \Delta_j := \frac{R_{n_j}(p_j)}{(1 - p_j)^{n_j}} - 1,$$

where $\Delta_2(t) = t^2$, $\Delta_3(t) = t^3$, and $\Delta_n(t) = (1 + t)^n - 1 - n t - n t^{n-1}$ for $n \ge 4$. Then $X := \sum_j x_j \ge 0$ satisfies $P_0 = e^{-X}$, $P_1 = P_0 \sum_j y_j$, and $R = P_0 \prod_j (1 + \Delta_j) \ge P_0\big(1 + \sum_j \Delta_j\big)$ (`prod_one_add_ge_one_add_sum`).

### Universal Single-Cohort Log-Odds Inequalities

Fix $\beta := \frac{39}{50} < Z_{\mathrm{lo}} - 1 \le z_3 - 1$. Using the exact rational Padé lower bound

$$\mathrm{padeLog}(t) := \frac{3t(2 + t)}{6 + 6t + t^2} \le \ln(1 + t) \qquad (\forall t \ge 0)$$

(proved in `pade_log_lower_bound` via $\frac{d}{dt}[\ln(1+t) - \mathrm{padeLog}(t)] = \frac{t^4}{(1+t)(6+6t+t^2)^2} \ge 0$), we establish $y_j \le \alpha x_j + \beta \Delta_j$ across all cohort sizes:

1. **Every $n \ge 4$ (`delta_n_ge_three_halves_n_sq`, `cohort_n_ge_4_log_odds`):** By the binomial theorem on $\{0, 1, 2, n-1\} \subseteq \{0, \dots, n\}$, $\Delta_n(t) \ge \binom{n}{2} t^2 \ge \frac{3}{2} n t^2$, and $\ln(1 + t) \ge t - \frac{t^2}{2}$ (`log_one_add_ge_sub_half_sq`), yielding $n t \le n \ln(1 + t) + \frac{1}{3}\Delta_n(t) \le \alpha n \ln(1 + t) + \beta \Delta_n(t)$ for every $\alpha \ge 1$ and $\beta \ge \frac{1}{3}$.
2. **$n = 2$ (`cohort_n2_log_odds`):** Differentiating $2\alpha \ln(1 + t) + \beta t^2 - 2t$ gives numerator $2(\alpha - 1) + 2(\beta - 1)t + 2\beta t^2 \ge 0$ for all $t \ge 0$ whenever $\alpha \ge 1 + \frac{(1 - \beta)^2}{4\beta} = \frac{7{,}921}{7{,}800} \approx 1.0155$.
3. **$n = 3$ (`cohort_n3_case1`–`cohort_n3_case4`):** Define the strictly nested intervals $I_3 := (6/25, 16/25) \subset I_2 := (3/20, 2/3) \subset I_1 := (7/100, 7/10)$, corresponding to odds ranges $(6/19, 16/9) \subset (3/17, 2) \subset (7/93, 7/3)$.
   - For $t \in [0, t_{\mathrm{lo}}]$ with $t_{\mathrm{lo}} \le 2/5$, $g(t) = (\alpha - 1) - t + \beta t^2 + \beta t^3$ is strictly decreasing (`cohort_n3_small_t`), so $f(t) = 3\alpha \ln(1+t) + \beta t^3 - 3t \ge 0$ reduces to checking the single endpoint $t_{\mathrm{lo}}$ via $\mathrm{padeLog}$.
   - For $t \ge t_{\mathrm{hi}} \ge 1$, $g(t)$ is strictly increasing (`cohort_n3_large_t`), reducing to $g(t_{\mathrm{hi}}) \ge 0$ and $f(t_{\mathrm{hi}}) \ge 0$ via $\mathrm{padeLog}$.
   - Globally (Case 4, $\alpha_4 = 1159/1000$), clearing denominators of $3\alpha_4\,\mathrm{padeLog}(t) + \beta t^3 - 3t$ yields the exact positive quartic SOS around $t_0 = 593/1000$ (`cohort_n3_case4`).

### Four-Case Designation Rule and Exact Bivariate Polynomial Certification

Partition the multiset of $3$-cohort probabilities $\{q_1, \dots, q_k\}$ into four exhaustive cases:
- **Case 1 ($\le 1$ value in $I_1$):** Pick that value (if any) as $q \in [0, 1]$; every non-designated cohort satisfies $\alpha_1 = 259/250$, $X \ge 0$.
- **Case 2 ($\ge 2$ in $I_1$, $\le 1$ in $I_2$):** Pick the one in $I_2$ (if any, else one in $I_1$) as $q \in [7/100, 7/10]$; another lies in $I_1$, forcing $X \ge 3\ln(1 + 7/93) \ge 3\,\mathrm{padeLog}(7/93) =: X_{\min, 2}$, with $\alpha_2 = 539/500$.
- **Case 3 ($\ge 2$ in $I_2$, $\le 1$ in $I_3$):** Pick $q \in [3/20, 2/3]$; another lies in $I_2$, forcing $X \ge 3\,\mathrm{padeLog}(3/17) =: X_{\min, 3}$, with $\alpha_3 = 561/500$.
- **Case 4 ($\ge 2$ in $I_3$):** Pick $q \in [6/25, 16/25]$; another lies in $I_3$, forcing $X \ge 3\,\mathrm{padeLog}(6/19) =: X_{\min, 4}$, with $\alpha_4 = 1159/1000$.

By `universal_3cohort_aggregation`, $P_1 \le \alpha P_0 X + \beta(R - P_0)$. Since $(z_3 - 1)A_3(q) - \beta(1 - q)^3 \ge 0$ and $R \ge P_0$:
- On the Case 1 middle strip $q \in [411/1000, 3/5]$, `case1_middle_strip_nonpos` certifies $C_{\mathrm{hi}}(q) + \alpha_1 (1 - q)^3 \le 0$ directly in Lean 4, so `universal_3cohort_middle_strip_reduction` proves the drift is nondecreasing in $X \ge 0$ and hence $\ge F_3(q, z_3) \ge 0$ with zero exponentials.
- On the Case 1 outer strips and all of Cases 2–4, substituting $e^X \ge E_5(X) := \sum_{k=0}^5 X^k/k!$ (`exp_ge_E5`) and $z_3 \le Z_{\mathrm{hi}}$ (`universal_3cohort_E5_reduction`) reduces the drift to certifying the degree-$(3, 5)$ polynomial

$$B_{2\mathrm{D}}(\alpha, q, X) := (2 - Z_{\mathrm{hi}}) E_5(X) + \big((Z_{\mathrm{hi}} - 1)A_3(q) - S_3(q)\big) - \alpha(1 - q)^3 X \ge 0.$$

By `B2D_tail_X_ge_3`, $B_{2\mathrm{D}}(\alpha, q, X) \ge B_{2\mathrm{D}}(\alpha, q, 3)$ for all $X \ge 3$. Exact rational Bernstein certification in [check_capture.py](check_capture.py) closes all four cases on $X \in [X_{\min}, 3]$ with strict positive margins:

| Case | $\alpha$ | Domain in $q$ | $X_{\min}$ (exact Padé lower bound) | Subdivisions | Min Bernstein bound |
| :--- | :---: | :---: | :---: | :---: | ---: |
| Case 1 (middle strip) | $259/250$ | $[411/1000, 3/5]$ | all $X \ge 0$ (monotone) | $1$ interval (in Lean 4) | $3.481 \times 10^{-4}$ |
| Case 1 (left outer) | $259/250$ | $[0, 411/1000]$ | $0$ | $15$ rectangles | $4.395 \times 10^{-6}$ |
| Case 1 (right outer) | $259/250$ | $[3/5, 1]$ | $0$ | $1$ rectangle | $1.447 \times 10^{-1}$ |
| Case 2 | $539/500$ | $[7/100, 7/10]$ | $3\,\mathrm{padeLog}(7/93) \approx 0.21771$ | $8$ rectangles | $9.551 \times 10^{-5}$ |
| Case 3 | $561/500$ | $[3/20, 2/3]$ | $3\,\mathrm{padeLog}(3/17) \approx 0.48755$ | $7$ rectangles | $2.235 \times 10^{-4}$ |
| Case 4 | $1159/1000$ | $[6/25, 16/25]$ | $3\,\mathrm{padeLog}(6/19) \approx 0.82328$ | $6$ rectangles | $1.195 \times 10^{-3}$ |

Optional stopping on the bounded supermartingale $V_t \in [0, z_3]$ concludes $\mathbb{E}[T] \ge z_3$. $\square$

---

## 4. Proof of Theorem 2: Exact Real-Feedback Value $V_{\mathrm{real}}(2, 5) = 2$

### Why Action-Matrix Conditioning Fails and How 1-Slot Delay Fixes It

In the two-cohort state $(2, 5)$ (cohort $A$ of size $2$, cohort $B$ of size $5$), a full-action-matrix genie reveals $(k_A, k_B) = (1, 1)$ immediately upon $K_1 = 2$, granting remaining cost $1$ instead of keeping $(1, 1)$ indistinguishable from $(2, 0)$ and $(0, 2)$; numerically $V_{\mathrm{genie}}(2, 5) \approx 1.9102 < 2$.

To capture the real count-feedback obstruction rigorously without infinite belief trees, define for each $(p, q) \in [0, 1]^2$:

$$V^*(p, q) := \inf\big\{\mathbb{E}_\pi[T] : \pi \text{ admissible real-feedback protocol on } (2, 5) \text{ with Slot-1 probs } (p, q)\big\},$$

and let $V_{\inf} := \inf_{(p, q) \in [0, 1]^2} V^*(p, q)$. Fix any admissible protocol $\pi$ with Slot-1 probabilities $(p, q)$. On every event with $K_1 \ne 2$, we condition on the full Slot-1 action vector $M_1$:
- $K_1 = 1$ (prob $S_{25}(p, q)$): capture, remaining cost $0$;
- $(k_A, k_B) \in \{(0, 0), (0, 5), (2, 5)\}$ (prob $Q_{\mathrm{ns}} - w_{20}$): still $(2, 5)$, remaining cost $\ge V_{\inf}$;
- $(k_A, k_B) \in \{(0, 3), (2, 2), (2, 3)\}$ (prob $Q_{223} - w_{02}$): partition $(2, 2, 3)$, remaining cost $\ge z_3$ by Theorem 1;
- all other $K_1 \ne 1, 2$: live state, remaining cost $\ge 1$.

On the **single ambiguous event $K_1 = 2$**, we do **not** reveal $(k_A, k_B)$ before Slot 2. Because the only public symbol seen after Slot 1 is the fixed constant $K_1 = 2$, each user's Slot-2 action is a deterministic function of its own private tape $\omega_i$ and the constant $K_1 = 2$. Consequently, the 7 action pairs $(X_i, X'_i)$ remain **mutually independent across all 7 users** and identically distributed within $A$ (parameterized by $(p, r_1, r_0)$) and within $B$ (parameterized by $(q, s_1, s_0)$), even under arbitrary persistent private randomness! Conditioning on the Slot-1 action vector inside $K_1 = 2$ yields three exact branch lower bounds sharing the same Slot-2 probabilities $(r_1, r_0, s_1, s_0) \in [0, 1]^4$:
1. **Branch $(2, 0)$ (prob $w_{20} = p^2(1-q)^5$):** Conditional on $(2, 0)$, the sub-protocol from Slot 2 onward is an admissible real-feedback protocol on $(2, 5)$ with Slot-2 probabilities $(r_1, s_0)$, so $\mathbb{E}[T - 1 \mid \mathcal{E}_{2, 0}] \ge V^*(r_1, s_0)$.
2. **Branch $(1, 1)$ (prob $w_{11} = 10p(1-p)q(1-q)^4$):** Capture occurs in Slot 2 iff $K_2 = 1$ (prob $P_{K_2=1}(r_1, r_0, s_1, s_0)$); otherwise $T \ge 3$, giving $\mathbb{E}[T - 1 \mid \mathcal{E}_{1, 1}] \ge 2 - P_{K_2=1}(r_1, r_0, s_1, s_0)$.
3. **Branch $(0, 2)$ (prob $w_{02} = 10(1-p)^2 q^2 (1-q)^3$):** Partition is $(2, 2, 3)$ with Slot-2 probabilities $(r_0, s_1, s_0)$. Expanding Slot 2 and applying Theorem 1 to no-split outcomes gives $\mathbb{E}[T - 1 \mid \mathcal{E}_{0, 2}] \ge z_3 + C_{02}(r_0, s_1, s_0; z_3)$.

### Explicit Bootstrap Potential and Exact Algebraic Collapse

Define the explicit bidegree-$(2, 5)$ excess polynomial

$$\Psi(p, q; z) := Q_{\mathrm{ns}}(p, q) + (z - 1) Q_{223}(p, q) + \frac{1}{2} w_{11}(p, q) - S_{25}(p, q), \qquad U(p, q) := 2 + \Psi(p, q; z_3).$$

Writing $\Psi(p, q; z) = A_2(q; z) p^2 + A_1(q; z) p + A_0(q; z)$ (`psi25_quadratic_decomp`), we prove completely inside Lean 4 that $A_2(q; Z_{\mathrm{lo}}) > 0$ (`A2_pos_on_unit`, 2 intervals) and $4 A_2(q; Z_{\mathrm{lo}}) A_0(q; Z_{\mathrm{lo}}) - A_1(q; Z_{\mathrm{lo}})^2 = q^2 D_8(q) \ge 0$ (`disc25_nonneg_on_unit`, 2 intervals), proving $\Psi(p, q; z_3) \ge \Psi(p, q; Z_{\mathrm{lo}}) \ge 0$ everywhere on $[0, 1]^2$ (`psi25_nonneg`, `psi25_monotone_z`).

Now substitute $U$ into the 1-slot-delayed Bellman operator. By the exact `ring` identity `bootstrap_algebraic_collapse`:

$$\mathcal{B}[U](p, q) - U(p, q) = w_{20}(p, q)\,\Psi(r_1, s_0; z_3) + w_{11}(p, q)\!\left(\frac{1}{2} - P_{K_2=1}(r_1, r_0, s_1, s_0)\right) + w_{02}(p, q)\, C_{02}(r_0, s_1, s_0; z_3).$$

Because $2\, w_{20}(p, q)\, w_{02}(p, q) = \frac{1}{5} w_{11}(p, q)^2$ identically, AM–GM (`am_gm_pq_elimination`) eliminates $(p, q)$ completely, reducing $\mathcal{B}[U] \ge U$ to the 4-variable discriminant inequality

$$2\,\Psi(r_1, s_0; Z_{\mathrm{lo}})\, C_{02}(r_0, s_1, s_0; Z_{\mathrm{hi}}) \ge 5\,\max\!\left(0,\; P_{K_2=1}(r_1, r_0, s_1, s_0) - \frac{1}{2}\right)^2.$$

### Cutoff on $s_0 \ge 4/25$ and Analytic Elimination of $r_1$

Write $P_{K_2=1}(r_1, r_0, s_1, s_0) = r_1 a + (1 - r_1) b$ where $a = (1 - r_0)(1 - s_1)(1 - s_0)^4$ and $b = (r_0 + s_1 - 2r_0 s_1)(1 - s_0)^4 + 4(1 - r_0)(1 - s_1)s_0(1 - s_0)^3$. Note $a + b \le 1$ (`a25_add_b25_le_one`).

1. **$s_0 \in [4/25, 1]$ (`s0_cutoff_bound`):** Both $(1 - s_0)^4 \le (21/25)^4 < 1/2$ and $4 s_0(1 - s_0)^3 \le 27/64 < 1/2$, so $a \le 1/2$ and $b \le 1/2$, hence $P_{K_2=1} \le 1/2$ automatically.
2. **$s_0 \in [0, 4/25]$ (`r1_analytic_elimination`):** For fixed $(r_0, s_1, s_0)$ with $P_{K_2=1}(r_1) > 1/2$, since $a + b \le 1$, exactly one of $a > 1/2$ or $b > 1/2$ holds. Define the quadratic $Q(r_1) := 2 C_{02} \Psi(r_1, s_0; Z_{\mathrm{lo}}) - 5(P_{K_2=1}(r_1) - 1/2)^2$ and its crossover root $r_{\mathrm{crit}} := \frac{1/2 - b}{a - b}$ where $P_{K_2=1}(r_{\mathrm{crit}}) = 1/2$. Expanding $Q$ in Taylor series around $r_{\mathrm{crit}}$ gives

$$Q(r_1) = 2 C_{02}\,\Psi(r_{\mathrm{crit}}, s_0) + 2 C_{02}\,\Psi'(r_{\mathrm{crit}}, s_0)\,(r_1 - r_{\mathrm{crit}}) + L_2(r_0, s_1, s_0)\,(r_1 - r_{\mathrm{crit}})^2,$$

where $L_2(r_0, s_1, s_0) := 2 C_{02}(r_0, s_1, s_0; Z_{\mathrm{hi}}) A_2(s_0; Z_{\mathrm{lo}}) - 5(a - b)^2$.
- **Case I ($a > 1/2 > b$):** Then $r_1 \ge r_{\mathrm{crit}} \ge 1/2$. By the exact identity $\Psi'(1/2, s_0) = A_2(s_0) + A_1(s_0) = 5 s_0(1 - s_0)^4 \ge 0$ (`psi25_deriv_half`) and $A_2 > 0$, we have $\Psi'(r_{\mathrm{crit}}, s_0) \ge 0$, so the linear term is $\ge 0$.
- **Case II ($b > 1/2 > a$):** Then $r_1 \le r_{\mathrm{crit}} = \frac{b - 1/2}{b - a} \le 1 - \frac{1}{2(1 - s_0)^4}$ by `caseII_crossover_ineq`, which proves $b + a\big(2(1 - s_0)^4 - 1\big) \le (1 - s_0)^4$ on $[0, 4/25]$ from $(1 - s_0)^4 - \big[4s_0(1 - s_0)^3 + (1 - s_0)^4(2(1 - s_0)^4 - 1)\big] = 2(1 - s_0)^3 s_0\big((2 - 10s_0) + s_0^2(10 - 5s_0) + s_0^4\big) \ge 0$. The single-interval Lean 4 Bernstein bound `caseII_slope_nonpos` proves $\Psi'\!\left(1 - \frac{1}{2(1-s_0)^4}, s_0\right) \le 0$ on $[0, 4/25]$, so $\Psi'(r_{\mathrm{crit}}, s_0) \le 0$ and the linear term is again $\ge 0$.

Thus $Q(r_1) \ge 0$ reduces purely to $C_{02}(r_0, s_1, s_0; Z_{\mathrm{hi}}) \ge 0$ on $[0, 1]^2 \times [0, 4/25]$ and $L_2(r_0, s_1, s_0) \ge 0$ on $[0, 1]^2 \times [0, 4/25] \cap \{\max(a, b) > 1/2\}$. In [check_capture.py](check_capture.py), exact rational 3D tensor Bernstein branch-and-bound certifies $C_{02} > 0$ across $[0, 1]^2 \times [0, 4/25]$ in **8 positive boxes** (+3 symmetry-pruned, minimum Bernstein coefficient $0.014746 > 0$) and certifies $L_2 \ge 0$ on $\{\max(a, b) > 1/2\}$ in **10 positive $L_2$-boxes** (minimum Bernstein coefficient $0.004654 > 0$), **6 inactive boxes** (where $\max(a, b) \le 1/2$), and **2 symmetry-pruned boxes** ($r_0 \leftrightarrow s_1$).

### Corner-Safe Infimum Contraction (`bootstrap_corner_contraction`)

Let $-\eta := \inf_{(p, q) \in [0, 1]^2}\big(V^*(p, q) - U(p, q)\big)$. Because $V^* \ge 1$ and $U \le 3$, we have $\eta \le 2$. Suppose for contradiction $\eta > 0$, and set $\delta := \min(1/4, \eta/2) > 0$.
- From our delayed Bellman inequality $\mathcal{B}[U] \ge U$, every $(p, q) \in [0, 1]^2$ satisfies $V^*(p, q) \ge U(p, q) - \eta\, Q_{\mathrm{ns}}(p, q)$.
- On $\{Q_{\mathrm{ns}} \le 1 - \delta\}$, this gives $V^*(p, q) \ge 2 - \eta + \eta\delta$. On $\{Q_{\mathrm{ns}} > 1 - \delta\}$, `psi25_ge_two_Qns_sub_one` gives $\Psi(p, q) \ge 2 Q_{\mathrm{ns}} - 1 \ge 1 - 2\delta \ge 1/2 \ge \eta\delta$, so $V^*(p, q) \ge U(p, q) - \eta \ge 2 - \eta + \eta\delta$. Hence $V_{\inf} \ge 2 - \eta + \eta\delta$.
- Finally, on $\{Q_{\mathrm{ns}} > 1 - \delta\}$, applying the direct 1-slot lower bound using $V_{\inf}$ on every no-split branch gives $V^*(p, q) - U(p, q) \ge Q_{\mathrm{ns}}(V_{\inf} - 2) - \frac{1}{2} w_{11}(p, q)$. By `w11_le_sq_one_sub_Qns`, $w_{11}(p, q) \le \varepsilon^2$ where $\varepsilon := 1 - Q_{\mathrm{ns}} < \delta \le \eta/2$, whence

$$Q_{\mathrm{ns}}(-\eta + \eta\delta) - \frac{1}{2}\varepsilon^2 = -\eta + \eta\delta + \varepsilon\Big(\eta(1 - \delta) - \frac{1}{2}\varepsilon\Big) \ge -\eta + \eta\delta.$$

Thus $V^*(p, q) - U(p, q) \ge -\eta + \eta\delta$ uniformly across all of $[0, 1]^2$, contradicting $-\eta = \inf(V^* - U)$. Therefore $\eta \le 0$, proving $V^*(p, q) \ge 2 + \Psi(p, q; z_3) \ge 2$ for all $(p, q) \in [0, 1]^2$. $\square$

---

## 5. Proof of Theorem 3: Exact Seven-User Optimality and Descartes Uniqueness

For $N = 7$ initially anonymous users transmitting in Slot 1 with common conditional probability $p \in (0, 1)$, the possible transmitter counts $K_1 \in \{0, \dots, 7\}$ lead to:
- $K_1 \in \{0, 7\}$ (prob $p^7 + (1 - p)^7$): still single cohort $\{7\}$;
- $K_1 = 1$ (prob $7p(1 - p)^6$): immediate capture (cost $0$);
- $K_1 \in \{2, 5\}$ (prob $21p^2(1 - p)^5 + 21p^5(1 - p)^2$): partition $(2, 5)$, remaining cost $\ge 2$ by Theorem 2;
- $K_1 \in \{3, 4\}$ (prob $35p^3(1 - p)^4 + 35p^4(1 - p)^3$): partition $(3, 4)$, remaining cost $\ge z_3$ by Theorem 1;
- $K_1 = 6$ (prob $7p^6(1 - p)$): partition $(1, 6)$, remaining cost $\ge 1$.

By `n7_bellman_bound` and the same telescoping/monotone-convergence argument as Theorem 1 (with bounded potential $V_0 = z_7$, restarting on $K_1 \in \{0, 7\}$, and substituting Theorems 1–2 on nontrivial splits), every admissible real-feedback protocol satisfies $\mathbb{E}[T] \ge z_7$, attained by Neely's recursive splitting protocol.

### Algebraic Uniqueness of $p_7^*$ via Descartes' Rule of Signs

Substituting odds $t := p / (1 - p) \in (0, \infty)$ yields $R_7(t; z) = N_7(t; z) / D_7(t)$ where

$$N_7(t; z) = 1 + 7t + 63t^2 + 35(1 + z)t^3 + 35(1 + z)t^4 + 63t^5 + 14t^6 + t^7,$$

$$D_7(t) = 7t + 21t^2 + 35t^3 + 35t^4 + 21t^5 + 7t^6.$$

Because swapping $p \leftrightarrow 1 - p$ ($t \leftrightarrow 1/t$) preserves $D_7$ and all splits except $7p^6(1-p) < 7p(1-p)^6$ for $p < 1/2$, every global minimizer lies in $t \in (0, 1)$. Under the Möbius bijection $t = v / (1 + v)$ mapping $v \in (0, \infty)$ onto $t \in (0, 1)$, the cleared derivative numerator $P_7(v; z) := (1 + v)^{12}\big(N_7'(t; z) D_7(t) - N_7(t; z) D_7'(t)\big) = \sum_{k=0}^{12} c_k(z) v^k$ (`n7_mobius_derivative_identity` in [GeneralCapture.lean](GeneralCapture.lean)) has affine coefficients:

| Degree $k$ | $0$ | $1$ | $2$ | $3$ | $4$ | $5$ | $6$ | $7$ | $8$ | $9$ | $10$ | $11$ | $12$ |
| :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| $c_k(1)$ | $-7$ | $-126$ | $-735$ | $-1{,}610$ | $+1{,}155$ | $+14{,}700$ | $+38{,}171$ | $+56{,}238$ | $+56{,}490$ | $+43{,}610$ | $+26{,}670$ | $+11{,}130$ | $+2{,}205$ |
| $c_k(2)$ | $-7$ | $-126$ | $-735$ | $-1{,}120$ | $+7{,}035$ | $+45{,}570$ | $+130{,}781$ | $+229{,}698$ | $+263{,}760$ | $+197{,}470$ | $+91{,}350$ | $+22{,}890$ | $+2{,}205$ |
| Sign on $z \in [1, 2]$ | $-$ | $-$ | $-$ | $-$ | $+$ | $+$ | $+$ | $+$ | $+$ | $+$ | $+$ | $+$ | $+$ |

By `n7_descartes_sign_pattern`, the coefficient sequence has **exact sign pattern `----+++++++++`** (a single sign change) for every $z \in [1, 2]$, so by Descartes' rule of signs $R_7(t; z_3)$ has a unique critical point on $(0, 1)$: $t_7^* \approx 0.19994532$, $p_7^* = t_7^* / (1 + t_7^*) \approx 0.16662853$. Evaluating $R_7(199945/1000000; Z_{\mathrm{hi}})$ and certifying $N_7(t; Z_{\mathrm{lo}}) - \frac{2275431}{1000000} D_7(t) > 0$ on $[0, 1]$ (12 Bernstein intervals in [check_capture.py](check_capture.py)) gives the exact rational enclosure

$$2.2754310000 \le z_7 \le 2.2754313912 \qquad (z_7 \approx 2.2754313905). \quad \square$$

---

## 6. Limitations, Empirical Frontier ($N \ge 8$), and Open Scope

We state the exact boundaries of our verified results honestly:

1. **What is rigorously proved and formally verified:**
   - **Theorem 1:** Exact full-genie optimality $V(3, n_1, \dots, n_m) = z_3$ for **all** $N \ge 3$ and **all** partitions containing a $3$-cohort (with $n_j \ge 2$).
   - **Theorem 2:** Exact real-feedback optimality $V_{\mathrm{real}}(2, 5) = 2$.
   - **Theorem 3:** Exact real-feedback optimality $\mathbb{E}[T] \ge z_7$ for **$N = 7$** and uniqueness of $p_7^*$.
   - **Lean 4 vs. exact rational Python split:** All calculus, Padé-log, Taylor-exp, binomial, additive-aggregation, univariate/strip Bernstein (including full in-Lean proofs of $Z_{\mathrm{lo}} \le z_3$, $\Psi(p, q; Z_{\mathrm{lo}}) \ge 0$, Case 1 middle strip, Case II slope, and Case 4 quartic SOS), AM–GM, analytic $r_1$-elimination, corner-contraction, and $N = 7$ Descartes identities are machine-checked in Lean 4.36 ([GeneralCapture.lean](GeneralCapture.lean), 152 exported declarations, `leanchecker` + axiom audit passed). The finite 2D/3D rational Bernstein branch-and-bound covers (37 rectangles for Theorem 1's $B_{2\mathrm{D}}$, 8 boxes for $C_{02} > 0$ and 16 boxes for Theorem 2's $L_2$, and 12 intervals for $z_7$'s lower enclosure) are verified with zero floating-point arithmetic in pure Python `fractions.Fraction` ([check_capture.py](check_capture.py)).
2. **Remaining open frontier ($N \ge 8$ in general):**
   - Neely's unrestricted conjecture for general $N \ge 8$ remains **open**.
   - Exploratory numerical tests (not claimed as proofs) found no real-feedback counterexample across $(4, 4)$, $(4, 5)$, $(2, 7)$, $(5, 5)$, $(4, 6)$, $(5, 6)$, $(6, 6)$, and symmetric $(n, n)$ up to $n = 30$ (where hypergeometric probing on $K_1 \ge 2$ closes $\approx 69.5\%$ of $z_{2n} - z_n$).
   - Furthermore, numerical value iteration of our 1-slot-delayed Bellman bootstrap operator $\mathcal{B}[U]$ starting from $U_0 \equiv 1$ converges to exact Neely optima on $(4, 4) \to z_4$ ($N = 8$), $(4, 5) \to z_4$ and $(2, 7) \to 2$ ($N = 9$), $(5, 5) \to z_5$ ($N = 10$), and $(2, \mathrm{Poisson}(\lambda)) \to 2$. At $(6, 6)$ ($N = 12$), however, the 1-slot-delayed relaxation drops to $\approx 2.206 < z_6 \approx 2.2625$ because its crude lower bound $2 - P(K_2 = 1)$ on $(1, 1)$ grants an unrealistic genie reveal when $K_2 = 0$; closing general $N \ge 12$ will likely require tracking multi-slot $K_t = 0$ belief states or a new structural dominance theorem.

---

## 7. Verification Breakdown and Reproduction

| Component | Verification method | Artifacts |
| :--- | :--- | :--- |
| Neely 2-virtual-user core, $Z_{\mathrm{lo}} \le z_3 \le Z_{\mathrm{hi}}$, Padé log, Taylor $E_5$, $n \ge 4$ & $n = 2, 3$ log-odds, aggregation, strip & $E_5$ reductions, $\Psi \ge 0$, AM–GM, $s_0$ cutoff, analytic $r_1$-elimination, corner contraction, $N = 7$ Bellman & Descartes identity | **Lean 4.36 + Mathlib** (152 exported decls, zero `sorry`, `leanchecker` + axiom audit passed) | [GeneralCapture.lean](GeneralCapture.lean) |
| Finite rational Bernstein covers (37 2D rects for Theorem 1, 8 3D boxes for $C_{02} > 0$, 16 3D boxes for Theorem 2's $L_2$, 12 1D intervals for $z_7$, exact Descartes sign check) | **Exact zero-float Python** (`fractions.Fraction`) | [check_capture.py](check_capture.py) |
| Action-matrix conditioning, 1-slot-delayed independence under persistent private randomness, optional stopping | **Analytic proof** | Sections 3–5 above |

### Reproducing the Exact Rational Certificate

```sh
python3 check_capture.py
```

Observed output (0.33 s, Python 3 stdlib only, zero floating-point arithmetic in any assertion or bound):

```text
[PART 1] z_3 enclosure: 893977/500000 <= z_3 <= 20303569/11355750
         Lower bound certified in 11 intervals, min Bernstein = 1385793/4194304000000
[PART 2] Theorem 1 — Universal 3-Cohort Absorption (ALL N >= 3):
         Case 1 (alpha=259/250): strip [411/1000,3/5] (1 int, min=3.481e-04); left (15 rects, min=4.395e-06); right (1 rects, min=1.447e-01)
         Case 2 (alpha=539/500, q in [7/100,7/10], X >= 0.21771): 8 rects, min=9.551e-05
         Case 3 (alpha=561/500, q in [3/20,2/3], X >= 0.48755): 7 rects, min=2.235e-04
         Case 4 (alpha=1159/1000, q in [6/25,16/25], X >= 0.82328): 6 rects, min=1.195e-03
[PART 3] Theorem 2 — Exact Real-Feedback Value V_real(2, 5) = 2:
         A2(q) > 0 on [0,1]: 2 intervals, min = 0.393977
         D(q)/q^2 > 0 on [0,1]: 2 intervals, min = 1.484943
         On [0,4/25]: A2 min = 1.161125, -CaseII_slope/s0 min = 4.809169
         3D C02 > 0 on [0,1]^2 x [0,4/25]: 8 boxes (+ 3 sym), min C02 = 0.014746
         3D L2 >= 0 on {max(a,b) > 1/2}: 10 L2-boxes + 6 inactive + 2 sym, min L2 = 0.004654
[PART 4] Theorem 3 — N = 7 Descartes Uniqueness & Exact Enclosure:
         P(v; z) signs on [Z_lo, Z_hi] (k=0..12): ----+++++++++ (exact 1 sign change!)
         P_1 coeffs: [-7, -126, -735, -1610, 1155, 14700, 38171, 56238, 56490, 43610, 26670, 11130, 2205]
         P_2 coeffs: [-7, -126, -735, -1120, 7035, 45570, 130781, 229698, 263760, 197470, 91350, 22890, 2205]
         z_7 enclosure: 2275431/1000000 <= z_7 <= 2844289239/1250000000 (witness ~ 2.2754313911, certified in 12 intervals)

ALL EXACT RATIONAL CERTIFICATES PASSED (0 floats used) in 0.33s.
```

### Reproducing the Lean 4.36 Verification

Inside the Unsolved Science Lean 4.36 + Mathlib workspace (`unsolved-science/`):

```sh
python3 tools/lean_check.py --require-compile --require-kernel-recheck GeneralCapture.lean
```

Observed output (Lean 4.36.0 + Mathlib v4.36.0, exit code 0):

```text
[PASS] .../GeneralCapture.lean
   - inert-export kernel recheck passed (leanchecker)
   - axiom audit passed on 152 declarations: only propext, Classical.choice, Quot.sound

1/1 Lean file(s) passed.
```

---

## References

1. M. J. Neely, *Repeated Games, Optimal Channel Capture, and Open Problems for Slotted Multiple Access*, [arXiv:2110.09638](https://arxiv.org/pdf/2110.09638) (2021).
2. M. J. Neely, *Repeated Games, Optimal Channel Capture, and Open Problems for Slotted Multiple Access*, Proc. 58th Annual Allerton Conference on Communication, Control, and Computing (Allerton 2022), pp. 1–8, [PDF](https://allerton.csl.illinois.edu/files/2022/12/2022-115-paper_4748.pdf).
3. NOELOO6, *Exact Optimality of Recursive Splitting for Five Anonymous Users on a Slotted Capture Channel* (`ARXC-30149`, merged 30 November 2026), [Unsolved Science PR #1354](https://github.com/Okidoki9903/unsolved-science/pull/1354), local archive [five-users/README.md](../five-users/README.md).
4. Local verification artifacts in this directory: [GeneralCapture.lean](GeneralCapture.lean) and [check_capture.py](check_capture.py).
