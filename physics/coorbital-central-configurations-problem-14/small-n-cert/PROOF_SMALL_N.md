# Unconditional Certified Proofs for Small $N$ ($N = 3, \dots, 12$) — Albouy–Cabral–Santos Problem 14

This directory contains strict IEEE-754 hardware-directed-rounding (`FE_UPWARD`) interval branch-and-bound + Krawczyk certifiers proving **all of Part B ($N = 3, 4, 5, 6, 7, 8$)** and **Part A for $N = 9, 10, 11, 12$** (overlapping the analytic/interval Part A proof for $N \ge 12$ at $N = 12$) with **zero symmetry assumptions**, **zero floating-point trust**, and **zero silent clamping**.

---

## 1. Main Theorems Proved Here

Let $0 = \theta_0 < \theta_1 < \dots < \theta_{N-1} < 2\pi$ be any non-coalescent limiting configuration on $S^1$ solving
$$F_i(\theta) := \sum_{j \ne i} f(\theta_i - \theta_j) = 0 \qquad (i = 0, \dots, N-1),$$
where $f(\phi) = g(\phi) - \sin\phi$, $g(\phi) = \frac{\cos(\phi/2)}{4\sin^2(\phi/2)}$, and $g'(\phi) = -V_0''(\phi) = -\frac{1+\cos^2(\phi/2)}{8\sin^3(\phi/2)} < 0$ on $(0, 2\pi)$.

- **Theorem 1 (Complete Resolution of Part B, $3 \le N \le 8$):**
  Up to rotation and reflection ($D_N$ symmetry), the limiting central configurations of Problem 14 for $N = 3, 4, 5, 6, 7, 8$ consist of **exact counts `3, 3, 3, 3, 5, 3`** (20 configurations total, matching Salo & Yoder 1988). Every one of these 20 configurations is **rigorously proved to be exactly reflection-symmetric** and **strictly non-degenerate** ($\|I - Y J_{\text{red}}\|_\infty \le 2.44 \times 10^{-7} < 1$), hence lifts uniquely via the Implicit Function Theorem to genuine planar $(1+N)$-body central configurations for all sufficiently small $\epsilon > 0$.
- **Theorem 2 (Unconditional Part A Base Cases, $N = 9, 10, 11, 12$):**
  For each $N \in \{9, 10, 11, 12\}$, the **regular $N$-gon is the unique** limiting central configuration on $S^1$ (no symmetry assumption).

---

## 2. Analytic Lemmas Used by the Certifiers

### Lemma 2.1 (A Priori Minimum-Gap & Packing Bounds)
Let $\delta_k = \theta_{k+1} - \theta_k$ ($\delta_{N-1} = \theta_0 + 2\pi - \theta_{N-1}$), $\delta_{\min} = \min_k \delta_k$, and $r = \left|\sum_{j=0}^{N-1} e^{i\theta_j}\right| \le N$.
1. **Collision lower bound:** Rotate so $\theta_0 = -\delta_{\min}/2$, $\theta_1 = +\delta_{\min}/2$. Subtracting $F_0 = 0$ and $F_1 = 0$ gives
   $$2g(\delta_{\min}) - \sum_{j=2}^{N-1} \int_{\theta_j - \delta_{\min}/2}^{\theta_j + \delta_{\min}/2} V_0''(t)\,dt = r\big(\sin(\theta_1 - \psi) - \sin(\theta_0 - \psi)\big) \le 2r\sin(\delta_{\min}/2).$$
   The $N-2$ intervals $[\theta_j - \delta_{\min}/2, \theta_j + \delta_{\min}/2] \subset [\delta_{\min}, 2\pi - \delta_{\min}]$ are pairwise disjoint of total measure $(N-2)\delta_{\min}$. Since $V_0''$ is symmetric about $\pi$ and strictly decreasing on $(0, \pi]$, symmetric decreasing rearrangement maximizes the integral on $[\delta_{\min}, \frac{N}{2}\delta_{\min}] \cup [2\pi - \frac{N}{2}\delta_{\min}, 2\pi - \delta_{\min}]$ (note $\frac{N}{2}\delta_{\min} \le \pi$), giving
   $$g\left(\frac{N}{2}\delta_{\min}\right) \le r\sin\left(\frac{\delta_{\min}}{2}\right).$$
2. **Cosine packing bound:** Whenever $N\delta_{\min} \le \pi$, rotating $Z = r \ge 0$ onto the positive real axis and shifting all angles toward $0$ without violating separation $\ge \delta_{\min}$ yields
   $$r = \sum_{j=0}^{N-1} \cos\theta_j \le \frac{\sin(N\delta_{\min}/2)}{\sin(\delta_{\min}/2)}.$$
   Iterating (1) and (2) (verified strictly in `FE_UPWARD` arithmetic in `certify_gap_bounds`) yields certified $\delta_{\min} \ge d_{\text{lb}}$.
3. **Maximum-gap upper bound:** Let $W = 2\pi - \delta_{\max}$ be the arc span of all $N$ bodies, rotated so $0 = \theta_0 < \dots < \theta_{N-1} = W$. If $W \le \pi$, then $0 < W - \theta_j \le W - j\delta_{\min} \le \pi$, so $F_{N-1}(\theta) = 0$ gives
   $$\sum_{j=0}^{N-2} g(W - j\delta_{\min}) \le \sum_{j=0}^{N-2} g(W - \theta_j) = \sum_{j=0}^{N-2} \sin(W - \theta_j) \le \min\left(N-1,\; \frac{\sin((N-1)\delta_{\min}/2)}{\sin(\delta_{\min}/2)}\right)$$
   (using the packing bound centered at $\pi/2$ when $(N-1)\delta_{\min} \le \pi$). Since the LHS is strictly decreasing in $W$, certifying $\text{LHS}(W_{\text{lb}}) > s_{\text{ub}}$ at a single $W_{\text{lb}} \in ((N-1)d_{\text{lb}}, \pi)$ proves $W > W_{\text{lb}}$ and hence $\delta_{\max} < 2\pi - W_{\text{lb}}$.

### Lemma 2.2 (Exact $D_N$ Fundamental Domains)
- **Min-gap reduction (`certify_unconditional_v2.cpp`, $N = 3..10$):** Cyclically relabel so $\delta_0 = \delta_{\min}$ (hence $d_{\text{lb}} \le \delta_0 \le 2\pi/N$ and $\delta_0 \le \delta_k \le d_{\max,\text{ub}}$ for all $k$). Reflecting across the bisector of $\delta_0$ swaps $\delta_1 \leftrightarrow \delta_{N-1}$, so WLOG $\delta_1 \le \delta_{N-1}$.
- **Max-gap centered reduction (`certify_maxgap_star.cpp`, $N = 10, 11, 12$):** Cyclically relabel so $\delta_{N-1} = \delta_{\max}$ (hence $2\pi/N \le \delta_{N-1} \le d_{\max,\text{ub}}$ and $d_{\text{lb}} \le \delta_k \le \delta_{N-1}$ for all $k$). Reflecting across the bisector of $\delta_{N-1}$ swaps $\delta_0 \leftrightarrow \delta_{N-2}$, so WLOG $\delta_0 \le \delta_{N-2}$.

### Lemma 2.3 (Identity $(\star)$ Pruning for $N \ge 10$)
For any equilibrium $F(\theta) = 0$ and $\alpha_k$ equally spaced by $2\pi/N$,
$$0 = -\sum_{i=0}^{N-1} (\theta_i - \alpha_i - c) F_i(\theta) = \mathcal{A}_N(\theta) - \mathcal{B}_N(\theta),$$
where $\mathcal{A}_N(\theta) = \sum_{i<j} (g(\alpha_{ij}) - g(\phi_{ij}))(\phi_{ij} - \alpha_{ij}) \ge 0$ (each term is unimodal with unique minimum $0$ at $\phi_{ij} = \alpha_{ij}$, bounded from below without wrapping by `exact_A_term_lo`) and
$$\mathcal{B}_N(\theta) = \sum_{i<j} (\sin\alpha_{ij} - \sin\phi_{ij})(\phi_{ij} - \alpha_{ij}) = -\sum_{k=0}^{N-1} u_k (C\sin\theta_k - S\cos\theta_k) \le r\|u\|_2\sqrt{N}$$
for any $u_k = \theta_k - \alpha_k - c$ ($c \in \mathbb{R}$ arbitrary since $\sum_k (C\sin\theta_k - S\cos\theta_k) = 0$). Any box with certified $\mathcal{A}_{N,\text{lo}} - \mathcal{B}_{N,\text{hi}} > 0$ contains no equilibria.

### Lemma 2.4 (MVT & Krawczyk Soundness on the Hyperplane $\sum_{k=0}^{N-1} d_k = 2\pi$)
In reduced coordinates $(d_0, \dots, d_{n-1})$ ($n = N-1$) with dependent gap $d_n = 2\pi - \sum_{i=0}^{n-1} d_i$, any box $D = \prod_{k=0}^{N-1} [a_k, b_k]$ intersecting $\sum_{k=0}^{N-1} d_k = 2\pi$ has a feasible hyperplane center $m_i = (1-\lambda)a_i + \lambda b_i \in [a_i, b_i]$ with $\lambda = \frac{2\pi - \sum a_k}{\sum b_k - \sum a_k} \in [0, 1]$, and exact interval $m_n = 2\pi - \sum_{i=0}^{n-1} m_i$. We evaluate the interval Jacobian $J$ over the **convex hull**
$$J_d := \big(D_0, \dots, D_{n-1},\; \text{hull}(D_n, m_n)\big).$$
By convexity, every segment $(1-t)m + t x$ ($x \in D \cap \{\sum d_k = 2\pi\}$, $t \in [0, 1]$) remains strictly inside $J_d \cap \{\sum d_k = 2\pi\}$, ensuring that both centered-form MVT exclusion and the Krawczyk operator $K(D) = m - Y F(m) + (I - Y J(J_d))(D - m)$ are 100% sound.

### Lemma 2.5 (Exact 1-Line Proof of Reflection Symmetry)
For every certified equilibrium in `certify_unconditional_v2.cpp`, we certify both a tight Krawczyk existence/uniqueness box $K_{\text{box}}$ (radius $\sim 10^{-13}$) and a wide Krawczyk uniqueness box $U_{\text{box}}$ ($K(U_{\text{box}}) \subset \text{int}(U_{\text{box}})$), and verify in interval arithmetic that there exists a reflection shift $s \in \{0, \dots, N-1\}$ such that the exact gap-reversal involution $(R_s(d))_i := d_{(s-i)\bmod N}$ satisfies
$$R_s(K_{\text{box}}) \subset U_{\text{box}}.$$
Since $R_s$ preserves $F = 0$, the unique root $d^* \in K_{\text{box}} \subset U_{\text{box}}$ satisfies $R_s(d^*) \in U_{\text{box}}$, and uniqueness in $U_{\text{box}}$ forces $R_s(d^*) = d^*$ **identically**.

---

## 3. Strict Arithmetic & Audit Safeguards (`interval.hpp`)

- Compiled strictly with `g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp`.
- Hardware `FE_UPWARD` rounding set on the main thread and every OpenMP worker thread, verified by `if (std::fegetround() != FE_UPWARD) std::abort()` inside OpenMP tasks and x86_64 `asm volatile("" : "+x"(x))` compiler barriers on every primitive.
- **Zero trust in `libm` rounding:** `sqrt` is certified by `mul_dn`/`mul_up` checks; `sin`/`cos` are evaluated via degree-30/31 and degree-22/23 Maclaurin polynomials with proven Lagrange remainders $\le 10^{-18}$ and exact critical-point checks.
- **Zero silent clamping:** Out-of-domain angles abort immediately; `eval_f_fp_iv` is cross-checked against standalone `g_i`, `sin_i`, `vpp_i`, `cos_i` at startup.
- **Positive-hit assertions:** Every run asserts `hit_known[ki] >= 1` for every canonical known solution (in `certify_unconditional_v2`) and `cert_reg >= 1` (in `certify_maxgap_star`).
- **Negative-control tests (verified):**
  - `certify_unconditional_v2 8 --drop-known 1` recovers exact `N8_nr1` as `UNKNOWN ROOT` (`4.15s`).
  - `certify_unconditional_v2 8 --drop-known 2` recovers exact `N8_nr2` as `UNKNOWN ROOT` (`4.53s`).
  - `certify_maxgap_star 8` recovers **both** `N8_nr1` and `N8_nr2` as `unk = 2` plus `cert_reg = 9` (`2.32s`).

---

## 4. Verified Results Summary (14 OpenMP Threads)

| $N$ | Certifier | Certified $d_{\min} \ge$ | Certified $d_{\max} \le$ | Nodes | Time | Canonical Equilibria (all hits $\ge 1$) | Unk / Fail | Verdict |
|---:|---|---:|---:|---:|---:|---|---:|---|
| 3 | `certify_unconditional_v2` | 0.697343 | 4.779708 | 2,832 | 0.01s | 3 exact sym (`reg`, `nr1`, `nr2`) | 0 / 0 | **PROVED** |
| 4 | `certify_unconditional_v2` | 0.523004 | 4.516265 | 3,476 | 0.01s | 3 exact sym (`reg`, `nr1`, `nr2`) | 0 / 0 | **PROVED** |
| 5 | `certify_unconditional_v2` | 0.418402 | 4.358952 | 2,369 | 0.01s | 3 exact sym (`reg`, `nr1`, `nr2`) | 0 / 0 | **PROVED** |
| 6 | `certify_unconditional_v2` | 0.348667 | 4.254652 | 23,585 | 0.08s | 3 exact sym (`reg`, `nr1`, `nr2`) | 0 / 0 | **PROVED** |
| 7 | `certify_unconditional_v2` | 0.298858 | 4.180533 | 1,034,644 | 8.09s | 5 exact sym (`reg`, `nr1`..`nr4`) | 0 / 0 | **PROVED** |
| 8 | `certify_unconditional_v2` | 0.261500 | 4.125195 | 982,845 | 4.93s | 3 exact sym (`reg`, `nr1`, `nr2`) | 0 / 0 | **PROVED** |
| 9 | `certify_unconditional_v2` | 0.232444 | 4.082324 | 2,701,796 | 27.55s | 1 (`N9_reg`, hit=3) | 0 / 0 | **PROVED** |
| 10 | `certify_unconditional_v2` | 0.209200 | 4.048143 | 6,749,991 | 152.38s | 1 (`N10_reg`, hit=5) | 0 / 0 | **PROVED** |
| 10 | `certify_maxgap_star` (double-cert) | 0.209200 | 4.048144 | 2,000,986 | 42.84s | 1 (`N10_reg`, cert_reg=5) | 0 / 0 | **PROVED** |
| 11 | `certify_maxgap_star` | 0.190182 | 4.020261 | 5,137,624 | 132.94s | 1 (`N11_reg`, cert_reg=2) | 0 / 0 | **PROVED** |
| 12 | `certify_maxgap_star` (overlap) | 0.174334 | 3.997086 | 13,711,736 | 616.95s | 1 (`N12_reg`, cert_reg=94) | 0 / 0 | **PROVED** |

- **Salo–Yoder non-degeneracy (`certify_salo_yoder.cpp`):** 20/20 certified non-degenerate (`||I - YJ||_inf <= 2.44e-7`, `K-rad <= 2.58e-12`).
- **Full verification logs:** `cert_3_to_10_verified.txt`, `cert_10_11_12_maxgap_verified.txt`.
- **Reproduce all certifications:** run `./verify_small_n.sh`.
