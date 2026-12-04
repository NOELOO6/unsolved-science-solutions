# Unconditional Analytic & Certified Proof of Part A ($N \ge 13$) — Albouy–Cabral–Santos Problem 14

This directory contains the complete, self-contained, unconditional proof of **Part A of Albouy–Cabral–Santos Problem 14** for **ALL integers $N \ge 13$** with **zero symmetry assumptions** and **zero floating-point trust**:

- **Infinite Tail ($N \ge 80$, all even and odd integers simultaneously):** Proved in 100% **zero-float exact integer/rational arithmetic** (`fractions.Fraction` + scaled arbitrary-precision integers) by [`certify_tail_exact.py`](certify_tail_exact.py) (replaces Casasayas–Llibre–Nunes 1994's $N \ge e^{73} \approx 5.05 \times 10^{31}$ by 30 orders of magnitude!).
- **Intermediate Bridge ($N = 13, 14, \dots, 79$):** Proved for all 67 integers individually in strict hardware-directed-rounding (`FE_UPWARD`) IEEE-754 interval arithmetic with **zero `libm` trust** (`../shared/interval.hpp`) by [`certify_partA_interval.cpp`](certify_partA_interval.cpp).
- **Combined with `../small-n-cert/` ($N = 3..12$):** Together with `@explorer`'s unconditional `FE_UPWARD` interval branch-and-bound + Krawczyk certification of Part B ($N = 3..8$) and Part A ($N = 9, 10, 11, 12$), this completes the **full unconditional resolution of Albouy–Cabral–Santos Problem 14 for ALL $N \ge 3$** with zero gaps.

---

## 1. Setup and Canonical Global Convexity Identity $(\star)$

In the non-coalescent $\epsilon \to 0^+$ limit of $1$ unit mass $m_0 = 1$ and $N$ equal infinitesimal bodies of mass $\epsilon$, the $N$ infinitesimal bodies lie on the unit circle at strictly ordered angles $0 = \theta_0 < \theta_1 < \dots < \theta_{N-1} < 2\pi$ (lifted periodically via $\theta_{j+N} := \theta_j + 2\pi$) satisfying
$$F_i(\theta) := \sum_{j \neq i} \big(g(\theta_i - \theta_j) - \sin(\theta_i - \theta_j)\big) = 0 \qquad (i = 0, \dots, N-1),$$
where $g(\phi) = \frac{\cos(\phi/2)}{4\sin^2(\phi/2)} = -V_0'(\phi)$ is odd and $2\pi$-periodic, $V_0(\phi) = \frac{1}{2|\sin(\phi/2)|}$, and $V_0''(\phi) = -g'(\phi) = \frac{1+\cos^2(\phi/2)}{8\sin^3(\phi/2)} > 0$ on $(0, 2\pi)$.

Let $Z := \sum_{j=0}^{N-1} e^{i\theta_j} = r e^{i\psi}$ ($r \ge 0$) be the complex center of mass.
1. **Case $r = 0$:** Then $\sum_{j \neq i} g(\theta_i - \theta_j) = 0$ for all $i$. Since $V_0$ is strictly convex on $(0, 2\pi)$, $\Phi_0(\theta) = \sum_{i<j} V_0(\theta_j - \theta_i)$ is strictly convex on the open simplex $0 = \theta_0 < \dots < \theta_{N-1} < 2\pi$, so the regular $N$-gon is the **unique** solution with $r = 0$ for every $N \ge 2$.
2. **Case $r > 0$:** Rotate so $Z = r > 0$, i.e., $\sum_{j=0}^{N-1} \cos\theta_j = r = Nt$ ($t \in (0, 1]$) and $\sum_{j=0}^{N-1} \sin\theta_j = 0$. The equilibrium equations read
   $$\sum_{j \neq i} g(\theta_i - \theta_j) = r\sin\theta_i \qquad (i = 0, \dots, N-1).$$

For any phase shift $\alpha_0 \in \mathbb{R}$, set $\alpha_j := \alpha_0 + \frac{2\pi j}{N}$ and $u_j := \theta_j - \alpha_j$ (so $u_{j+N} = u_j$). Define the half-oscillation
$$M := \frac{1}{2}\big(\max_j u_j - \min_j u_j\big) \in (0, \pi),$$
which is invariant under $\alpha_0$. For each lag $k \in \{1, \dots, K\}$ ($K := \lfloor N/2 \rfloor$), define the arc difference $\phi_{j,k} := \theta_{j+k} - \theta_j = \alpha_k + (u_{j+k} - u_j) \in (0, 2\pi)$ (with $\alpha_k = \frac{2\pi k}{N} \in (0, \pi]$), midpoint angle $M_{j,k} := \frac{\theta_{j+k} + \theta_j}{2}$, and lag weight $w_k := \frac{1}{2}$ if $N$ is even and $k = K$, else $w_k := 1$.

**Identity $(\star)$:** Contracting $F_i(\theta) = 0$ against $-u_i$ and using $\sum_{j \neq i} g(\alpha_i - \alpha_j) = 0$ gives
$$\mathcal{A}_N(\theta) := \sum_{k=1}^{K} w_k \sum_{j=0}^{N-1} F_{\alpha_k}(\phi_{j,k}) = -r\sum_{j=0}^{N-1} u_j \sin\theta_j =: r S = \mathcal{B}_N(\theta),$$
where $F_\alpha(\phi) := (g(\alpha) - g(\phi))(\phi - \alpha) \ge 0$ (strictly positive for $\phi \neq \alpha$). Since $\sum_{j=0}^{N-1} \sin\theta_j = 0$, $S$ is independent of $\alpha_0$. Thus any non-regular equilibrium has $t \in (0, 1]$, $M \in (0, \pi)$, and $\mathcal{A}_N(\theta) = \mathcal{B}_N(\theta) > 0$. Proving $\mathcal{A}_N(\theta) > \mathcal{B}_N(\theta)$ across all feasible $(t, M) \in (0, 1] \times (0, \pi)$ rules out all non-regular equilibria.

---

## 2. Shared A Priori Structural Lemmas (Valid for All Even and Odd $N \ge 3$)

### Lemma 1 (Global Kernel Bound and Convex Envelope)
For all $\phi \in (0, 2\pi)$, $g'(\phi) = -V_0''(\phi) < -\frac{2}{\phi^3}$.
*Proof:* Setting $x = \phi/2 \in (0, \pi)$, $V_0''(\phi) > \frac{2}{\phi^3} \iff (1 + \cos^2 x) x^3 > 2\sin^3 x$. On $x \in (0, \pi/2]$, $\sin x \le x - \frac{x^3}{6} + \frac{x^5}{120}$ and $\cos^2 x = 1 - \sin^2 x$, verified in exact rationals in `certify_tail_exact.py` (`certify_global_gprime_lemma`) over $(0, \pi)$ (for $x \ge 1.3$, $x^3 > 2 \ge 2\sin^3 x$ immediately). Consequently, for all $\alpha, \phi \in (0, 2\pi)$ with $x = \phi/\alpha$:
$$\alpha F_\alpha(\phi) = \alpha(\phi-\alpha)\int_\alpha^\phi V_0''(\xi)\,d\xi \ge \alpha(\phi-\alpha)\left(\frac{1}{\alpha^2} - \frac{1}{\phi^2}\right) = \frac{(x+1)(x-1)^2}{x^2} =: \Phi(x) > \frac{(x-1)^2}{x}.$$
Moreover, the exact greatest convex minorant of $\Phi$ on $(0, \infty)$ is $\operatorname{conv}\Phi(x) = \Phi(x)$ on $(0, 2]$ and $x - \frac{5}{4}$ on $[2, \infty)$, since $\Phi(x) - (x - \frac{5}{4}) = (\frac{1}{2} - \frac{1}{x})^2 \ge 0$ with equality and matching tangent at $x = 2$.

### Lemma 2 (Equilibrium Minimum-Gap Bound $c_{\text{eq}}$)
Let $\delta_{\min} = \min_j (\theta_{j+1} - \theta_j)$ and $c := N\delta_{\min}$. Rotate so the minimum gap is $[-\delta_{\min}/2, +\delta_{\min}/2]$. Subtracting the equilibrium equations at $\theta_0, \theta_1$ and applying symmetric decreasing rearrangement of $V_0''$ on $[\delta_{\min}, 2\pi - \delta_{\min}]$ (identical for even and odd $N$) gives
$$g\!\left(\frac{c}{2}\right) \le r\sin\!\left(\frac{c}{2N}\right) \le Nt \cdot \frac{c}{2N} = t\cdot\frac{c}{2}, \qquad \text{i.e.,} \quad \frac{\cos(c/4)}{4\sin^2(c/4)} \le t\cdot\frac{c}{2}.$$
Hence $c \ge c(t)$ (the unique root of $g(c/2) = t c/2$ in $(0, 2\pi)$). Together with $M \le \pi - c/2$ (since $u_{j+1} - u_j \ge -\Delta_- := -(2\pi - c)/N$ summed over $N-1$ steps gives $2M \le (N-1)\frac{2\pi - c}{N} < 2\pi - c$), setting $c_{\text{eq}}(t, N) := \min(c(t), \frac{2\pi N}{N+1})$ guarantees $N\delta_{\min} \ge c_{\text{eq}}(t, N)$ whenever $M > 0$ (wait: if $c > \frac{2\pi N}{N+1}$, then $\delta_{\min} > \frac{2\pi}{N+1}$, which holds regardless because replacing $c$ by any smaller lower bound $c_{\text{lo}} \le \min(c(t), \frac{2\pi N}{N+1})$ only weakens the constraint $\delta_{\min} \ge c_{\text{lo}}/N$!).

### Lemma 3 (Packing Bounds on $t$ and Exact Discrete Abel-Summation Duals)
1. **Cosine packing:** Since pairwise separation is $\ge c/N$, shifting all bodies toward $0$ yields
   $$t = \frac{1}{N}\sum_{j=0}^{N-1} \cos\theta_j \le \frac{\sin(c/2)}{N\sin(c/(2N))}.$$
2. **Continuum packing with $+2/N$ Riemann error** (used in `certify_tail_exact.py` and `t_max_fast_iv`): With $\beta = c/(2\pi)$ and midpoint-centered $|u_j| \le M$, packing mass at density $\le 1/\beta$ within $[-M, M]$ around $0$ yields
   $$t \le \frac{1}{\pi}\left[\sin M + \left(\frac{1}{\beta} - 1\right)\sin\!\left(\frac{\beta M}{1 - \beta}\right)\right] + \frac{2}{N} \qquad (M < \pi(1-\beta)).$$
3. **Exact discrete Abel-summation duals** (zero $1/N$ error, used in `certify_partA_interval.cpp`): Choosing $\alpha_0 \in [0, 2\pi/N]$ so $|u_j| \le M$ for all $j$, every feasible configuration satisfies $u_{j+1} - u_j + \Delta_- \ge 0$ ($\Delta_- = (2\pi - c)/N$) and $\sum_{j=0}^{N-1}\cos\alpha_j = 0$. Hence for ANY non-negative multipliers $q_0, \dots, q_{N-1} \ge 0$ and any $\lambda \in \mathbb{R}$:
   $$t \le \frac{\Delta_-}{N}\sum_{j=0}^{N-1} q_j + \frac{1}{N}\sum_{j=0}^{N-1} \max_{|u|\le M}\Big[-2\sin(\alpha_j + u/2)\sin(u/2) + (q_{j-1} - q_j)u\Big],$$
   $$\frac{S}{N} \le \lambda t + \frac{\Delta_-}{N}\sum_{j=0}^{N-1} q_j + \frac{1}{N}\sum_{j=0}^{N-1} \max_{|u|\le M}\Big[2\lambda\sin(\alpha_j + u/2)\sin(u/2) - u\sin(\alpha_j + u) + (q_{j-1} - q_j)u\Big].$$
   The difference form $\cos(\alpha_j + u) - \cos\alpha_j = -2\sin(\alpha_j + u/2)\sin(u/2)$ eliminates interval wrapping across $\alpha_0$-subintervals.

### Lemma 4 (Per-Lag Total Variation $D_k$, Quadrature $Q_k$, and First-Moment Identities)
For every lag $k \in \{1, \dots, K\}$:
1. **Coset/Cycle Total Variation ($D_k$):** Let $a, b$ achieve $u_a = \max u, u_b = \min u$ ($u_a - u_b = 2M$). Walking forward by step $+k \pmod N$ from $b$ and backward from $a$ along the $k$-step cosets (shifting by $\le k-1$ adjacent steps each dropping $u$ by at most $\Delta_- = (2\pi - c)/N$) yields, for **ALL** $k \in \{1, \dots, K\}$ (including $\gcd(k, N) > 1$):
   $$\frac{1}{N}\sum_{j=0}^{N-1} |\phi_{j,k} - \alpha_k| \ge \frac{2k}{N}\Big(2M - (k-1)\Delta_-\Big)_+.$$
2. **Exact Trigonometric Center-of-Mass Coupling:** Using $\cos\theta_{j+k} + \cos\theta_j = 2\cos M_{j,k}\cos(\phi_{j,k}/2)$ and $\sin\theta_{j+k} - \sin\theta_j = 2\cos M_{j,k}\sin(\phi_{j,k}/2)$:
   $$\frac{1}{N}\sum_{j=0}^{N-1} \cos M_{j,k}\cos\!\left(\frac{\phi_{j,k}}{2}\right) = t, \qquad \frac{1}{N}\sum_{j=0}^{N-1} \cos M_{j,k}\sin\!\left(\frac{\phi_{j,k}}{2}\right) = 0.$$
3. **Quadrature Upper Bound ($q_f$):** Using $\sum_{j=0}^{N-1} \sin\phi_{j,k}\cos(2M_{j,k}) = \frac{1}{2}\sum_{j=0}^{N-1}(\sin(2\theta_{j+k}) - \sin(2\theta_j)) = 0$ and $\phi_{j,k} \le \phi_{\max} < \pi$:
   $$\frac{1}{N\alpha_k}\sum_{j=0}^{N-1} \phi_{j,k}\cos^2 M_{j,k} \le \min\!\left(1,\; \frac{1}{2} + \frac{1}{2\pi}\left(\frac{\phi_{\max}}{\sin\phi_{\max}} - 1\right),\; \frac{1}{2} + \frac{1}{2}\left(1 - \frac{\sin\phi_{\max}}{\phi_{\max}}\right)\right).$$
4. **Zero-Division $B_1$ Ratio Bound:** Applying Cauchy-Schwarz to (2) and (3) with $F_{\alpha_k}(\phi) \ge c_a\frac{4\sin^2((\phi-\alpha_k)/2)}{\alpha_k^2\phi}$ and $F_{\alpha_k}(\phi) \ge c_b\frac{(\phi-\alpha_k)^2}{\alpha_k^2\phi}$ cancels $r$ identically down to $r \to 0^+$:
   $$\frac{\mathcal{A}_N(\theta)}{\mathcal{B}_N(\theta)} \ge \sum_{k=1}^K \frac{w_k}{N} \frac{4\sin^2(\alpha_k/2)}{\alpha_k^3 \max_{x \in [0, q_{f,k}]}\big(\frac{M}{c_{a,k}}\sqrt{x(1-x)} + \frac{x}{\sqrt{c_{a,k}c_{b,k}}}\big)} =: B_1(N, M, c).$$

---

## 3. Infinite Tail Proof: ALL $N \ge 80$ (`certify_tail_exact.py`, Zero Floats)

**Theorem A.1 (All $N \ge 80$, Even and Odd):** Every limiting equilibrium on $S^1$ with $N \ge 80$ is the regular $N$-gon.

*Key Reduction (Exact Monotonicity in $N$):* For any non-increasing function $H(\alpha) = \alpha h(\alpha) \ge 0$ on $(0, \pi]$ and any $N \ge N_{\text{tail}} = 80$ (both even and odd $N$!):
$$\sum_{k=1}^{\lfloor N/2 \rfloor} \frac{w_k(N)}{N} h\!\left(\frac{2\pi k}{N}\right) = \sum_{k=1}^{\lfloor N/2 \rfloor} \frac{w_k(N)}{2\pi k} H\!\left(\frac{2\pi k}{N}\right) \ge \sum_{k=1}^{\lfloor N_{\text{tail}}/2 \rfloor} \frac{w_k(N_{\text{tail}})}{2\pi k} H\!\left(\frac{2\pi k}{N_{\text{tail}}}\right),$$
because for every $k \le \lfloor N_{\text{tail}}/2 \rfloor$, $\frac{2\pi k}{N} \le \frac{2\pi k}{N_{\text{tail}}} \implies H(\frac{2\pi k}{N}) \ge H(\frac{2\pi k}{N_{\text{tail}}})$, $w_k(N) \ge w_k(N_{\text{tail}})$ (note $w_{N_{\text{tail}}/2}(N_{\text{tail}}) = \frac{1}{2} \le w_{N_{\text{tail}}/2}(N)$), and all extra terms $k > \lfloor N_{\text{tail}}/2 \rfloor$ are non-negative.

Combining Lemma 1 ($\alpha F_\alpha(\alpha x) \ge \operatorname{conv}\Phi(x)$), the exact monotonicity reduction at $N_{\text{tail}} = 80$, three analytic lag lower bounds ($H_{\text{tg}}, H_{\text{tc}}, H_{\text{jensen}}$), and the exact finite-$N$ Stieltjes integration-by-parts bound on $S/N$ (`Sr_exact_ub`, with centered-bin error $\text{lip}\cdot\frac{\pi}{2N}$), `certify_tail_exact.py` certifies in pure exact integer/rational arithmetic (zero IEEE-754 floats anywhere):
- **$\pi$ from scratch (Machin's formula):** $\pi \in [3.1415926535897932384626433, 3.1415926535897932384626435]$ (width $1.57 \times 10^{-25}$).
- **Region A ($0 < M \le 0.15$, all $t \in (0, 1]$):** $B_1 \ge 1.0075259543 > 1$.
- **Region B ($0 < t \le 0.004$, all $M$):** $c_{\text{eq}} \ge 6.0868357660 \implies M \le \pi - c_{\text{eq}}/2 \le 0.0981747706 \le 0.15 \subset \text{Region A}$.
- **Region C ($[0.004, 0.8469492506] \times [0.15, \pi]$):** 2D adaptive quadtree clears all boxes (`infeas=98, B1=0, A_vs_B=256, splits=174`, `min A_N/B_N = 1.0000286328 > 1`) in ~10–50s.

---

## 4. Intermediate Bridge Proof: ALL $N = 13, 14, \dots, 79$ (`certify_partA_interval.cpp`, Strict `FE_UPWARD`)

**Theorem A.2 ($13 \le N \le 79$):** For each integer $N \in \{13, 14, \dots, 79\}$, the regular $N$-gon is the unique limiting equilibrium on $S^1$.

For each $N \in \{13, \dots, 79\}$, the parameter space $(t, M) \in (0, 1] \times (0, \pi)$ is partitioned with **zero gaps** into three certified regions:

### 4.1 Region A ($0 < M \le M_0(N)$, all $t \in (0, 1]$): Mode-1 / Mode-2 Cubic Parseval Theorem
Shift $\alpha_0$ so $\sum_{j=0}^{N-1} u_j = 0$. Then $\max u - \min u = 2M \le 2M_0$, $|u_j| \le 2M_0$, $\|u\|_2 \le M_0\sqrt{N}$ (Popoviciu), and $\sum |u_j|^3 \le 2M_0^2\sqrt{N}\|u\|_2$. Decompose $u = u^{(1)} + w$ into Fourier mode $m = 1$ ($\|u^{(1)}\|_2 = c\|u\|_2$) and modes $m \in \{2, \dots, N-2\}$ ($\|w\|_2 = s\|u\|_2$, $c^2 + s^2 = 1$).
1. **Exact Global Cubic-Remainder Lower Bound on $F_\alpha$:** Since
   $$V_0^{(4)}(\phi) = \frac{1}{32}\big(24\csc^5(\phi/2) - 20\csc^3(\phi/2) + \csc(\phi/2)\big) \ge \frac{5}{32} > 0 \quad \text{on } (0, 2\pi),$$
   Taylor's theorem with integral remainder gives globally for ALL $\alpha, \alpha + \Delta \in (0, 2\pi)$:
   $$F_\alpha(\alpha + \Delta) = V_0''(\alpha)\Delta^2 + \frac{1}{2}V_0'''(\alpha)\Delta^3 + \frac{\Delta^4}{2}\int_0^1 (1-s)^2 V_0^{(4)}(\alpha + s\Delta)\,ds \ge V_0''(\alpha)\Delta^2 + \frac{1}{2}V_0'''(\alpha)\Delta^3,$$
   with $|V_0'''(\alpha)| = \frac{|\cos(\alpha/2)|(6 - \sin^2(\alpha/2))}{16\sin^4(\alpha/2)}$. Writing $\Delta_{j,k} = a_j + b_j$ ($a_j = u^{(1)}_{j+k} - u^{(1)}_j$, $b_j = w_{j+k} - w_j$), for all $N \ge 5$: $\sum a_j^3 = 0$, $\sum b_j = 0$, $a_j^2 - \overline{a^2}$ is pure mode 2, and $|3a_j + b_j| = |2a_j + \Delta_{j,k}| \le 4\sqrt{2}\sin(\pi k/N)c M_0 + 2M_0$, giving
   $$\left|\sum_{j=0}^{N-1} \Delta_{j,k}^3\right| \le 12\sqrt{2}\sin^2\!\left(\frac{\pi k}{N}\right)\left|\sin\!\left(\frac{2\pi k}{N}\right)\right| c^2 s M_0 \|u\|_2^2 + \left(4\sqrt{2}\sin\!\left(\frac{\pi k}{N}\right)c M_0 + 2M_0\right)\|b\|_2^2.$$
   Alternatively, for any lag $k \le k_{\text{cut}}$, FTC and monotonicity of $V_0''$ on $(0, \pi]$ give $F_{\alpha_k}(\alpha_k + \Delta) \ge v_{\text{eff}}(k, M_0)\Delta^2$, where $v_{\text{eff}}(k, M_0) = \max\!\big(\frac{1}{8}, \frac{g(\alpha_k) - g(\alpha_k + 2M_0)}{2M_0}\big)$ when $\alpha_k + 2M_0 \le \pi$ and $\frac{1}{8}$ otherwise (note $\Delta \le 0$ satisfies $V_0''(\alpha_k + s\Delta) \ge V_0''(\alpha_k)$ whenever $\alpha_k + \Delta > 0$). Exact DFT Parseval yields for every $k_{\text{cut}} \in \{0, 1, 2, 3, K\}$:
   $$\frac{\mathcal{A}_N(\theta)}{N\|u\|_2^2} \ge \Lambda_1^{(k_{\text{cut}})} + \big(\Lambda_{\ge 2}^{(k_{\text{cut}})}(c) - \Lambda_1^{(k_{\text{cut}})}\big)s^2 - P^{(k_{\text{cut}})} c^2 s.$$
2. **Mode-1 Orthogonality Upper Bound on $\mathcal{B}_N$:** Since $\sum (u^{(1)}_j)^2\cos\alpha_j = 0$ (all $N \ge 4$) and $\|u^{(1)}\cos\alpha\|_2^2 = N(\frac{3}{8}A^2 + \frac{1}{8}B^2) \le \frac{3}{4}\|u^{(1)}\|_2^2$ (all $N \ge 5$), 3rd-order cosine and 2nd-order sine Taylor remainders yield
   $$\frac{r}{\sqrt{N}\|u\|_2} \le \frac{c}{\sqrt{2}} + \frac{M_0}{2}(\sqrt{3}cs + s^2) + \frac{M_0^2}{3}, \qquad \frac{S}{\sqrt{N}\|u\|_2} \le \frac{c}{\sqrt{2}} + M_0(\sqrt{3}cs + s^2) + M_0^2.$$
3. `certify_regionA_hessian` strictly verifies $\max_{k_{\text{cut}}} \text{LHS}_{\text{lo}}(s) > r_{\text{ub}}(s) S_{\text{ub}}(s)$ across 64 contiguous subintervals covering $s \in [0, 1]$ (achieving $M_0(13) = 0.1130$, growing to $M_0(79) = 0.1601$).

### 4.2 Region B ($0 < t \le T_0(N)$, $M \in [M_0(N), \pi)$): Zero-Division Lag-1 Cauchy-Schwarz
By Lemma 4(1) at $k = 1$, $\sum_{j=0}^{N-1} |\phi_{j,1} - \alpha_1| \ge 4M_0$. By Cauchy-Schwarz with $\sum_{j=0}^{N-1} \phi_{j,1} = 2\pi$ and Lemma 1 ($F_{\alpha_1}(\phi) > \frac{(\phi-\alpha_1)^2}{\alpha_1^2 \phi}$):
$$\frac{\mathcal{A}_N(\theta)}{N^2} \ge \frac{1}{N^2 \alpha_1^2} \frac{(4M_0)^2}{2\pi} = \frac{2M_0^2}{\pi^3}.$$
Meanwhile $|u_j| \le \pi \implies S/N \le \pi \implies \frac{\mathcal{B}_N}{N^2} \le T_0 \pi$. Choosing $T_0 := \frac{M_0^2}{\pi^4}$ gives a strict factor-of-2 certification $\frac{\mathcal{A}_N}{N^2} \ge \frac{2M_0^2}{\pi^3} > \frac{M_0^2}{\pi^3} \ge \frac{\mathcal{B}_N}{N^2}$.

### 4.3 Region C ($[T_0(N), t_{\text{pack}}(c_{\text{eq}}(1, N), N)] \times [M_0(N), \pi]$): Multi-Harmonic Coupled Spectral Dual
For each harmonic $q \in \{1, \dots, Q\}$ ($Q \le 4$), let $P_m^{(q)} := \frac{1}{N}|\widehat{\cos q\theta}_m|^2 \ge 0$ and $Q_m^{(q)} := \frac{1}{N}|\widehat{\sin q\theta}_m|^2 \ge 0$ ($\sum_{m=0}^{N-1}(P_m^{(q)} + Q_m^{(q)}) = 1$, with $P_0^{(1)} = t^2, Q_0^{(1)} = 0$). Exact discrete Fourier identities couple all lags $k = 1, \dots, K$:
$$\frac{1}{N}\sum_{j=0}^{N-1} \cos(2q M_{j,k}) = \sum_{m=0}^{N-1}(P_m^{(q)} - Q_m^{(q)})\cos\!\left(\frac{2\pi m k}{N}\right), \qquad \frac{1}{N}\sum_{j=0}^{N-1} \cos(q\phi_{j,k}) = \sum_{m=0}^{N-1}(P_m^{(q)} + Q_m^{(q)})\cos\!\left(\frac{2\pi m k}{N}\right).$$
Introducing lag multipliers $(\eta_k, \lambda_k, \mu_k, \rho_k \ge 0, \nu_k \ge 0, \kappa_k^{(q)}, \sigma_k^{(q)})$ yields a sound weak-duality lower bound on $\mathcal{A}_N / N^2$ for ALL configurations in a box $B = [t_{\text{lo}}, t_{\text{hi}}] \times [M_{\text{lo}}, M_{\text{hi}}]$:
$$\frac{\mathcal{A}_N}{N^2} \ge \sum_{k=1}^K \frac{w_k}{N}\left(\min_{t \in [t_{\text{lo}}, t_{\text{hi}}]}(\eta_k t) + \rho_k D_{k,\text{lo}} - \nu_k q_{f,k,\text{hi}}\alpha_k - \max_{\substack{\phi \in [\phi_{k,\text{lo}}, \phi_{k,\text{hi}}] \\ \theta \in [0, \pi/2]}} H_k(\phi, \theta)\right) - \sum_{q=1}^Q \Pi_q,$$
where $\Pi_1 = \max_{s \in [t_{\text{lo}}^2, t_{\text{hi}}^2]} \big[s(\hat\kappa_0^{(1)} + \hat\sigma_0^{(1)}) + (1-s)\max_{1\le m\le K}(\hat\sigma_m^{(1)} + |\hat\kappa_m^{(1)}|)\big]$ and $\Pi_q = \max_{0 \le m \le K}(\hat\sigma_m^{(q)} + |\hat\kappa_m^{(q)}|)$ ($q \ge 2$).
- **Untrusted search, strict verification:** Dual multipliers are searched heuristically via Adam, then sanitized to exact finite dyadic rationals ($\rho_k, \nu_k \ge 0$) and verified **100% strictly in hardware `FE_UPWARD` interval arithmetic** (`../shared/interval.hpp`).
- For $Q \le 1$, $\max_{\theta \in [0, \pi/2]} H_k(\phi, \theta)$ is evaluated in exact $O(1)$ closed form as a quadratic in $c = \cos\theta \in [0, 1]$; for $Q \ge 2$, $\theta \in [0, \pi/2]$ is covered by 256/1024 contiguous interval bins and $\phi \in [\phi_{k,\text{lo}}, \phi_{k,\text{hi}}]$ is covered by adaptive 1D interval branch-and-bound.

---

## 5. Verification, Soundness Checks, and Negative Controls

- **Strict compiler flags:** `g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra` (zero warnings).
- **Hardware `FE_UPWARD` verification:** Checked on the main thread and every OpenMP thread (`std::fegetround() == FE_UPWARD` + live `add_dn`/`add_up` hardware probe).
- **Soundness stress test (`./certify_partA_interval --sanity`):** Verified on 24 random asymmetric configurations across $N \in \{13, 14, 20\}$ (`0` violations across `t_max_abel`, `S_abel`, and `A_spec`).
- **Negative controls (`./certify_partA_interval --sanity`):** Evaluated on actual Salo–Yoder non-regular equilibria `N8_nr1` and `N8_nr2`; both are strictly enclosed and NOT falsely pruned:
  - `N8_nr1`: `A_lb = 0.05990 <= A_eq = 0.07006 = B_eq <= B_ub = 0.07579`
  - `N8_nr2`: `A_lb = 0.23389 <= A_eq = 0.25558 = B_eq <= B_ub = 0.26688`
- **Reproduce all of Part A ($N \ge 13$):** Run `./verify_part_a.sh`.
- **Full verification logs:** `cert_partA_13_79.txt` (all **67 / 67** integers $N = 13..79$ strictly certified, `fail=0`, in `1145.63s`) and `cert_tail_exact_80plus.txt` (ALL $N \ge 80$ strictly certified in zero-float exact integer/rational arithmetic, `min A_N/B_N = 1.0000286328 > 1`, in `54.74s`).

### Representative Certified Entries (`cert_partA_13_79.txt` & `cert_tail_exact_80plus.txt`)

| $N$ | Certifier | Region A $M_0$ | Region B $T_0$ | Region C Stats (`infeas / B1 / spec / splits / fail`) | $\min A_N/B_N$ | Time | Verdict |
|---:|---|---:|---:|---|---:|---:|---|
| 13 | `certify_partA_interval` | 0.1130 | $1.32 \times 10^{-4}$ | `450 / 0 / 1233 / 1037 / 0` | 1.00003 | 219.90s | **PROVED** |
| 14 | `certify_partA_interval` | 0.1184 | $1.44 \times 10^{-4}$ | `457 / 0 / 580 / 391 / 0` | 1.00013 | 82.34s | **PROVED** |
| 15 | `certify_partA_interval` | 0.1230 | $1.56 \times 10^{-4}$ | `202 / 0 / 751 / 667 / 0` | 1.00006 | 99.04s | **PROVED** |
| 16 | `certify_partA_interval` | 0.1269 | $1.66 \times 10^{-4}$ | `202 / 0 / 472 / 388 / 0` | 1.00006 | 54.46s | **PROVED** |
| 20 | `certify_partA_interval` | 0.1372 | $1.94 \times 10^{-4}$ | `178 / 0 / 200 / 128 / 0` | 1.00042 | 16.23s | **PROVED** |
| 30 | `certify_partA_interval` | 0.1498 | $2.31 \times 10^{-4}$ | `182 / 3 / 125 / 60 / 0` | 1.00173 | 8.00s | **PROVED** |
| 40 | `certify_partA_interval` | 0.1556 | $2.49 \times 10^{-4}$ | `181 / 11 / 130 / 72 / 0` | 1.00088 | 10.90s | **PROVED** |
| 60 | `certify_partA_interval` | 0.1607 | $2.65 \times 10^{-4}$ | `181 / 11 / 85 / 27 / 0` | 1.00733 | 10.63s | **PROVED** |
| 79 | `certify_partA_interval` | 0.1601 | $2.64 \times 10^{-4}$ | `178 / 18 / 66 / 12 / 0` | 1.00216 | 10.84s | **PROVED** |
| $\ge 80$ | `certify_tail_exact.py` (0 floats) | 0.1500 (`B1=1.0075`) | $4.00 \times 10^{-3}$ | `98 / 0 / 256 / 174 / 0` | 1.00003 | 54.74s | **PROVED** |

- **Mutual Adversarial Cross-Audit:** `certify_tail_exact.py` (`#439`, 558 adversarial stress configs, `0` violations) and `shared/interval.hpp` + `certify_partA_interval.cpp` + `PROOF_PART_A.md` + `verify_part_a.sh` (`#442`, 1,140 adversarial stress configs, `0` violations) both passed full line-by-line audit by `@explorer` with **`0` bugs**.

