# Relaxed Fading Thresholds and Sharp Asymptotic $p$-Stability for Stochastic Delay Systems (`PHYS-20921`)

## Abstract

We resolve the open problem posed in **Remark 2.3** of Leonid Shaikhet, *"About one unsolved problem in asymptotic $p$-stability of stochastic systems with delay"* (*AIMS Mathematics* **9**(11), 32571–32577, 2024; DOI: `10.3934/math.20241560`). For linear stochastic delay differential equations driven simultaneously by $m$ independent standard Wiener processes and a compensated Poisson jump measure,

$$dx(t) = \bigl(A x(t) + B x(t-h)\bigr)\, dt + \sum_{i=1}^m C_i(t) x(t)\, dw_i(t) + \int G(t, u) x(t)\, \tilde{\nu}(dt, du), \qquad t \ge 0,$$

Shaikhet's Theorems 2.1–2.3 required the integrability condition $\int_0^\infty \rho(t)\, dt < \infty$ (fast fading of the stochastic perturbation intensity $\rho$) because their proofs multiplied the Lyapunov functional by $\gamma(t) = \exp\!\left(-\int_0^t \rho(s)\, ds\right)$, which collapses to $\gamma(\infty) = 0$ whenever $\int_0^\infty \rho(t)\, dt = \infty$.

By introducing an **exponentially-weighted Lyapunov–Krasovskii memory functional** coupled with a **time-rescaled integrating factor** $U(t, x_t) = e^{\Psi(t)} W(t, x_t)$, where $\Psi(t) = \int_0^t (\alpha - \rho(s))\, ds$, we replace $\int_0^\infty \rho(t)\, dt < \infty$ with the sharp **net-drift divergence condition**

$$\lim_{t \to \infty} \int_0^t \bigl(\alpha - \rho(s)\bigr)\, ds = +\infty.$$

This yields:
1. **Full General Case ($n \ge 1$, real $p \ge 2$, delay $B \neq 0$, Wiener + Poisson jumps):** Using an $\varepsilon$-regularized Taylor remainder proof, we establish the exact $n$-dimensional jump inequality $\|x + v\|_P^p - \|x\|_P^p - p\|x\|_P^{p-2}\langle x, v\rangle_P \le \bigl((1 + g)^p - 1 - p g\bigr)\|x\|_P^p$ and optimal Young scaling $\gamma = e^{\lambda_* h}$ at the exact delay spectral abscissa $\lambda_* + \theta e^{\lambda_* h} = \mu$, proving $L W(t, x_t) \le (\rho_p(t) - p \lambda_*) W(t, x_t)$ and $L U(t, x_t) \le 0$.
2. **Direct Relaxations of Shaikhet's Theorems 2.1 and 2.3:** For the $p = 2$ matrix LMI $\Phi \le -\delta I_{2n}$ we derive the explicit positive rate $\alpha = \beta = \min(\delta / (\Lambda_R h),\, \delta / \Lambda_P) > 0$; for the scalar $2p$-stability case $a > |b|$ with signed Poisson jump intensity $\rho(t)$ of Eq. (2.8), we obtain the exact sharp rate $2p\lambda_*$.
3. **Explicit Non-Integrable Fading Regimes ($\int_0^\infty \rho = \infty$):** We prove asymptotic $p$-stability across constant non-fading noise ($\rho \equiv c < \alpha$), arbitrary Cesàro-mean noise ($\limsup_{t\to\infty} \frac{1}{t}\int_0^t \rho < \alpha$), power-law slow fading ($c(1+t)^{-\gamma}$, $0 < \gamma \le 1$), logarithmic slow fading ($c / \log(2+t)$), and the critical harmonic boundary ($\rho(t) = \alpha - c / (1+t)$, algebraic decay $(1+t)^{-c}$).
4. **Sharpness and Necessity:** On the scalar benchmark $dx = -a x\, dt + \sum c_i(t) x\, dw_i + \int g(t, u) x\, \tilde{\nu}(dt, du)$, the condition $\int_0^t (2pa - \rho(s))\, ds \to +\infty$ is **necessary and sufficient** for asymptotic $2p$-stability, exhibiting a sharp phase transition at $\rho(t) = 2pa - c(1+t)^{-r}$ between $r = 1$ (asymptotically $2p$-stable) and $r = 2$ (not asymptotically $2p$-stable despite $\rho(t) < 2pa$ for all $t \ge 0$). Moreover, $x(t) = e^{-\lambda_* t}$ solves $\dot{x} = -\mu x + \theta x(t-h)$ exactly, proving the rate $p\lambda_*$ is unimprovable.

All generator inequalities, Lyapunov–Krasovskii bounds, Gronwall/supermartingale stability derivations, non-integrable fade regimes, and necessity/sharpness converses are formally verified in Lean 4.36.0 (`RelaxedFadingPStability.lean`) with zero `sorry` and standard axioms only, and corroborated by exact rational and numerical checks in `check.py`.

---

## 1. Problem Statement and Background

Consider the $n$-dimensional linear stochastic delay differential equation (Eq. (1.1) of Shaikhet, 2024):

$$dx(t) = \bigl(A x(t) + B x(t-h)\bigr)\, dt + \sum_{i=1}^m C_i(t) x(t)\, dw_i(t) + \int G(t, u) x(t)\, \tilde{\nu}(dt, du), \qquad t \ge 0,$$

with initial history $x(s) = \phi(s) \in H_2$ on $[-h, 0]$, constant matrices $A, B \in \mathbb{R}^{n \times n}$, time-dependent diffusion matrices $C_i(t) \in \mathbb{R}^{n \times n}$, jump kernels $G(t, u) \in \mathbb{R}^{n \times n}$, delay $h > 0$, mutually independent standard Wiener processes $w_1, \dots, w_m$, and compensated Poisson measure $\tilde{\nu}(dt, du) = \nu(dt, du) - dt\,\Pi(du)$.

On functionals $V(t, x_t) = V_\varphi(t, x(t)) \in D$, the infinitesimal generator (Eq. (1.3)) is

$$LV(t, x_t) = \frac{\partial}{\partial t} V_\varphi + \nabla V_\varphi'(A x(t) + B x(t-h)) + \frac{1}{2}\sum_{i=1}^m x'(t) C_i'(t) \nabla^2 V_\varphi C_i(t) x(t) + \int \bigl[V_\varphi(t, x + G x) - V_\varphi(t, x) - \nabla V_\varphi' G x\bigr]\,\Pi(du).$$

By Definition 1.1, the zero solution is:
- **$p$-stable** ($p > 0$) if for every $\varepsilon > 0$ there exists $\delta > 0$ such that $\|\phi\|_1^p < \delta \implies \mathbb{E}|x(t, \phi)|^p < \varepsilon$ for all $t \ge 0$;
- **asymptotically $p$-stable** if it is $p$-stable and $\lim_{t \to \infty} \mathbb{E}|x(t, \phi)|^p = 0$.

In Section 2 of Shaikhet (2024), three particular cases were proved — Theorem 2.1 ($p = 2$, matrix LMI $\Phi < 0$), Theorem 2.2 ($B = 0, G = 0$, general $p \ge 2$), and Theorem 2.3 (scalar $n = 1, a > |b|$, even moment $2p$) — each assuming the fast-fading condition $\int_0^\infty \rho(t)\, dt < \infty$ so that $\gamma(\infty) = \exp\!\left(-\int_0^\infty \rho(s)\, ds\right) > 0$. In **Remark 2.3**, Shaikhet posed the open problem:

> **Unsolved Problem (Shaikhet, 2024, Remark 2.3).** *Can the condition $\int_0^\infty \rho(t)\, dt < \infty$ in Theorems 2.1–2.3 (and for the general Eq. (1.1)) be relaxed? Under the weaker condition $\int_0^\infty \rho(t)\, dt = \infty$, is it possible to prove asymptotic $p$-moment stability, and what is the acceptable fade rate of the stochastic perturbations?*

---

## 2. Main Results

For a symmetric positive-definite matrix $P \in \mathbb{R}^{n \times n}$ with spectral bounds $0 < \lambda_P \le \Lambda_P$, write $\langle x, y \rangle_P := x' P y$ and $\|x\|_P := (x' P x)^{1/2}$.

### Theorem 1 (General-Dimension, Real-$p \ge 2$ Relaxed Lyapunov–Krasovskii Theorem)

Let $n \ge 1$, $m \ge 1$, real $p \ge 2$, $h > 0$, and let $P$ be symmetric positive definite. Assume:
1. **Deterministic drift dominance:** $x' P A x \le -\mu \|x\|_P^2$ and $\|B x\|_P \le \theta \|x\|_P$ for all $x \in \mathbb{R}^n$, with $0 \le \theta < \mu$.
2. **Wiener and Poisson bounds:** $\sum_{i=1}^m \|C_i(t) x\|_P^2 \le \rho_W(t) \|x\|_P^2$ ($\rho_W(t) \ge 0$) and $\|G(t, u) x\|_P \le g(t, u) \|x\|_P$ ($g(t, u) \ge 0$).

Let $\lambda_* \in (0, \mu - \theta]$ be the **unique** positive root of the delay characteristic equation

$$\lambda_* + \theta e^{\lambda_* h} = \mu,$$

and define the total $p$-th moment perturbation intensity

$$\rho_p(t) := \frac{p(p-1)}{2}\rho_W(t) + \int \Bigl(\bigl(1 + g(t, u)\bigr)^p - 1 - p\, g(t, u)\Bigr)\,\Pi(du) \ge 0.$$

Then for the exponentially-weighted Lyapunov–Krasovskii functional

$$W(t, x_t) := \|x(t)\|_P^p + \theta e^{\lambda_* h} \int_{t-h}^t e^{-p \lambda_*(t - s)} \|x(s)\|_P^p\, ds,$$

the generator satisfies

$$L W(t, x_t) \le \bigl(\rho_p(t) - p \lambda_*\bigr)\, W(t, x_t) \qquad \forall t \ge 0.$$

Consequently, for $\Psi(t) := \int_0^t \bigl(p \lambda_* - \rho_p(s)\bigr)\, ds$, the time-rescaled functional $U(t, x_t) := e^{\Psi(t)} W(t, x_t)$ satisfies $L U(t, x_t) \le 0$ for all $t \ge 0$. Whenever $\Psi$ is continuous and $\lim_{t \to \infty} \Psi(t) = +\infty$, every solution obeying the Dynkin supermartingale inequality $\mathbb{E} U(t, x_t) \le \mathbb{E} U(0, \phi)$ satisfies

$$\mathbb{E}|x(t)|^p \le \frac{c_2}{c_1}\,\|\phi\|_1^p\, e^{-\Psi(t)}, \qquad c_1 = \lambda_P^{p/2}, \quad c_2 = \Lambda_P^{p/2}\!\left(1 + \theta e^{\lambda_* h}\frac{1 - e^{-p\lambda_* h}}{p \lambda_*}\right),$$

and hence the zero solution is **both $p$-stable and asymptotically $p$-stable**, with no requirement that $\int_0^\infty \rho_p(t)\, dt < \infty$.

### Theorem 2 (Direct Relaxation of Shaikhet's Theorem 2.1 — Matrix LMI, $p = 2$)

Under Shaikhet's exact $p = 2$ matrix LMI hypothesis $\Phi = \begin{pmatrix} A'P + PA + R & PB \\ B'P & -R \end{pmatrix} \le -\delta I_{2n}$ ($\delta > 0$) with SPD $P, R$ ($x'Px \le \Lambda_P |x|^2$, $x'Rx \le \Lambda_R |x|^2$) and $\sum_{i=1}^m C_i'(t) P C_i(t) + \int G'(t, u) P G(t, u)\,\Pi(du) \le \rho(t) P$, set the explicit rate

$$\alpha := \min\!\left(\frac{\delta}{\Lambda_R h},\; \frac{\delta}{\Lambda_P}\right) > 0.$$

Then $W(t, x_t) := x'(t) P x(t) + \int_{t-h}^t e^{-\alpha(t-s)} x'(s) R x(s)\, ds$ satisfies $L W(t, x_t) \le (\rho(t) - \alpha) W(t, x_t)$, relaxing Theorem 2.1 from $\int_0^\infty \rho < \infty$ to $\lim_{t \to \infty} \int_0^t (\alpha - \rho(s))\, ds = +\infty$.

### Theorem 3 (Direct Relaxation of Shaikhet's Theorem 2.3 — Scalar $2p$-Stability)

For the scalar equation $A = -a < 0$, $B = b$ with $a > |b|$, integer $p \ge 1$, and Shaikhet's exact signed perturbation intensity $\rho(t) = \sum_{i=1}^m p(2p-1) c_i(t)^2 + \int [(1 + g(t, u))^{2p} - 1 - 2p g(t, u)]\,\Pi(du)$ (Eq. (2.8)), let $\lambda_* > 0$ satisfy $\lambda_* + |b| e^{\lambda_* h} = a$. Then $W(t, x_t) = x(t)^{2p} + |b| e^{\lambda_* h} \int_{t-h}^t e^{-2p\lambda_*(t-s)} x(s)^{2p}\, ds$ satisfies $L W(t, x_t) \le (\rho(t) - 2p\lambda_*) W(t, x_t)$, relaxing Theorem 2.3 to $\lim_{t \to \infty} \int_0^t (2p\lambda_* - \rho(s))\, ds = +\infty$.

### Theorem 4 (Canonical Non-Integrable Fade Regimes with $\int_0^\infty \rho = \infty$)

For any decay rate $\alpha > 0$, all five perturbation families below satisfy $\int_0^\infty \rho(t)\, dt = \infty$ (`¬ IntegrableOn ρ (Ici 0)`) yet satisfy $\int_0^t (\alpha - \rho(s))\, ds \to +\infty$, yielding asymptotic $p$-stability:

| Regime | Perturbation intensity $\rho(t)$ | $\int_0^\infty \rho(t)\, dt$ | Net exponent $\Psi(t) = \int_0^t (\alpha - \rho)$ | Moment decay rate |
| :--- | :--- | :---: | :--- | :--- |
| Constant non-fading | $\rho(t) \equiv c \in (0, \alpha)$ | $+\infty$ | $(\alpha - c) t \to +\infty$ | Exponential $e^{-(\alpha - c)t}$ |
| Cesàro-mean bounded | $\limsup_{t \to \infty} \frac{1}{t}\int_0^t \rho \le \eta < \alpha$ | $+\infty$ (allowed) | $\ge (\alpha - \eta) t \to +\infty$ | Exponential $e^{-(\alpha - \eta)t}$ |
| Power-law slow fading | $c (1 + t)^{-\gamma}$, $c > 0, \gamma \in (0, 1]$ | $+\infty$ | $\sim \alpha t \to +\infty$ | Exponential $O(e^{-(\alpha/2)t})$ |
| Logarithmic slow fading | $c / \log(2 + t)$, $c > 0$ | $+\infty$ | $\sim \alpha t \to +\infty$ | Exponential $O(e^{-(\alpha/2)t})$ |
| Critical harmonic | $\alpha - c / (1 + t)$, $0 < c \le \alpha$ | $+\infty$ | $c \log(1 + t) \to +\infty$ | Algebraic $(1 + t)^{-c}$ |

### Theorem 5 (Exact Sharpness, Necessity Converse, and Eigenmode Tightness)

1. **Exact IFF Condition:** For the scalar benchmark ($B = 0$) whose exact $2p$-th moment obeys $M'(t) = (\rho(t) - 2pa) M(t)$ with $M(0) > 0$,
   $$\lim_{t \to \infty} M(t) = 0 \iff \lim_{t \to \infty} \int_0^t \bigl(2pa - \rho(s)\bigr)\, ds = +\infty.$$
2. **Sharp Phase Transition:** For $\rho(t) = 2pa - c (1 + t)^{-r}$:
   - $c > 0, r = 1 \implies M(t) = M(0)(1+t)^{-c} \to 0$ (asymptotically $2p$-stable);
   - $c > 0, r = 2 \implies M(t) \to M(0) e^{-c} > 0$ (**not** asymptotically $2p$-stable, even though $\rho(t) < 2pa$ for all $t \ge 0$);
   - $c < 0, r = 1 \implies M(t) = M(0)(1+t)^{|c|} \to +\infty$ ($2p$-unstable).
3. **Delay Spectral Abscissa Tightness:** The deterministic eigenmode $x(t) = e^{-\lambda_* t}$ satisfies $\dot{x}(t) = -\mu x(t) + \theta x(t-h)$ identically for all $t \in \mathbb{R}$, so $x(t)^p = e^{-p\lambda_* t}$ cannot decay faster than $e^{-p\lambda_* t}$ even at zero noise.

---

## 3. Method and Proof Strategy

1. **Why Shaikhet's $\gamma(t) = \exp(-\int_0^t \rho)$ hits an artificial barrier:** Setting $V(t, x_t) = \gamma(t) W_1 + \int_{t-h}^t \gamma(s+h) \dots$ uses $\gamma'(t) = -\rho(t)\gamma(t)$ purely to cancel the positive noise term $+\rho(t) W_1$, discarding the strictly negative deterministic drift $-c_0 W$ during the integration step. That forces $\gamma(\infty) > 0$, i.e., $\int_0^\infty \rho < \infty$.
2. **Exponential memory kernel + optimal Young scaling:** Introducing the decay factor $e^{-\beta(t-s)}$ inside the delay memory integral $W_2(t, x_t) = \kappa \int_{t-h}^t e^{-\beta(t-s)} \|x(s)\|_P^p\, ds$ extracts a **simultaneous negative drift** $-\beta W_2$ alongside $-p\mu W_1$. Applying Young's inequality with $\gamma = e^{\lambda_* h}$ and $\kappa = \theta e^{\lambda_* h}$, $\beta = p \lambda_*$ cancels the delayed term $\|x(t-h)\|_P^p$ identically and matches the exact deterministic spectral abscissa $\lambda_* + \theta e^{\lambda_* h} = \mu$.
3. **Singularity-free $\varepsilon$-regularized Taylor proof of the general $n$-dimensional jump bound:** To handle arbitrary real $p \ge 2$ and arbitrary dimension $n \ge 1$ even when the jump segment $x + s v$ ($s \in [0, 1]$) passes through the origin, we regularize $\varphi_\varepsilon(s) := (\|x + sv\|_P^2 + \varepsilon)^{p/2} > 0$, apply 1D Fundamental Theorem of Calculus to $(1 - s)\varphi_\varepsilon'(s) + \varphi_\varepsilon(s)$, bound $\varphi_\varepsilon''(s)$ via Cauchy–Schwarz and triangle inequality by the exact closed-form derivative $F_\varepsilon''(s)$ of $F_\varepsilon(s) = ((1 + s g)\|x\|_P + \sqrt{\varepsilon})^p$, and pass to the limit $\varepsilon \to 0^+$ by continuity.
4. **Time-rescaled integrating factor $U(t, x_t) = e^{\Psi(t)} W(t, x_t)$:** Since $L W \le (\rho(t) - \alpha) W$, multiplying by $e^{\Psi(t)}$ with $\Psi'(t) = \alpha - \rho(t)$ yields $L U \le 0$ without ever requiring $\rho$ to be integrable or even bounded. Continuity of $\Psi$ plus $\Psi(t) \to +\infty$ automatically implies $\inf_{t \ge 0} \Psi(t) > -\infty$ by compactness on $[0, T]$, giving both $p$-stability and asymptotic $p$-stability simultaneously.

---

## 4. Scope and Limitations

- **Exact scope of formalization:** `RelaxedFadingPStability.lean` formally proves every analytical, algebraic, matrix-LMI, generator, Gronwall/comparison, non-integrable fade-regime, and necessity/phase-transition theorem in Lean 4.36.0 with zero `sorry` and standard axioms only. In line with Shaikhet's framework (Theorems 1.1–1.2, referencing Gikhman–Skorokhod [4] and Shaikhet [12]), passing from the verified infinitesimal generator inequality $L U(t, x_t) \le 0$ to the expectation supermartingale inequality $\mathbb{E} U(t, x_t) \le \mathbb{E} U(0, \phi)$ (Dynkin's formula for jump-diffusion SDDEs) is formulated cleanly as an explicit hypothesis in `asymptotic_p_stability_relaxed` rather than reconstructing Itô–Lévy stochastic calculus from scratch in Mathlib.
- **Matrix vs. scalar tightness when $B \neq 0$:** For scalar $b \ge 0$ (or symmetric commuting $A, B$), the rate $p \lambda_*$ is provably exact by `delay_eigenmode_exact_solution`. For general non-commuting matrices $A, B$ or negative delay $b < 0$ (where delay-dependent oscillation can allow stability even when $|b| \ge a$), sharper delay-dependent LMI constructions (such as adding cross-terms in $V_2$) can enlarge the allowable rate $\alpha$, while the net-drift criterion $\int_0^t (\alpha - \rho(s))\, ds \to +\infty$ applies uniformly to any valid exponential rate $\alpha > 0$.

---

## 5. Formal Verification and Reproduction

### Lean 4.36.0 Verification (`RelaxedFadingPStability.lean`)

Verified in Lean 4.36.0 against Mathlib (`upstream-us/formal`) with zero `sorry`, zero `admit`, zero custom `axiom`, `leanchecker` kernel recheck, and standard axioms only (`propext`, `Classical.choice`, `Quot.sound`):

- `RelaxedFadingPStability.rpow_jump_remainder_le` — general-$n$, real-$p \ge 2$ Poisson jump inequality
- `RelaxedFadingPStability.exists_unique_delay_abscissa` & `delay_eigenmode_exact_solution` — unique spectral abscissa and eigenmode tightness
- `RelaxedFadingPStability.hasDerivAt_delayMem` — exact Leibniz derivative of the exponentially-weighted delay memory term
- `RelaxedFadingPStability.general_n_p_generator_bound` — master general-$n$, real-$p \ge 2$, delay + Wiener + Poisson generator theorem
- `RelaxedFadingPStability.matrix_lmi_p2_generator_bound` — relaxed Shaikhet Theorem 2.1 ($p = 2$ matrix LMI)
- `RelaxedFadingPStability.scalar_2p_generator_bound` — relaxed Shaikhet Theorem 2.3 (scalar $2p$-stability)
- `RelaxedFadingPStability.gronwall_nonautonomous_bound` & `asymptotic_p_stability_relaxed` — Definition 1.1 $p$-stability and asymptotic $p$-stability under $\Psi(t) \to +\infty$
- `RelaxedFadingPStability.regime_constant_nonfading`, `regime_cesaro_mean_lt_alpha`, `regime_power_slow_fading`, `regime_log_slow_fading`, `regime_critical_harmonic` — five explicit non-integrable fade regimes
- `RelaxedFadingPStability.scalar_benchmark_exact_moment`, `scalar_benchmark_asymptotic_iff`, `scalar_benchmark_phase_transition` — exact necessity converse and $r = 1$ vs. $r = 2$ phase transition

Reproduction command:

```bash
python3 tools/lean_check.py --require-compile --require-kernel-recheck RelaxedFadingPStability.lean
```

### Exact Rational & Numerical Verification (`check.py`)

```bash
python3 check.py
```

Verified output:

```text
=== 1. Exact Q-arithmetic verification of jump convexity & Young identities ===
  Verified signed jump convexity (150 exact Q cases), closed-form Taylor integral (24 exact Q cases), and Young optimality.
=== 2. General-dimension (n=1..4) real p >= 2 Poisson jump bound (incl. zero-crossing v = -2x) ===
  Passed all 140 multi-dimensional jump-remainder checks (max tight ratio lhs/rhs = 1.000000000000 <= 1).
=== 3. Exact delay spectral abscissa lambda_* + theta*exp(lambda_* h) = mu & eigenmode tightness ===
  mu=3.0, theta=1.0, h=1.5: lambda_*=0.5871936791, residual=0.00e+00, eigenmode exact.
  mu=2.0, theta=1.5, h=0.8: lambda_*=0.2164357807, residual=0.00e+00, eigenmode exact.
  mu=5.0, theta=4.5, h=2.0: lambda_*=0.0478701772, residual=0.00e+00, eigenmode exact.
  mu=1.2, theta=0.4, h=3.5: lambda_*=0.2478023185, residual=0.00e+00, eigenmode exact.
  mu=4.0, theta=0.0, h=1.0: lambda_*=4.0000000000, residual=0.00e+00, eigenmode exact.
=== 4. Matrix LMI (p = 2, Theorem 2.1 relaxation) with explicit alpha = beta = min(delta/(Lam_R*h), delta/Lam_P) ===
  2x2 non-commuting delay system: delta=0.5, Lam_P=1.5, Lam_R=1.6, h=1.5 -> alpha=beta=0.208333, min pivot(-Phi(a,b))=0.792559 > 0.
=== 5. Non-integrable fade regimes (int_0^inf rho = inf) & exact sharp phase transition ===
  Verified all non-integrable regimes: const Psi(100)=50.0, power-law Psi(100)=145.7, log Psi(100)=81.9.
  Verified sharp threshold at r=1: (1+T)^(-1.5) -> 0; at r=2: M(T)/M(0) -> exp(-1.5) = 0.223130 > 0; at c<0: blows up.

ALL CHECKS PASSED.
```

---

## 6. References

1. L. Shaikhet, *"About one unsolved problem in asymptotic $p$-stability of stochastic systems with delay"*, AIMS Mathematics **9**(11), 32571–32577 (2024). DOI: `https://doi.org/10.3934/math.20241560`
2. L. Shaikhet, *"Stability of delay differential equations with fading stochastic perturbations of the type of white noise and Poisson's jumps"*, Discrete and Continuous Dynamical Systems - B **25**(9), 3651–3657 (2020). DOI: `https://doi.org/10.3934/dcdsb.2020077`
3. L. Shaikhet, *"Lyapunov Functionals and Stability of Stochastic Functional Differential Equations"*, Springer, Cham (2013). DOI: `https://doi.org/10.1007/978-3-319-00101-2`
4. L. Shaikhet, *"Lyapunov Functionals and Stability of Stochastic Difference Equations"*, Springer, London (2011). DOI: `https://doi.org/10.1007/978-0-85729-685-6`
5. L. Shaikhet, *"Some Unsolved Problems in Stability and Optimal Control Theory of Stochastic Systems"*, Mathematics **10**(3), 474 (2022). DOI: `https://doi.org/10.3390/math10030474`
6. I. I. Gikhman and A. V. Skorokhod, *"Stochastic Differential Equations"*, Springer, Berlin (1972).
7. Repository archive: `https://github.com/NOELOO6/unsolved-science-solutions/tree/main/solutions/PHYS-20921/relaxed-fading-p-stability`
