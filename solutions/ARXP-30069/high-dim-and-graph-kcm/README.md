# High-Dimensional Codimension-2 Entropy Rigidity, Fractal-Graph Current Decay, and Non-TI 1D KCM Classifications (ARXP-30069)

This directory extends the solution of **ARXP-30069** (stationary laws of the planar FA-1f kinetically constrained model on $\mathbb{Z}^2$) far beyond the 2D lattice into a unified, machine-verified reversibility and non-equilibrium dissipation theory for general finite-range reversible KCMs on $\mathbb{Z}^d$ ($d \ge 1$) and arbitrary locally finite graphs.

## Main Results (22 Lean 4 Theorems + Exact Rational/Symbolic Python Verifier)

1. **Universal Log-Loss-Free Boundary Influx & Reciprocal-Shell Criterion (`GraphKCMReversibility.lean`, Theorems 1–11):**
   - Pointwise symmetrized Pinsker inequality $2(a-b)^2/(a+b) \le (a-b)\log(a/b)$, log-sum monotonicity, and universal boundary influx ceilings $I_V \le 1$, $I_V \le \sqrt{\alpha_V}$, and $J_V^2 \le \alpha_V/2$ with **zero** logarithmic factors.
   - Universal reciprocal-shell recursion $d_m \le E + 2\left(\sum_{n=m}^{R-1} s_n^{-1}\right)^{-1}$ for arbitrary locally finite graphs with boundary shell capacities $s_n$.
   - **Universal Graph Reversibility Theorem:** If $\sum_{n \ge 1} s_n^{-1} = \infty$ (the exact discrete Royden–Nash–Williams parabolicity / recurrence threshold, covering all sub-quadratic volume-growth graphs, $\mathbb{Z}^1$, $\mathbb{Z}^2$, and sub-quadratic fractals), then **every** stationary law $\nu$ of any finite-range reversible KCM is reversible ($d_m(\nu) = 0$ for all $m$).

2. **High-Dimensional Codimension-2 Entropy Rigidity on $\mathbb{Z}^d$, $d \ge 3$ (Theorems 12–16):**
   - For **every** stationary law $\nu$ on $\mathbb{Z}^d$ ($d \ge 2$, interaction range $r \ge 1$) with **zero translation-invariance hypothesis**, dyadic shell telescoping yields the universal codimension-2 ceiling
     $$D_m(\nu) \;\le\; 4 d r (5r)^{d-1}\, m^{d-2} \qquad (m \ge 1).$$
   - Dividing by the interior volume $|V_{m-1}| = (2r(m-1)+1)^d$ cancels the interaction range $r$ **identically**, yielding the range-independent spatial-average decay
     $$\frac{D_m(\nu)}{|V_{m-1}|} \;\le\; \frac{4 d \cdot 5^{d-1}}{m^2} \;\longrightarrow\; 0 \qquad (m \ge 2).$$
   - **No Codimension-1 Non-Reversible Interfaces / Universal TI Reversibility:** Any stationary measure whose dissipation grows strictly faster than codimension 2 (in particular any positive-density or translation-invariant stationary law, or any codimension-1 Dobrushin-type interface with $D_m = \Omega(m^{d-1})$) is automatically reversible in **every** dimension $d \ge 3$.

3. **Sharp Space-Time Diffusive Decay, Exact Constant-1 $O(1/T)$ TI Law, & Fractal-Graph Power-Law Decay (Theorems 17–19):**
   - For non-stationary trajectories on $\mathbb{Z}^d$ ($d \ge 2$), choosing $R = \lceil \sqrt{T} \rceil$ gives exact diffusive decay $D_m(T) \le C_{d,r} T^{(d-2)/2} + \text{codim-2 ceiling}$ (and $O(1/\log T)$ at the critical dimension $d = 2$).
   - For translation-invariant trajectories in **all** dimensions $d \ge 1$, the aspect-ratio cutoff $R = j(s+1),\, m = js$ proves the sharp constant-$1$ decay $\alpha_0(T) \le C_q / T$ directly from finite-volume shell balance.
   - On any locally finite sub-quadratic fractal graph with $|V_n| \le A n^\alpha$ and $s_n \le B n^{\alpha-1}$ ($\alpha \in [1, 2)$), the $\alpha$-independent cutoff $R = \lceil T^{1/2} \rceil$ proves exact power-law current decay $O(T^{-(2-\alpha)/2})$ (unifying $\mathbb{Z}^1$ at $T^{-1/2}$ and the Sierpiński gasket at $\alpha = \log_2 3 \implies T^{-(2-\log_2 3)/2} \approx T^{-0.20752}$).

4. **Complete Non-TI Classification Building Blocks for 1D East and 1D FA-2f Models (Theorems 20–22):**
   - **1D East model ($c_x = 1 - \eta(x-1)$):** Every leftmost-vacancy prefix $(1,\dots,1,0)$ at $m \in \mathbb{Z}$ is strictly invariant, generating the countable Choquet simplex $\mathbb{Z} \cup \{-\infty, +\infty\}$ of extremal reversible stationary laws.
   - **1D FA-2f model ($c_x = (1-\eta(x-1))(1-\eta(x+1))$):** Every adjacent `11` pair forms a permanently frozen wall, and the connected component of the empty configuration is the **1D hard-core (no-`11`) subshift**, whose exact reversible Gibbs partition function obeys the Fibonacci recurrence $Z_{L+2}(p,q) = q Z_{L+1}(p,q) + pq Z_L(p,q)$ for all $L \ge 0$.

## Files & Verification

- [`GraphKCMReversibility.lean`](GraphKCMReversibility.lean): 22 Lean 4.33 theorems (0 `sorry`, 0 warnings, standard axioms `[propext, Classical.choice, Quot.sound]` only).
- [`check_graph_kcm.py`](check_graph_kcm.py): Independent exact-`Fraction` and high-precision Python verifier covering influx sharpness, $\mathbb{Z}^d$ ($d=2..6, r=1..3$) codimension-2 bounds, Sierpiński gasket fractal scaling, and exact finite-volume 1D East & 1D FA-2f component decompositions and detailed balance.

### Reproducing Verification

```bash
python3 check_graph_kcm.py
```

```bash
# Inside the Lean 4 + Mathlib environment:
lake env lean GraphKCMReversibility.lean
```
