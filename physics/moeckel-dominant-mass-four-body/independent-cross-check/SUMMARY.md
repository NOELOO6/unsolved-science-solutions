# Phase 1 Counterexample Hunt & Phase 2 Independent $n = 4$ Certification (`counterexample-hunt/`)

## 1. Phase 1: Systematic Multi-Body Counterexample Hunt ($n = 4\ldots 25$)

We systematically searched for linearly stable planar Newtonian $n$-body relative equilibria minimizing the dominant-mass ratio $R := m_{\max} / (M - m_{\max})$ (beating Gascheau–Routh $R_3^* = (25 + 3\sqrt{69})/2 \approx 24.95993579$, hunting for $R < 10$ or no dominant mass) using LAPACK reduced $(4n-8)\times(4n-8)$ spectral stability + damped Newton/LM CC polishing (`fast_engine.hpp`, cross-checked to 12+ digits against full $4n\times 4n$ spectra, Paper 01 traces, and 80-digit exact Sturm–Hermite arithmetic in `../shared/exact_check.py`):

| Family / Search | Script | Configurations Tested | Best Stable $R$ | Notes |
| :--- | :--- | :--- | ---: | :--- |
| Equal-mass Maxwell ring $1+k$ ($k=3\ldots 15$) | `sweep_rings_fine.cpp` | $k=3\ldots 15$ exact | **$19.97889369$** ($1+7$) | **Global record** ($f_{\max} = 0.952333$, 20% below Routh $24.96$; $m_0/m = 139.852256$; verified in `best_fullring_record.txt`, `cc_res = 3.37e-16`) |
| 2-ring concentric & staggered $1+k+k$ ($k=2\ldots 15$) | `sweep_rings_fine.cpp` | Log-clustered $\rho \in (0.05, 0.9999)$ | $26.51864$ ($1+4+4_{\text{stag}}$) | Narrow stable pocket near $\rho = 0.998811$; all other $1+k+k$ have $R > 26.5$ |
| 3-ring $1+k+k+k$ & no-center $k+k$, $k+k+k$ | `sweep_rings.cpp`, `sweep_rings_fine.cpp` | $k=2\ldots 12$ | None found | $0$ linearly stable equilibria found |
| Unequal-mass full rings & co-orbital arcs ($1+k$, $k=2\ldots 14$) | `hunt_coorbital.cpp`, `hunt_unequal_fullrings.cpp`, `hunt_beat_20.cpp` | ~10,000 patterns + evolutionary optimization | $19.9788966$ ($1+7$ equal) | Mass breaking strictly raises $R$; all $1+7$ test-particle Lagrange points at $R < 83.6$ are unstable |
| Unrestricted 2D global search ($n=4\ldots 15$, incl. $2+k, 3+k$) | `hunt_global_2d.cpp` | ~40,000 polished CCs ($\min \sqrt{I}U$ + Newton) | $24.96$ ($n=4$ kite) | Zero stable equilibria below $19.98$ |
| Direct adversarial $\min \max_k |\operatorname{Re}(\lambda_k)|$ on CC manifold | `hunt_adversarial_re.cpp` | 7,000+ constrained restarts ($n=4\ldots 12$) | None below $19.98$ | Empirical instability floors: $R \le 19.5 \Rightarrow \max|\operatorname{Re}| \ge 0.0895$; $R \le 10 \Rightarrow \ge 0.1588$; $R \le 2.5 \Rightarrow \ge 0.347$ |
| Exhaustive $n=4$ Dziobek scan (convex, concave, collinear) | `scan_n4_dziobek.cpp`, `pinpoint_concave_worst.cpp` | Full 3D Dziobek space | **$24.959936$** (convex $L_4/L_5$ kite limit) | Exact $R_4^* = R_3^*$; $0$ stable concave $n=4$ CCs found up to $R = 10^5$ |

---

## 2. Phase 2: Independent Strict IEEE-754 Outward-Rounded Certification for $n = 4$

Independently of `../four-body-proof/`, we built a separate strict IEEE-754 outward-rounded interval library (`interval.hpp`: negated-lower-bound `FE_UPWARD` + zero-instruction SSE register barriers + per-thread `self_test_rounding()` + self-certifying `sqrt`/`cbrt`) and two completely independent 18-core OpenMP DFS certifiers covering all non-collinear $n = 4$ central configurations (zero symmetry assumptions):

### Convex Sector ([`independent_convex_cert.cpp`](file:///home/elo/.gemini/antigravity/scratch/moeckel-dominant-mass/counterexample-hunt/independent_convex_cert.cpp))
- Uses the $D_4$ fundamental domain ($s_1 = \min s_i$, $d_1 \le d_2$) with sound `clamp_D4 = false` on $d_{2,\text{lo}}$ bisection, Euler's quadrilateral bound, Stewart's altitude bound $y_2 > s_1 s_2 / 4$, and the **angle-free Law-of-Cosines $\operatorname{tr}(H^2)$** formula (zero coordinate-frame wrapping; 31% fewer leaves at $R \le 24$).
- Strictly overlaps the zero-float exact rational collision and equilateral-corner exclusion theorems in `../four-body-proof/verify_analytic_boundaries.py`:

| Bound | Certified Domain $s_1 \in [\delta_0, s_{\max}]$ | Status | Leaves | `geom` | `R > R0` | `D_CS < 0` | `max_depth` | `__float128 vol_rel_err` | Time |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **$R \le 10$** | $[0.004999, 0.99975]$ | **100% CERTIFIED** (`failed=0`) | 666,706 | 16,028 | 42,657 | 608,021 | 43 | `5.33e-19` | 4.22 s |
| **$R \le 20$** | $[0.002499, 0.99995]$ | **100% CERTIFIED** (`failed=0`) | 1,196,734 | 21,908 | 128,696 | 1,046,130 | 56 | `5.19e-19` | 6.74 s |
| **$R \le 24$** | $[0.001999, 0.99999]$ | **100% CERTIFIED** (`failed=0`) | 1,761,155 | 31,690 | 262,597 | 1,466,868 | 70 | `5.43e-19` | 9.54 s |

### Concave Sector ([`independent_concave_cert.cpp`](file:///home/elo/.gemini/antigravity/scratch/moeckel-dominant-mass/counterexample-hunt/independent_concave_cert.cpp))
- **100% transcendental-free** (exact algebraic $\Phi \lessgtr 2\pi$ sign test at scalar cosine endpoints; zero `acos`/`cos`/`pi`), **hybrid zero-wrapping charts** (`(a, B, g)` on $a \in [\delta_0, 0.65]$ and `(a, \beta = B/A, g)` on $a \in [0.65, a_{\max}]$), exact zero-wrapping quotient identity for $M_{\text{sum}}(\operatorname{tr}(H)-5)$, exact angle-sum trig intersection $s_{12} = -(s_{13}c_{23} + c_{13}s_{23})$, constant rank-1 shift $M = K + 2uu^T$ + diagonal-scaled Perron–Frobenius Weyl–Sylvester + Courant–Fischer for $c_0 < 0$, and trivial-subspace-projected centered Taylor expansion $f(K_0 + E) = -6c_1(K)$ for $c_1 < 0$, **Maclaurin's inequality** $e_1 e_2 - 6e_3 < 0$ (which annihilates the equilateral $1+3$ double-root locus $a = b = c = 0.7100$ by $-19.31$), and **Newton's inequality** $4e_2^2 - 9e_1 e_3 < 0$:

| Bound | Certified Domain $a \in [\delta_0, a_{\max}]$ | Status | Leaves | `geom` | `R > R0` | `T2 > 0` | `c0 < 0` | `c1/Mac/Newt` | `c2 < 0` | `max_depth` | `__float128 vol_rel_err` | Time |
| :--- | :--- | :--- | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: | ---: |
| **$R \le 10$** | $[0.00499, 0.9821]$ | **100% CERTIFIED** (`failed=0`) | 36,561,651 | 7,172 | 168,028 | 284,536 | 12,419,056 | 16,509,556 | 7,173,303 | 24 | `3.55e-19` | 368.4 s |
| **$R \le 20$** | $[0.00249, 0.9911]$ | **100% CERTIFIED** (`failed=0`) | 62,760,068 | 7,984 | 310,976 | 331,955 | 24,136,759 | 30,700,183 | 7,272,211 | 26 | `3.52e-19` | 937.4 s |

---

## 3. Independent Reproduction Commands

```bash
cd /home/elo/.gemini/antigravity/scratch/moeckel-dominant-mass/counterexample-hunt

# 1. Interval arithmetic & centered-c1 unit tests
g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -std=c++20 test_iv_unit.cpp -o test_iv_unit -lm && ./test_iv_unit
g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -std=c++20 test_c1_centered.cpp -o test_c1_centered -lm && ./test_c1_centered

# 2. Independent convex certification (R <= 10, 20, 24; ~20 s total)
g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -std=c++20 independent_convex_cert.cpp -o independent_convex_cert -lm && ./independent_convex_cert

# 3. Independent concave certification (R <= 10 and R <= 20)
g++ -O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -std=c++20 independent_concave_cert.cpp -o independent_concave_cert -lm
./independent_concave_cert --only 10
./independent_concave_cert --only 20
```
