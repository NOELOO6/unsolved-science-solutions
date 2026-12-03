# Resolution of Moeckel's Dominant-Mass Conjecture (Problem 15) for Planar Four-Body Relative Equilibria

**Preprint (Zenodo):** [doi:10.5281/zenodo.24798663](https://doi.org/10.5281/zenodo.24798663) · **Release:** [`v1.0-moeckel-four-body`](https://github.com/NOELOO6/unsolved-science-solutions/releases/tag/v1.0-moeckel-four-body)

Complete, zero-symmetry, computer-assisted proof of **Albouy–Cabral–Santos Problem 15** (Richard Moeckel's dominant-mass conjecture) for the planar Newtonian four-body problem across all positive masses.

## Main Theorem

Let $(q_1, q_2, q_3, q_4) \in (\mathbb{R}^2)^4$ with arbitrary positive masses $m_1, m_2, m_3, m_4 > 0$ ($M = \sum_{i=1}^4 m_i$) be any collision-free planar Newtonian central configuration (collinear, convex, or concave — with **zero symmetry assumptions**). If the associated relative equilibrium is spectrally (or linearly) stable on the $8$-dimensional reduced phase space, then its dominant-mass ratio satisfies

$$R := \frac{m_{\max}}{M - m_{\max}} > 24 \qquad \left(m_{\max} > \frac{24}{25}\,M = 0.96\,M\right).$$

- Resolves Moeckel's Problem 15 ($R \ge 10$) for $n = 4$ with $> 2.4\times$ margin.
- Approaches within **$3.85\%$** of the exact Gascheau–Routh infimum $R_4^* = R_3^* = \frac{25 + 3\sqrt{69}}{2} \approx 24.95993579$ (attained in the convex $L_4/L_5$ equilateral-kite limit).
- Every collinear four-body relative equilibrium is proved spectrally unstable for all $R > 0$.

## Proof Structure & Artifacts

| File | Role |
| :--- | :--- |
| `Boruszewski_2026_Moeckel_Dominant_Mass_Four_Body.pdf` / `paper.tex` | Full 9-page preprint (companion sequel to Paper 01, DOI `10.5281/zenodo.24760176`) |
| `verify_all.sh` | One-command 5-stage end-to-end verification pipeline |
| `verify_analytic_boundaries.py`, `verify_collision_theorem.py`, `verify_equilateral_theorem.py` | Zero-float exact Python `fractions.Fraction` proofs of all 9 boundary exclusions ($R \le 10, 20, 24$) + exact `Fraction.from_float()` IEEE-754 `binary64` overlap checks |
| `interval.hpp`, `stability_engine.hpp` | Strict hardware `FE_UPWARD` outward-rounded interval library (zero transcendentals) & calibrated stability engine |
| `certify_convex.cpp` | Hardware-certified convex $D_4$ certifier using zero-projection $D_{\mathrm{CS}} = 4\operatorname{tr}(H^2) - \operatorname{tr}(H)^2 - 14\operatorname{tr}(H) - 5$ (`R <= 10, 20, 24` in 0.85–3.5 s, `failed=0`) |
| `certify_concave.cpp` | 100% transcendental-free concave $S_3$ certifier using algebraic $\Phi$ sign tests, Maclaurin/Newton inequalities, direct 6-edge $LDL^T$ inertia, and degree-2 Taylor models (`TM2`) + MVT Krawczyk + $4\times 4$ symplectic $K_4$ (`R <= 10, 20, 24`, `failed=0`) |
| `audit_boxes_rational.py` | Zero-float pure-Python exact `Fraction` leaf auditor (`9/9` self-test + `720/720` stratified and deepest convex & concave leaves across $R \le 10, 20, 24$) |
| `exact_check.py` | 80-digit `Decimal` Sturm–Hermite verifier used to calibrate Routh $n=3$, Maxwell $1+7$ ($R_{\text{crit}} = 19.97889369$), and multi-body search records |
| `independent-cross-check/` | Completely independent plain-interval C++ certifiers (no Taylor models: angle-free convex `R <= 10, 20, 24` and hybrid-chart concave `R <= 10, 20`, `failed=0`) + Phase 1 multi-body search summary ($n = 4\dots 25$) |

## One-Command Reproduction

Requires `g++` (C++20 + OpenMP) and Python 3 (standard library only, zero external packages):

```bash
# Fast Problem 15 certification (R <= 10, all 5 stages, ~80-95 s on 18 cores):
bash verify_all.sh --only 10

# Full near-sharp certification up to R <= 24 (all 5 stages, ~5-6 min on 18 cores):
bash verify_all.sh
```
