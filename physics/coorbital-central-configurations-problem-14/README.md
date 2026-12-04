# Complete Unconditional Resolution of Albouy–Cabral–Santos Problem 14

**Preprint (Zenodo):** [doi:10.5281/zenodo.24808033](https://doi.org/10.5281/zenodo.24808033) · **Release:** [`v1.0-coorbital-problem-14`](https://github.com/NOELOO6/unsolved-science-solutions/releases/tag/v1.0-coorbital-problem-14)

Complete, zero-symmetry, four-tier proof of **Albouy–Cabral–Santos Problem 14** (Jaume Llibre's planar $(1 + N)$-body co-orbital central configuration conjecture) across **all integers $N \ge 1$**, smashing the 1994 Casasayas–Llibre–Nunes uniqueness threshold $N \ge e^{73} \approx 5.05 \times 10^{31}$ all the way down to the sharp transition $N = 9$ and completing the exact Salo–Yoder classification and non-degeneracy certification for all $N \le 8$.

## Main Theorem

Consider the non-coalescent $\varepsilon \to 0^+$ limits of planar Newtonian central configurations consisting of one dominant central body of unit mass $m_0 = 1$ and $N$ equal satellites of mass $\varepsilon > 0$ on $S^1$, solving

$$F_i(\theta) := \sum_{j \neq i} \sin(\theta_i - \theta_j)\left(\frac{1}{8|\sin((\theta_i - \theta_j)/2)|^3} - 1\right) = 0 \qquad (i = 0, \dots, N-1).$$

With **zero symmetry assumptions** and **zero gaps**:

1. **Part A ($N \ge 9$ — Uniqueness of the regular $N$-gon):** For **every** integer $N \ge 9$, the regular $N$-gon is the unique collision-free solution (up to rotation).
2. **Part B ($N \le 8$ — Reflection symmetry, exact enumeration, and smooth $\varepsilon > 0$ lifting):** For every $1 \le N \le 8$, every solution is reflection-symmetric about a line through the central body (independently confirming Albouy–Fu 2009 for $N = 4$ and Huangfu–Meng 2026 `arXiv:2610.31036` for $5 \le N \le 8$). For $N = 3, 4, 5, 6, 7, 8$, there are **exact $O(2)$ counts `3, 3, 3, 3, 5, 3`** (20 configurations total, matching Salo–Yoder 1988). All 20 equilibria are certified strictly non-degenerate ($\|I - YJ\|_\infty \le 2.44 \times 10^{-7}$) and lift uniquely and analytically to genuine planar $(1+N)$-body central configurations for small $\varepsilon > 0$.

## Four-Tier Proof Structure & Artifacts

| Regime | Proved Result | Verification Method | Verified Log |
| :--- | :--- | :--- | :--- |
| **$N = 3..8$** | **Part B:** Exact counts `3,3,3,3,5,3`, exact reflection symmetry ($R_s(K_{\mathrm{box}}) \subset U_{\mathrm{box}}$), 20/20 non-degenerate | Strict hardware `FE_UPWARD` IEEE-754 interval B&B + Krawczyk (`small-n-cert/certify_unconditional_v2.cpp`, `certify_salo_yoder.cpp`) | `small-n-cert/cert_3_to_10_verified.txt` |
| **$N = 9..12$** | **Part A:** Unique regular $N$-gon | Strict hardware `FE_UPWARD` interval B&B + Identity $(\star)$ pruning (`small-n-cert/certify_unconditional_v2.cpp`, `certify_maxgap_star.cpp`; $N=10$ double-certified) | `small-n-cert/cert_10_11_12_maxgap_verified.txt` |
| **$N = 13..79$** | **Part A:** Unique regular $N$-gon (`67/67` certified, `fail=0`) | Strict `FE_UPWARD` 2D quadtree + Mode-1/2 cubic-remainder Parseval Region A + zero-division Region B + Abel-summation & 4-harmonic coupled Spectral Dual Region C (`analytic-bound/certify_partA_interval.cpp`, `shared/interval.hpp`) | `analytic-bound/cert_partA_13_79.txt` (`min_r = 1.000030`) |
| **ALL $N \ge 80$** | **Part A:** Unique regular $N$-gon (all even & odd $N \to \infty$) | **100% zero-float** pure Python `int`/`fractions.Fraction` certifier (`analytic-bound/certify_tail_exact.py`), global lemma $g'(\phi) < -2/\phi^3$, exact $N \ge 80$ monotonicity | `analytic-bound/cert_tail_exact_80plus.txt` (`min_r = 1.0000286`, `10.0 s`) |

## One-Command Reproduction

Requires `g++` (C++20 + OpenMP) and Python 3 (standard library only, zero external packages):

```bash
# Fast zero-float exact rational infinite tail (ALL N >= 80, ~10 s on 1 core):
python3 analytic-bound/certify_tail_exact.py

# Complete 4-tier end-to-end verification (ALL N >= 3, ~25-35 min on 14-18 cores):
bash verify_all.sh
```

See also:
- `Boruszewski_2026_Coorbital_Central_Configurations_Problem_14.pdf` / `paper.tex` — Complete 13-page preprint with TikZ diagrams.
- `small-n-cert/PROOF_SMALL_N.md` and `analytic-bound/PROOF_PART_A.md` — Detailed lemma-by-lemma mathematical documentation.
- `shared/coorbital_ref.py` — 90-digit `Decimal` reference and full 2D $\varepsilon \to 0^+$ lifting verification.
