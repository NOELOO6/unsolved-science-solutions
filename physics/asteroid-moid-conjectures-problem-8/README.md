# Asteroid MOID Conjectures — Albouy–Cabral–Santos Problem 8 (`[WIP Checkpoint]`)

> **Status:** Work-in-progress checkpoint paused for transfer to a faster desktop workstation (Ryzen 7 9800X3D).
> **Scope of this branch:** Computer-assisted proof of **Conjecture 8A** (at most 12 isolated stationary points of the squared distance $D(u,v) = \|\mathbf{r}_1(u) - \mathbf{r}_2(v)\|^2$ between any two distinct 3D confocal ellipses), plus the already-completed proof of **Theorem P** (both 8A and 8B for all 3D confocal parabolas).
> **Do not cite this WIP branch as a completed proof of Conjecture 8A yet** — remaining certification slices are explicitly listed below and in [`CONTINUATION.md`](CONTINUATION.md).

---

## Problem Statement

Given two distinct non-circular confocal ellipses $\mathcal{E}_1, \mathcal{E}_2 \subset \mathbb{R}^3$ sharing a focus at the origin (representing two Keplerian orbits around the Sun), the **Minimum Orbit Intersection Distance (MOID)** is achieved at a local minimum of $D(u,v) = \|\mathbf{r}_1(u) - \mathbf{r}_2(v)\|^2$ on $\mathbb{T}^2$:

- **Conjecture 8A (Gronchi 2002 / ACS 2012 Problem 8, Part 1):** $D(u,v)$ has at most **12** isolated stationary points on $\mathbb{T}^2$ (equivalent to at least **4** non-real / 2 conjugate pairs of complex solutions of the degree-16 resultant / biquadratic system).
- **Conjecture 8B (Part 2, deferred to desktop continuation):** $D(u,v)$ has at most **4** local minima on $\mathbb{T}^2$.

All numerical certifications use strict IEEE-754 directed rounding (`FE_UPWARD`, `-frounding-math -fno-fast-math -ffp-contract=off`) or exact arbitrary-precision rational arithmetic (`Python Fraction` / exact symbolic polynomials over $\mathbb{Q}$).

---

## Current Progress Summary

### 100% Banked & Verified (`FAIL = 0` / Exact Symbolic)

| Component | Region / Statement | Method | Verified Log / Script |
| :--- | :--- | :--- | :--- |
| **Reference & Negative Controls** | >1M confocal samples (`max_stat=12, max_min=4`); 16-pt / 5-min non-confocal controls | Exact algebraic solver + 200k-pt coverage check | `shared/moid_ref.py`, `search-cert/verify_coverage_8a.py` |
| **Theorem P (All 3D Confocal Parabolas)** | $e_1 = e_2 = 1$: $\le 5$ stat, $\le 3$ local min, $0$ local max (both 8A & 8B) | 4D interval certification + coincidence/cusp/perp-anti blow-ups | `search-cert/cert_parabolas_4d.cpp`, `algebra/cert_parabola_coinc*.cpp` |
| **Theorem C (Coplanar Ellipses)** | $I = 0$: algebraic proof of $\le 12$ stationary points | Exact degree-16 resultant factorization ($Q_1 Q_2 R_{12}$) | `algebra/probe_coplanar.cpp` |
| **Theorem N (Needle Boundary)** | $\delta = 0$ ray/needle boundary | Analytic 5-line proof across all 3D configs | Documented in proof architecture |
| **Theorem B1 (Tiny Inner Orbit)** | $\rho \le 0.05$ (Corollary B1-A + Cases A & B, 8A & 8B) | Exact `Fraction` Cauchy + $M$-matrix | `algebra/verify_theorem_b1_tiny_e2.py` |
| **Theorem B2 Side 1** | $a_2 \le 3 e_1$, $e_1, e_2, I \le 0.05$ (8A & 8B) | Exact `Fraction` ($\rho_{\text{ub}} = 0.99034 < 1$) | `algebra/verify_theorem_b2_side1.py` |
| **Theorem B2 Side 2-Far** | $3 e_1 \le a_2 \le 7.14 e_1$ | `FE_UPWARD` 258 boxes (`0.005 s`, `FAIL: 0`) | `algebra/logs/cert_b2_side2_far.log` |
| **Theorem B2 Tubes PM Lemmas** | Exact divisibility lemmas PM-1..PM-4 over $\mathbb{Q}[a_2, e_2, b_2]$ | Zero-float exact symbolic algebra | `algebra/logs/verify_tubes_pm_vanishing.log` |
| **Theorem B2 Side 2-Near Piece B** | Tubes P, M1, M3 + companions (Phases 0–4) | `FE_UPWARD` (`1,701 s`, `FAIL: 0`) | `algebra/logs/cert_b2_tubes_pm.log` |
| **Theorem B2 Side 2-Near Piece A** | **9 / 12 slabs banked** (ALL 9/9 of $a_2 \le 0.95$: `f0/f1/f2 × a0/a1/a2`) | `FE_UPWARD` (`36.4M` boxes, `FAIL: 0`) | `algebra/logs/cert_b2_piece_a_f{0,1,2}_a{0,1,2}.log` |
| **Theorem B2 Side 2-Near Piece C** | **1 / 7 faces banked** (`f0`, `16,609` boxes, `22.5 s`, `FAIL: 0`) | `FE_UPWARD` two-tier annulus `[1.50, 4.0]` / `[2.10, 4.0]` | `algebra/logs/cert_b2_hole_c_f0.log` |
| **Theorem B3 (Coincidence Tube)** | **5 / 12 bands banked** ($e_1 \in [0.35, 1.00]$, all 7 faces) | `FE_UPWARD` (`2.99M` boxes, `UNRESOLVED: 0`) | `algebra/logs/cert_b3_{035_045..080_100}.log` |
| **Exact Domain-Union Check** | Exact rational seam & overlap audit of B1/B2/B3 | Exact `Fraction` (`ZERO GAPS!`) | `algebra/logs/verify_domain_union_8a.log` |
| **Lemma D0-7 ($\delta = 0$ Blow-Up)** | Critical-7 blow-up near $\delta = 0$ | `FE_UPWARD` (`2,786` boxes, `3.21 s`, `FAIL=0`) | `search-cert/logs/d0_crit7_lemma.log` |
| **Chart II 6D Bulk Atlas** | **4 / 26 slices banked** (`s05b, s06b, s07b1, s08b`) | `FE_UPWARD` (`21.5M` certified leaves, `FAIL=0`) | `search-cert/logs/chart2_s{05b,06b,07b1,08b}.log` |

### Remaining Work to Complete Conjecture 8A

1. **Boundary Track (`algebra/`):**
   - **Piece A:** 3 thin outer slabs `a2 in [0.95, 1.00]` (`f2_a3`, `f0_a3`, `f1_a3`) via `algebra/run_piece_a_and_c.sh`.
   - **Piece C:** 6 remaining faces (`f1..f6`) via `algebra/run_piece_a_and_c.sh`.
   - **Theorem B3:** 7 lower $e_1$ bands (`[0.045, 0.35]`) via `algebra/run_b3_remaining.sh`.
   - Re-run `python3 algebra/verify_domain_union_8a.py` with the finalized B3 $\varepsilon_c(e_1)$ step-table.
2. **6D Bulk Atlas (`search-cert/`):**
   - **Apply the newly identified 1-line `TM1 rem_killed` fix in `search-cert/winding_cert.hpp` (see `CONTINUATION.md` §1!) BEFORE running the remaining 6D slices** — it unblocks `TM2` winding on medium boxes where `TM1`'s $O(h^2)$ remainder previously suppressed `TM2`.
   - **Chart II Bulk:** 22 remaining slices in `search-cert/run_chart2_all_bulk.sh` (`s07b2`, `s02b`, `s01b1`, `s01b2`, 6 `*a` near-parabolic slices, 6 low-$\nu$ slices, 6 small-$e_1$ slices) + $\nu \in [0.90, 1.00]$ overlap.
   - **Chart I Bulk:** 16 slices in `search-cert/run_chart1_bulk.sh` + high-$e_1$ cap `[0.98, 1.00]` (`run_chart1_highe1.sh`).
   - **Near-Circle Bridge B4:** `search-cert/run_b4_bridge.sh`.
   - **Outer Shell:** `search-cert/run_outer_shell.sh` (synced to finalized B3 $\varepsilon_c(e_1)$).
3. **Final Verification & Packaging:**
   - Independent code audit of all C++ certifiers + negative-control rejection check + single-command `verify_all.sh` + LaTeX preprint.

---

## Quick Start on a Fresh Machine

```bash
git clone -b wip/asteroid-moid-problem-8 https://github.com/NOELOO6/unsolved-science-solutions.git
cd unsolved-science-solutions/physics/asteroid-moid-conjectures-problem-8

# 1. Build all certifiers with strict IEEE-754 directed-rounding flags
bash build_all.sh

# 2. Verify exact symbolic/rational theorems and zero-gap domain union
python3 algebra/verify_theorem_b1_tiny_e2.py
python3 algebra/verify_theorem_b2_side1.py
python3 algebra/verify_tubes_pm_vanishing.py
python3 algebra/verify_domain_union_8a.py
python3 search-cert/verify_coverage_8a.py

# 3. Resume automatically (already-banked FAIL=0 logs are auto-skipped!)
#    Read CONTINUATION.md FIRST to apply the winding_cert.hpp speedup before launching 6D slices!
OMP_NUM_THREADS=16 bash algebra/run_piece_a_and_c.sh
```

See [`CONTINUATION.md`](CONTINUATION.md) for the exact step-by-step desktop resume plan (8A finish + 8B continuation) and [`WORKFLOW_FINDINGS.md`](WORKFLOW_FINDINGS.md) for the full engineering postmortem.
