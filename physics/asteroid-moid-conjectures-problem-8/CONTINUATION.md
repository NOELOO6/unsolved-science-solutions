# Continuation Guide: Finishing Conjecture 8A & Extending to 8B

This guide is designed for picking up cleanly on a desktop workstation (e.g., Ryzen 7 9800X3D + 64 GB RAM) after a fresh `git clone -b wip/asteroid-moid-problem-8`.

---

## Phase 0 — IMMEDIATE High-Leverage Speedup Before Running Remaining 6D Slices!

Right before pausing the laptop run, a single-box diagnostic on `chart2_s07b2` uncovered **three concrete bottlenecks** in `search-cert/winding_cert.hpp` and `search-cert/cert_ellipses_6d_chart{1,2}.cpp` that explain why `s07b2` took >12 hours on the laptop. **Fix and A/B-benchmark these FIRST (takes ~15 minutes):**

### 1. Fix the `TM1 rem_killed` Bug Suppressing `TM2` Winding (`winding_cert.hpp:588-595`)
In `certify_winding_radius_tm1` (`search-cert/winding_cert.hpp`, lines 570–595):
```cpp
double rad_u = lr + 0.65 * sum_rem + d1u * WT.h_th + 0.5 * d2u * WT.h2 + rad3_approx;
...
} else if (ti == 5) {
    // BUG: if TM1's un-cancelled O(h^2) sum_rem makes worst_ratio >= 2.5,
    // rem_killed stays FALSE and TM2 is NEVER tried even when Dual6 predicted pred_ratio < 0.75!
    if (worst_ratio < 2.5 && sum_rem > 0.0) rem_killed = true;
```
- **Verified proof of bug on `s07b2` depth-12 box:**
  - Original code: `Dual6 pred = 0.707`, `TM1` failed with `worst_ratio = 6.59 >= 2.5` $\implies$ `rem_killed = false` $\implies$ `TM2` skipped $\implies$ forced extra 6D splitting!
  - Calling `TM2` directly on the exact same box: **`certify_winding_radius(H2, R=0.2254)` certified `w = 4` in ONE SHOT!**
- **Exact fix:** Track `rad_no_rem = lr + d1u * WT.h_th + 0.5 * d2u * WT.h2 + rad3_approx`. If `rad_no_rem < 0.98 * mag` (and `sum_rem > 0.0`), set `rem_killed = true` regardless of how huge `sum_rem` is! Also do **not** overwrite `finfo->ratio` with `TM1`'s inflated `sum_rem` ratio when `pres[di].pred_ratio < 2.4` (otherwise `wind_near = (wf.ratio < 2.4)` falsely turns off!).

### 2. Try Winding BEFORE `TM2` on Deep / `prefer_wind` Boxes (`cert_ellipses_6d_chart{1,2}.cpp:2688-2741`)
- In `s07b2`, **70% of all certified leaves (`30.2M / 43.4M`)** were certified by Winding, yet the loop ALWAYS built `SysC1_2` + ran `try_list_2` (plus `find_c1_roots` every 5th depth!) **before** calling `try_certify_winding_c2`.
- Meanwhile `Node::prefer_wind` already exists in the struct, and is hardcoded to `false` at lines 2883–2884!
- **Exact fix:** Propagate `prefer_wind = wind_near || (wf.ratio < 1.8)` to children (or try Winding first whenever `nd.depth >= 12` or `nd.prefer_wind` is true), skipping `build_sys_c2_2` + `find_c1_roots` completely on every box that Winding certifies or nears!
- Also lower `try_wind` threshold from `nd.depth >= 14` down to `nd.depth >= 10` (depth-12 probe already showed 43% Winding pass rate vs 15% `TM2`).

### 3. Fix `be` Over-Splitting Near Coplanar (`cI -> 1`) + Add Exact 6D Volume Progress (`cert_ellipses_6d_chart{1,2}.cpp:2873-2880`)
- Near `cI = 1`, `hm = (1 - cI)/2 -> 0`, so the system barely depends on `be`, yet `be_wt = max(0.05, ...)` and `if (max_wn > 4.0 * wn[dim]) dim = k_wide;` repeatedly override sensitivity-guided splitting and waste factors of $2^k$ splitting `be` (and irrelevant wide coordinates on codimension-2/3 pockets). A/B test relaxing `be_wt` floor (e.g. `max(0.005, ...)`) and relaxing the `4.0 * wn[dim]` override (e.g. `12.0` or only when `sens_pick[k_wide] > 1e-4 * best_s`).
- Add an atomic `double vol_done` (or `uint64_t` scaled by `1e12 / tot_vol`) incremented on every certified/excluded leaf and printed as `done=XX.XX%` on `[prog]` lines so no slice ever runs blind once `q = 0`!
- Also check `winding_cert.hpp:202,248` (`r < 0.997`, `R = min(0.985, ...)`): near a fold bifurcation where a non-real root sits at $|z| \in [0.985, 0.996]$, raising the radius cap to `0.995` lets Winding catch the gap.

**Important:** Benchmark changes #1–#3 on a small 5-second test pocket of `s07b2` (e.g. `nu=[0.75,0.90] s2=[0.768,0.96] e1=[0.375,0.50]` restricted to `al=[0,0.15], cI=[0.85,1.00], be=[2.9,3.4]`) and verify `FAIL=0` + real wall-time speedup before launching the full sweep!

---

## Phase 1 — Finish Track 1 (Boundary Theorems B2-II & B3)

All runner scripts auto-skip already-banked `FAIL=0` / `UNRESOLVED: 0` logs.

1. **Finish Piece A (`f2_a3`, `f0_a3`, `f1_a3`) and Piece C (`f1..f6`):**
   ```bash
   bash build_all.sh
   bash algebra/run_piece_a_and_c.sh | tee algebra/logs/piece_a_and_c_master.log
   ```
   - Note: `f2_a3` already had `maxd = 52/76` at 2.15M boxes before pause (`0` fails). All 9 of `a2 <= 0.95` and Piece C `f0` are already banked and auto-skipped.
2. **Finish Theorem B3 lower bands (`e1 in [0.045, 0.35]`):**
   ```bash
   bash algebra/run_b3_remaining.sh | tee algebra/logs/b3_remaining_master.log
   ```
   - Uses stepped tight `eps_c(e1)` across 7 bands (`0.30..0.35` down to `0.045..0.07`). Record the exact finalized `(e1_lo, e1_hi, eps_c)` step-table!
3. **Re-verify exact rational zero-gap domain union:**
   - Update `algebra/verify_domain_union_8a.py` with the finalized B3 $\varepsilon_c(e_1)$ step-table and confirm any `f2_a3` Hole P/seam constants in `cert_locus_b_side2_near_bulk.cpp` match `cert_locus_b_tubes_pm.cpp` and `cert_locus_b_hole_c.cpp`.
   - Run `python3 algebra/verify_domain_union_8a.py` and confirm `ZERO GAPS!`.

---

## Phase 2 — Finish Track 2 (6D Bulk Atlas + B4 + Outer Shell)

After applying and verifying Phase 0 speedups in BOTH `cert_ellipses_6d_chart2.cpp` and `cert_ellipses_6d_chart1.cpp` (and rebuilding via `bash build_all.sh`):

1. **Chart II Bulk (22 remaining slices):**
   ```bash
   bash search-cert/run_chart2_all_bulk.sh | tee -a search-cert/logs/chart2_all_bulk_master.log
   ```
   - Already banked (`s05b, s06b, s07b1, s08b`) are auto-skipped.
   - If `s10b` (`nu=[0.60,0.90], e1=[0.08,0.25]`) is heavy, split into `s10b1 (0.60..0.75)` and `s10b2 (0.75..0.90)` just like `s07b`.
2. **Chart II $\nu \in [0.90, 1.00]$ overlap** (ensure zero seam gap between Chart II and Chart I at $\nu = 0.90$, matching `search-cert/verify_coverage_8a.py`).
3. **Chart I Bulk (`e1 in [0.08, 1.00]`):**
   - Check `max_depth` in `search-cert/run_chart1_bulk.sh` (raise from `42` to `80` if needed) and add per-slice resumable logs before running:
   ```bash
   bash search-cert/run_chart1_bulk.sh
   bash search-cert/run_chart1_highe1.sh
   ```
4. **Near-Circle Bridge B4:**
   - Update `eps_c` argument in `search-cert/run_b4_bridge.sh` to match the finalized Theorem B3 step-table at `e1 <= 0.08` (currently hardcoded `0.001` in script — verify against B3!), then run:
   ```bash
   bash search-cert/run_b4_bridge.sh
   ```
5. **Outer Shell (`d in [0.90, 1.00]`):**
   - Update `box_excluded()` in `cert_ellipses_6d_chart1.cpp` and `cert_ellipses_6d_chart2.cpp` (and `search-cert/run_outer_shell.sh`) to exclude **only** the finalized stepped-$\varepsilon_c(e_1)$ Theorem B3 tube, then run:
   ```bash
   bash search-cert/run_outer_shell.sh
   ```
6. **Negative Controls & Audit:**
   - Verify the compiled C++ binaries reject known 16-stationary-point non-confocal configurations (`shared/moid_ref.py`).
   - Audit `-fcx-limited-range` isolation (must ONLY touch non-rigorous `std::complex` heuristics, never `FE_UPWARD` `Iv`/`TM1`/`TM2`/`TM4`), `FE_UPWARD` self-tests, and `verify_coverage_8a.py`.
   - Create single-command `verify_all.sh`, write & compile LaTeX Preprint #33, visually inspect rendered PDF pages, and merge to `main` + create GitHub Release!

---

## Phase 3 — Continuation to Conjecture 8B ($\le 4$ Local Minima)

Once 8A is 100% certified and published, the codebase is already wired for 8B:

- **Already proved for 8B:**
  - Theorem P (all 3D confocal parabolas: $\le 3$ local minima, $0$ local maxima).
  - Theorem B1 (tiny $\mathcal{E}_2$, `algebra/verify_theorem_b1_tiny_e2.py`).
  - Theorem B2 Side 1 (`algebra/verify_theorem_b2_side1.py`) and Side 2-Far (`algebra/logs/cert_b2_side2_far.log`, `#total <= 4` stationary points!).
- **Free 8B certificates already built into Chart I & II:**
  - Notice `cert_ellipses_6d_chart{1,2}.cpp` already track `cert_8b_free` (`ok2.size() >= 3` $\implies$ $\ge 6$ non-real roots $\implies$ $\le 10$ real stationary points $\implies$ by Morse theory on $\mathbb{T}^2$, $\chi(\mathbb{T}^2) = 0$ and $\#\text{max} \ge 1$ gives $\#\text{min} \le 4$ for FREE!) and support `save_todo` binary dumping of boxes where `ok2.size() == 2` (only 4 non-real roots certified, so 12 real stationary points might exist).
- **What 8B needs on the `todo` subset (boxes with 12 possible real stationary points):**
  1. Certify either **a 3rd non-real root pair** (or winding number $w \ge 3 \implies \le 10$ real stationary points), OR
  2. Certify **strictly positive Hessian / Morse index** on the real stationary points to show $\#\text{max} \ge 2$ (since $\#\text{min} + \#\text{max} = \#\text{saddle}$ and $\#\text{min} + \#\text{max} + \#\text{saddle} \le 12 \implies \#\text{min} + \#\text{max} \le 6$, so $\#\text{max} \ge 2 \implies \#\text{min} \le 4$!).
  3. Extend B2 Side 2-Near (where real stationary points are explicitly separated into outer/inner sheets) and B3 coincidence tube (`#max >= 2` or `w >= 3`) to 8B.
