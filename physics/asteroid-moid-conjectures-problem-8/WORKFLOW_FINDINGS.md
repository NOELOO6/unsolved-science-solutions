# Workflow & Engineering Findings: 6D Interval Proof of Problem 8

A candid postmortem of what delivered real speedups, what was neutral, and which subtle bugs stalled our 6D computer-assisted proof attempts during the laptop sprint — captured so the desktop continuation avoids every dead end.

---

## 1. What Delivered Massive Real Speedups (5×–100×)

1. **1D Argument-Principle Winding Certifier (`search-cert/winding_cert.hpp`) on Gronchi's Homogeneous Self-Reciprocal Resultant $H_1(z_1), H_2(z_2)$:**
   - Certifying 2 conjugate pairs of non-real roots via 2D Krawczyk/Banach (`TM4`) stalls near fold bifurcations and near-double non-real roots.
   - Switching to Gronchi's homogeneous `(a1, a2)` degree-16 resultant — evaluated in **both** $z_1$ and swapped $z_2$ (`E1 <-> E2`) — certifies $w(H; |z|=R) \ge 2$ across root collisions without tracking individual roots.
   - Adding a `~15 μs` pure-double `Dual6` pointwise pre-screen (`wind_scan_fast_dir`) + `TM1` primary winding (`~200 μs`, `7×` faster than `TM2`) + open-half-plane `WT16..512` ray-crossing turned Winding into **70% of all certified leaves** on hard slices like `chart2_s07b2`.
2. **Higham/Rump Single-Pass `FE_UPWARD` Taylor Models (`TM4`/`TM3`/`TM2`) + Algebraic Annihilation (`eval_G0_alg`) + `-fcx-limited-range`:**
   - Keeping the FPU permanently in `FE_UPWARD` (negation trick `mul_dn(a,b) = -((-a)*b)`) eliminated tens of thousands of `fesetround()` pipeline flushes per second.
   - Isolating `-fcx-limited-range` to pure non-rigorous `std::complex<double>` midpoint heuristics eliminated libgcc `__muldc3`/`__divdc3` NaN/Inf branch overhead (verified `0` calls via `objdump`).
   - Exact algebraic cancellation of the leading singularity (`eval_G0_alg`) + `tm2_banach_fast.hpp` cut per-box 6D cost dramatically.
3. **Piece A Boundary Hyper-Optimizations (`algebra/cert_locus_b_side2_near_bulk.cpp`):**
   - Hole-Guided gating (`P`, `M1`, `C`), register-pinned `asm("+x")` directed-rounding guards, `-O3 -march=native`, lazy `UnpackD6`/`SheetPrepD6`, and zero-`fesetround` interval trig enabled banking **9/9 slabs of $a_2 \le 0.95$ (`36.4M` boxes, `FAIL: 0`)** and cut `f2_a3` max depth from `73` down to `50–52`.
4. **Piece C Tighter Two-Tier Near-Sheet Annulus + Per-Face Resumability (`algebra/cert_locus_b_hole_c.cpp`):**
   - Tightening the global near-sheet holomorphicity annulus to `[1.50, 4.0]` for $\varepsilon \in [0, 0.08]$ (keeping `[2.10, 4.0]` for `[0.08, 0.15]`) cut Face-1 boxes `1.69×` and wall time `1.61×`, and splitting into `f0..f6` banked `f0` in `22.48 s` (`FAIL: 0`).
5. **Exact Symbolic Pre-Factorization Before Any Box Splitting:**
   - Proving Theorem C (coplanar), Theorem N (needle), Theorem B1 (exact `Fraction`), Theorem B2 Side 1 (exact `Fraction`), and Tube PM-1..PM-4 divisibility over $\mathbb{Q}[a_2, e_2, b_2]$ eliminated entire singular strata analytically before interval branch-and-bound ever touched them.

---

## 2. What Was Neutral (Tested & Measured, Do Not Retry)

- **Phase-Centered Winding ($e^{-i m_0 \theta} H(R e^{i\theta})$):**
  - A/B tested on an `s07b2` pocket (`maxd = 13`): `9,812` vs `9,830` visits (`0.2%` difference, `19 s` vs `19 s`).
  - **Why:** $|e^{-i m_0 \theta}| \equiv 1$ leaves 6D parameter sensitivity `lr / mag` completely invariant, and `lr` dominates over arc discretization error `M3 h^3` on normal boxes (`d < 50`).

---

## 3. Critical Bugs & Stalls Caught (and the Final One Ready to Fix!)

1. **THE BIG ONE (Caught right before pause — `winding_cert.hpp:588-595`):**
   - **Bug:** In `certify_winding_radius_tm1`, `TM2` fallback was gated by `if (worst_ratio < 2.5 && sum_rem > 0.0) rem_killed = true;`.
   - Because $H(z)$ is a degree-16 polynomial built from degree-4 products, `TM1`'s un-cancelled $O(h^2)$ remainder `sum_rem` regularly blows up to `5×–20× mag` on depth 10–20 boxes **even when `Dual6` predicts `pred_ratio = 0.70`**.
   - Setting `rem_killed = false` whenever `worst_ratio >= 2.5` **completely suppressed `TM2` winding**, forcing 4–10 unnecessary extra levels of 6D bisection ($16\times$–$1024\times$ box blow-up!).
   - **Verified directly:** On a depth-12 `s07b2` box where original code failed (`orig_ratio = 6.59`), calling `TM2` certified `w = 4` in **one shot**. Fix this FIRST on desktop (see `CONTINUATION.md` §0).
2. **`TM2`-Before-Winding Dispatch Order (`cert_ellipses_6d_chart2.cpp:2688-2741`):**
   - Even though Winding certified 70% of leaves on `s07b2`, the code ALWAYS built `SysC1_2` + ran `try_list_2` (plus `find_c1_roots` every 5th depth) **before** calling Winding, and hardcoded `cL.prefer_wind = cR.prefer_wind = false`.
3. **Blind `q = 0` Progress Tail:**
   - Work-stealing (`stk.front() -> global_q`) kept all 9 threads saturated once `global_q` emptied, so `[prog]` showed `q=0 act=9` for 10+ hours with no way to know if `s07b2` was 20% or 95% done. **Always emit an atomic 6D volume fraction (`done=XX.XX%`) in branch-and-bound logs.**
4. **Coplanar `be` Over-Splitting & Forced Isotropic Splits (`cert_ellipses_6d_chart2.cpp:2873-2880`):**
   - Near `cI = 1`, `be_wt = max(0.05, ...)` and `if (max_wn > 4.0 * wn[dim]) dim = k_wide;` repeatedly override sensitivity-guided splitting to bisect `be` even when `hm -> 0` makes $H$ nearly independent of `be`.
5. **TURBO-V3 Edge-Case Catches (Already Fixed in Current Source):**
   - `WT128 -> WT512` (needed for steep winding arcs at `d >= 40`).
   - 2-direction winding fallback (don't skip the 2nd direction `z1`/`z2` when the 1st fails `TM1`).
   - `tm4_worthy` flag + `lm < 0.60` lazy `TM4` promotion restore (never drop promising roots before `TM4`).
   - `max_depth = 80` on Chart II (needed for thin `s07b2` pockets where `maxd = 74`).
   - `f2_a3` `max_depth = 64 -> 76` (caught 1 fail at `d = 64` near `a2 = 0.9997, f0 ≈ f1 ≈ 0.50`, then cut back to `maxd = 52`).
6. **Hardware/Throughput Reality Check:**
   - On an 18-thread laptop splitting 9+9 cores across two memory-bandwidth-heavy interval runs simultaneously, thermal throttling + cache contention kept each track around ~1,700–2,000 boxes/s (6D) and ~530–650 boxes/s (Piece A). Running one track at a time on a desktop Ryzen 7 9800X3D (96 MB 3D V-Cache + much higher sustained boost + the `TM1 rem_killed` fix) should cut total wall time drastically.
