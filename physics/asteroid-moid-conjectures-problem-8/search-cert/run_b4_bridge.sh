#!/usr/bin/env bash
set -euo pipefail
DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LOG="$DIR/logs/b4_bridge_8a.log"
: > "$LOG"

# Locked cutoffs (#483, #484):
#   e_circ = 0.08, eta_B = 0.05, e_B_lo = 0.045, eps_c = 0.001
# Exact zero-gap cover of min(e1, e2) <= 0.08 (ordered e1 <= e2) minus B2 & B3:

echo "=== [1/5] B4-Med: inv_a2 in [0, 2.0], e1 in [0, 0.08], th2 in [0, 1.17] ===" 2>&1 | tee -a "$LOG"
for ia_pair in "0.0 0.5" "0.5 1.0" "1.0 1.5" "1.5 2.0"; do
    read -r ia_lo ia_hi <<< "$ia_pair"
    "$DIR/cert_near_circle_b4_med" "$ia_lo" "$ia_hi" 0.0 0.08 0.0 1.17 44 0.05 0.001 2>&1 | tee -a "$LOG"
done

echo "=== [2/5] B4-Small: r=e1+a2 in [0, 0.58], lam1 in [0, 1.0], th2 in [0, 1.17] ===" 2>&1 | tee -a "$LOG"
for r_pair in "0.0 0.15" "0.15 0.35" "0.35 0.58"; do
    read -r r_lo r_hi <<< "$r_pair"
    "$DIR/cert_near_circle_b4_small" "$r_lo" "$r_hi" 0.0 1.0 0.0 1.17 44 0.05 2>&1 | tee -a "$LOG"
done

echo "=== [3/5] B4-Parab (p2_new >= p1_new): e1 in [0.91, 1.00], r_ek in [0, 1.08], lam_e in [0, 1.0] ===" 2>&1 | tee -a "$LOG"
for e_pair in "0.91 0.96" "0.96 1.00"; do
    read -r e_lo e_hi <<< "$e_pair"
    "$DIR/cert_near_circle_b4_parab" "$e_lo" "$e_hi" 0.0 1.08 0.0 1.0 44 2>&1 | tee -a "$LOG"
done

echo "=== [4/5] B4-Parab (p2_new <= p1_new, Chart II): nu in [0, 1.0], s2 in [0.955, 1.00], e1 in [0.91, 1.00] ===" 2>&1 | tee -a "$LOG"
"$DIR/cert_ellipses_6d_chart2" 0.0 1.0 0.955 1.00 0.91 1.00 44 - 0 0 0 2>&1 | tee -a "$LOG"

echo "=== [5/5] B4-Parab (p2_new <= p1_new, Chart I overlap): d in [0.95, 1.00], mu in [0.90, 1.00], e1 in [0.91, 1.00] ===" 2>&1 | tee -a "$LOG"
"$DIR/cert_ellipses_6d_chart1" 0.95 1.00 0.90 1.00 0.91 1.00 44 - 0 0 0 2>&1 | tee -a "$LOG"

echo "=== B4 NEAR-CIRCLE BRIDGE COMPLETE: ALL SLICES PASSED WITH 0 FAILS ===" 2>&1 | tee -a "$LOG"
