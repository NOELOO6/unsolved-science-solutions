#!/usr/bin/env bash
set -euo pipefail
DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LOG="$DIR/logs/outer_shell_8a.log"
: > "$LOG"

# Locked cutoffs (#483, #484):
#   e_circ = 0.08, eta_B = 0.05, e_B_lo = 0.045, eps_c = 0.001
# Exact outer boundary shell (d in [0.90, 1.00] Chart I, nu in [0.90, 1.00] Chart II) minus B3 & e_circ:

echo "=== [1/2] Chart I Outer Shell: d in [0.90, 1.00], mu in [0, 1.0], e1 in [0.08, 1.00] ===" 2>&1 | tee -a "$LOG"
for e_pair in "0.08 0.25" "0.25 0.50" "0.50 0.75" "0.75 0.95" "0.95 1.00"; do
    read -r e_lo e_hi <<< "$e_pair"
    "$DIR/cert_ellipses_6d_chart1" 0.90 1.00 0.0 1.0 "$e_lo" "$e_hi" 44 - 0.08 0.05 0.001 2>&1 | tee -a "$LOG"
done

echo "=== [2/2] Chart II Outer Shell: nu in [0.90, 1.00], s2 in [0, 0.96], e1 in [0.08, 1.00] ===" 2>&1 | tee -a "$LOG"
for e_pair in "0.08 0.25" "0.25 0.50" "0.50 0.75" "0.75 1.00"; do
    read -r e_lo e_hi <<< "$e_pair"
    "$DIR/cert_ellipses_6d_chart2" 0.90 1.00 0.0 0.96 "$e_lo" "$e_hi" 44 - 0.08 0.05 0.001 2>&1 | tee -a "$LOG"
done

echo "=== OUTER SHELL COMPLETE: ALL SLICES PASSED WITH 0 FAILS ===" 2>&1 | tee -a "$LOG"
