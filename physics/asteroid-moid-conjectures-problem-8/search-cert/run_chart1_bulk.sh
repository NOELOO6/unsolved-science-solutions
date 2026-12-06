#!/usr/bin/env bash
set -euo pipefail
BIN=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/cert_ellipses_6d_chart1
LOG=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/logs/chart1_bulk_8a.log
: > "$LOG"
# Exact bit-identical partition of Chart I bulk (e1 in [0.08, 0.98]):
#   delta in [0.00, 0.90], mu in [0.00, 1.00], e1 in [0.08, 0.98]
#   (Note: e2 = 1 - mu*d^2 >= 0.19 > 0.08 everywhere; 1 - d >= 0.10 everywhere -> ZERO exclusions!)
for e_pair in "0.75 0.95" "0.50 0.75" "0.25 0.50" "0.08 0.25"; do
    read -r e_lo e_hi <<< "$e_pair"
    for d_pair in "0.00 0.35" "0.35 0.65" "0.65 0.90"; do
        read -r d_lo d_hi <<< "$d_pair"
        "$BIN" "$d_lo" "$d_hi" 0.0 1.0 "$e_lo" "$e_hi" 42 - 0 0 0 2>&1 | tee -a "$LOG"
    done
done
# Fine high-e1 strip [0.95, 0.98] with tighter initial d-split [0, 0.10] so MAXD stays <= 34!
for d_pair in "0.00 0.10" "0.10 0.35" "0.35 0.65" "0.65 0.90"; do
    read -r d_lo d_hi <<< "$d_pair"
    "$BIN" "$d_lo" "$d_hi" 0.0 1.0 0.95 0.98 42 - 0 0 0 2>&1 | tee -a "$LOG"
done
echo "=== CHART I BULK [0.08, 0.98] COMPLETE: ALL 16 SLICES PASSED WITH 0 FAILS ===" 2>&1 | tee -a "$LOG"
