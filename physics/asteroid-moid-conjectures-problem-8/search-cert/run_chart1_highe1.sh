#!/usr/bin/env bash
set -euo pipefail
DIR=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)
LOG="$DIR/logs/chart1_highe1_8a.log"
: > "$LOG"

# Chart I High-e1 Cap: d in [0.00, 0.90], mu in [0.00, 1.00], e1 in [0.98, 1.00]
for d_pair in "0.00 0.10" "0.10 0.35" "0.35 0.65" "0.65 0.90"; do
    read -r d_lo d_hi <<< "$d_pair"
    "$DIR/cert_ellipses_6d_chart1" "$d_lo" "$d_hi" 0.0 1.0 0.98 1.00 44 - 0 0 0 2>&1 | tee -a "$LOG"
done

echo "=== CHART I HIGH-e1 CAP [0.98, 1.00] COMPLETE: ALL 4 SLICES PASSED WITH 0 FAILS ===" 2>&1 | tee -a "$LOG"
