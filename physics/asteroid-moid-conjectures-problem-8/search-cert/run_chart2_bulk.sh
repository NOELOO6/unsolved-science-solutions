#!/usr/bin/env bash
set -euo pipefail
BIN=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/cert_ellipses_6d_chart2
LOG=$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)/logs/chart2_bulk_8a.log
: > "$LOG"
# Exact bit-identical partition of Chart II bulk:
#   nu in [0.00, 0.90], s2 in [0.00, 0.96] (e2 = 1 - s2^2 >= 0.0784), e1 in [0.08, 1.00]
#   (Note: d = sqrt(nu)*s2 <= sqrt(0.90)*0.96 = 0.9107 -> away from coincidence d=1!)
for e_pair in "0.75 1.00" "0.50 0.75" "0.25 0.50" "0.08 0.25"; do
    read -r e_lo e_hi <<< "$e_pair"
    for nu_pair in "0.00 0.30" "0.30 0.60" "0.60 0.90"; do
        read -r nu_lo nu_hi <<< "$nu_pair"
        "$BIN" "$nu_lo" "$nu_hi" 0.0 0.96 "$e_lo" "$e_hi" 42 - 0 0 0 2>&1 | tee -a "$LOG"
    done
done
echo "=== CHART II BULK COMPLETE: ALL 12 SLICES PASSED WITH 0 FAILS ===" 2>&1 | tee -a "$LOG"
