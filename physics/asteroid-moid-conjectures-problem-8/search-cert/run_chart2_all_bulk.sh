#!/usr/bin/env bash
set -euo pipefail
cd "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p logs

run_slice() {
    local name="$1" nu0="$2" nu1="$3" s20="$4" s21="$5" e10="$6" e11="$7"
    local log="logs/${name}.log"
    if [[ -f "$log" ]] && grep -q "FAIL=0 " "$log"; then
        echo "[SKIP BANKED] $name: $(grep 'FAIL=0 ' "$log" | tail -n 1)"
        return 0
    fi
    echo "[START $(date +%H:%M:%S)] $name: nu=[$nu0,$nu1] s2=[$s20,$s21] e1=[$e10,$e11]"
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-$(nproc)}" ./cert_ellipses_6d_chart2 "$nu0" "$nu1" "$s20" "$s21" "$e10" "$e11" 80 - 0 0 0 > "$log" 2>&1
    grep -q "FAIL=0 " "$log"
    echo "[BANKED $(date +%H:%M:%S)] $name: $(grep 'FAIL=0 ' "$log" | tail -n 1)"
}

# 1. Clean mid/high-nu e1>=0.25 *b slices FIRST (s06b, s05b, s08b already BANKED -> auto-skipped!)
run_slice chart2_s06b  0.60 0.90 0.192 0.96  0.50 0.75
run_slice chart2_s05b  0.30 0.60 0.192 0.96  0.50 0.75
run_slice chart2_s08b  0.30 0.60 0.192 0.96  0.25 0.50
run_slice chart2_s07b1 0.60 0.75 0.192 0.96  0.25 0.50
run_slice chart2_s07b2 0.75 0.90 0.192 0.96  0.25 0.50
run_slice chart2_s02b  0.30 0.60 0.192 0.96  0.75 1.00
run_slice chart2_s01b1 0.60 0.75 0.192 0.96  0.75 1.00
run_slice chart2_s01b2 0.75 0.90 0.192 0.96  0.75 1.00

# 2. Clean mid/high-nu e1>=0.25 *a slices (s2=[0.00, 0.192], dense 16-R + M=64->128->256 Winding)
run_slice chart2_s05a 0.30 0.60 0.00  0.192 0.50 0.75
run_slice chart2_s08a 0.30 0.60 0.00  0.192 0.25 0.50
run_slice chart2_s06a 0.60 0.90 0.00  0.192 0.50 0.75
run_slice chart2_s07a 0.60 0.90 0.00  0.192 0.25 0.50
run_slice chart2_s02a 0.30 0.60 0.00  0.192 0.75 1.00
run_slice chart2_s01a 0.60 0.90 0.00  0.192 0.75 1.00

# 3. Low-nu band e1>=0.25 (nu=[0.00, 0.30], dynamic Corollary B1-A + Case A + Case B)
run_slice chart2_s03b 0.00 0.30 0.192 0.96  0.75 1.00
run_slice chart2_s03a 0.00 0.30 0.00  0.192 0.75 1.00
run_slice chart2_s04b 0.00 0.30 0.192 0.96  0.50 0.75
run_slice chart2_s04a 0.00 0.30 0.00  0.192 0.50 0.75
run_slice chart2_s09b 0.00 0.30 0.192 0.96  0.25 0.50
run_slice chart2_s09a 0.00 0.30 0.00  0.192 0.25 0.50

# 4. Small-e1 band (e1=[0.08, 0.25]: will also optimize via E1<->E2 swap for e2>=0.25!)
run_slice chart2_s11b 0.30 0.60 0.192 0.96  0.08 0.25
run_slice chart2_s10b 0.60 0.90 0.192 0.96  0.08 0.25
run_slice chart2_s11a 0.30 0.60 0.00  0.192 0.08 0.25
run_slice chart2_s10a 0.60 0.90 0.00  0.192 0.08 0.25
run_slice chart2_s12b 0.00 0.30 0.192 0.96  0.08 0.25
run_slice chart2_s12a 0.00 0.30 0.00  0.192 0.08 0.25

echo "=== ALL 12 CHART II BULK SLICES (24 BIT-EXACT LOGS) BANKED FAIL=0! ==="
