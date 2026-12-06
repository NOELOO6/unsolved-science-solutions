#!/usr/bin/env bash
set -euo pipefail

cd "$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-$(nproc)}"

BIN="./algebra/cert_ellipse_coinc"
LOGDIR="./algebra/logs"
mkdir -p "$LOGDIR"

# Remaining Theorem B3 (Conjecture 8A, w>=2) bands covering e_1 in [0.045, 0.35]:
# (Bands [0.35, 0.45], [0.45, 0.55], [0.55, 0.70], [0.70, 0.80], [0.80, 1.00] are already permanently banked.)
BANDS=(
  "0.30 0.35 0.000035 88 8 cert_b3_030_035.log"
  "0.25 0.30 0.000015 88 8 cert_b3_025_030.log"
  "0.20 0.25 0.000008 88 8 cert_b3_020_025.log"
  "0.15 0.20 0.000004 88 8 cert_b3_015_020.log"
  "0.10 0.15 0.0000015 88 8 cert_b3_010_015.log"
  "0.07 0.10 0.0000005 88 8 cert_b3_007_010.log"
  "0.045 0.07 0.00000015 88 8 cert_b3_0045_007.log"
)

for entry in "${BANDS[@]}"; do
  read -r ELO EHI EPS MAXD NE1 LOGNAME <<< "$entry"
  LOG="$LOGDIR/$LOGNAME"
  if [[ -f "$LOG" ]] && grep -q "UNRESOLVED:   0" "$LOG"; then
    echo "[SKIP] $LOGNAME already banked (UNRESOLVED: 0)"
    continue
  fi
  echo "================================================================"
  echo "[START $(date -Is)] B3 e1=[$ELO, $EHI] eps=$EPS maxd=$MAXD ne1=$NE1 -> $LOGNAME"
  echo "================================================================"
  "$BIN" "$ELO" "$EHI" "$EPS" "$MAXD" "$NE1" 1 2>&1 | tee "$LOG"
  if ! grep -q "UNRESOLVED:   0" "$LOG"; then
    echo "[ABORT $(date -Is)] $LOGNAME did NOT certify with UNRESOLVED: 0!"
    exit 2
  fi
  echo "[BANKED $(date -Is)] $LOGNAME PASSED (UNRESOLVED: 0)!"
done

echo "ALL REMAINING THEOREM B3 BANDS [0.045, 0.35] BANKED WITH UNRESOLVED: 0!"
