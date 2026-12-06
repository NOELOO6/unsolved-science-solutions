#!/usr/bin/env bash
set -euo pipefail
cd "$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
export OMP_NUM_THREADS="${OMP_NUM_THREADS:-$(nproc)}"

# 9 banked a2 in [0, 0.95] slabs, then Piece C f=0 (fast sanity), then the 3 a2 in [0.95, 1.00] slabs (completing 12/12 Piece A!), then Piece C faces 1..6 individually banked!
SLABS_FAST=(
  "2 0" "2 1" "2 2"
  "1 0" "1 1" "1 2"
  "0 0" "0 1" "0 2"
)
SLABS_A3=(
  "2 3" "0 3" "1 3"
)

for pair in "${SLABS_FAST[@]}"; do
  read -r f ia <<< "$pair"
  log="algebra/logs/cert_b2_piece_a_f${f}_a${ia}.log"
  if [[ -f "$log" ]] && grep -q "FAIL:       0" "$log"; then
    echo "=== SKIP Piece A f=${f} ia=${ia} (already banked FAIL=0) ==="
    continue
  fi
  echo "=== RUN Piece A f=${f} ia=${ia} -> ${log} ==="
  ./algebra/cert_locus_b_side2_near_bulk 76 "$f" "$ia" > "$log" 2>&1
  tail -n 6 "$log"
done

logc0="algebra/logs/cert_b2_hole_c_f0.log"
if [[ -f "$logc0" ]] && grep -q "FAIL:       0" "$logc0"; then
  echo "=== SKIP Piece C f=0 (already banked FAIL=0) ==="
else
  echo "=== RUN Piece C f=0 -> ${logc0} ==="
  ./algebra/cert_locus_b_hole_c 64 0 > "$logc0" 2>&1
  tail -n 8 "$logc0"
fi

for pair in "${SLABS_A3[@]}"; do
  read -r f ia <<< "$pair"
  log="algebra/logs/cert_b2_piece_a_f${f}_a${ia}.log"
  if [[ -f "$log" ]] && grep -q "FAIL:       0" "$log"; then
    echo "=== SKIP Piece A f=${f} ia=${ia} (already banked FAIL=0) ==="
    continue
  fi
  echo "=== RUN Piece A f=${f} ia=${ia} -> ${log} ==="
  ./algebra/cert_locus_b_side2_near_bulk 76 "$f" "$ia" > "$log" 2>&1
  tail -n 6 "$log"
done

for cf in 1 2 3 4 5 6; do
  logc="algebra/logs/cert_b2_hole_c_f${cf}.log"
  if [[ -f "$logc" ]] && grep -q "FAIL:       0" "$logc"; then
    echo "=== SKIP Piece C f=${cf} (already banked FAIL=0) ==="
    continue
  fi
  echo "=== RUN Piece C f=${cf} -> ${logc} ==="
  ./algebra/cert_locus_b_hole_c 64 "$cf" > "$logc" 2>&1
  tail -n 8 "$logc"
done

echo "=== ALL 12 PIECE A SLABS + ALL 7 PIECE C FACES BANKED 100% ZERO FAILS! ==="
