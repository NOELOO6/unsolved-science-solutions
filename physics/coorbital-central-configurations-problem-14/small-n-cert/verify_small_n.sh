#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

FLAGS="-O2 -frounding-math -fno-fast-math -ffp-contract=off"
THREADS="${OMP_NUM_THREADS:-14}"

echo "=== Compiling strict FE_UPWARD small-N certifiers ==="
g++ $FLAGS certify_salo_yoder.cpp -o certify_salo_yoder
g++ $FLAGS -fopenmp certify_unconditional_v2.cpp -o certify_unconditional_v2
g++ $FLAGS -fopenmp certify_maxgap_star.cpp -o certify_maxgap_star

echo "=== 1. Non-degeneracy of all 20 Salo-Yoder equilibria (N=3..8) ==="
./certify_salo_yoder

echo "=== 2. Negative control tests (must detect dropped/non-regular roots!) ==="
if OMP_NUM_THREADS=$THREADS ./certify_unconditional_v2 8 --drop-known 1; then
    echo "ERROR: negative control N=8 drop-known 1 unexpectedly passed!" >&2
    exit 1
fi
if OMP_NUM_THREADS=$THREADS ./certify_maxgap_star 8; then
    echo "ERROR: negative control maxgap N=8 unexpectedly passed!" >&2
    exit 1
fi
echo "Negative controls PASSED (both detected exact non-regular roots)."

echo "=== 3. Unconditional Part B (N=3..8) and Part A (N=9..10) via certify_unconditional_v2 ==="
for N in 3 4 5 6 7 8 9 10; do
    OMP_NUM_THREADS=$THREADS ./certify_unconditional_v2 "$N"
done

echo "=== 4. Unconditional Part A (N=10, 11, 12) via certify_maxgap_star ==="
for N in 10 11 12; do
    OMP_NUM_THREADS=$THREADS ./certify_maxgap_star "$N"
done

echo "=== ALL SMALL-N CERTIFICATIONS (N = 3..12) PASSED! ==="
