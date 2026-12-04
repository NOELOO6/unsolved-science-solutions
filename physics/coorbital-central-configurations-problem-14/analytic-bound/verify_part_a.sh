#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

FLAGS="-O2 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra"

echo "=== 1. Zero-Float Exact Rational Infinite Tail Certification (ALL N >= 80) ==="
python3 certify_tail_exact.py | tee cert_tail_exact_80plus.txt

echo "=== 2. Compiling Strict FE_UPWARD IEEE-754 Interval Certifier (N = 13..79) ==="
g++ $FLAGS certify_partA_interval.cpp -o certify_partA_interval

echo "=== 3. Running Soundness Sanity Tests & N = 8 Salo-Yoder Negative Controls ==="
./certify_partA_interval --sanity

echo "=== 4. Running Complete Strict FE_UPWARD Certification for ALL N = 13..79 ==="
./certify_partA_interval 13 79 | tee cert_partA_13_79.txt

echo "=== ALL PART A CERTIFICATIONS (ALL N >= 13) PASSED! ==="
