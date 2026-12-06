#!/usr/bin/env bash
set -euo pipefail

ROOT="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"

STRICT_FLAGS="-O3 -std=c++17 -march=native -frounding-math -fno-fast-math -ffp-contract=off -fopenmp"
CHART6D_FLAGS="$STRICT_FLAGS -fcx-limited-range"

echo "[1/3] Compiling algebra/ boundary certifiers..."
cd "$ROOT/algebra"
g++ $STRICT_FLAGS cert_locus_b_side2_far.cpp       -o cert_locus_b_side2_far &
g++ $STRICT_FLAGS cert_locus_b_tubes_pm.cpp        -o cert_locus_b_tubes_pm &
g++ $STRICT_FLAGS cert_locus_b_side2_near_bulk.cpp -o cert_locus_b_side2_near_bulk &
g++ $STRICT_FLAGS cert_locus_b_hole_c.cpp          -o cert_locus_b_hole_c &
g++ $STRICT_FLAGS cert_ellipse_coinc.cpp           -o cert_ellipse_coinc &
g++ $STRICT_FLAGS cert_parabola_coinc.cpp          -o cert_parabola_coinc &
g++ $STRICT_FLAGS cert_parabola_coinc_shell2.cpp   -o cert_parabola_coinc_shell2 &
wait

echo "[2/3] Compiling search-cert/ 6D and parabola certifiers..."
cd "$ROOT/search-cert"
g++ $CHART6D_FLAGS cert_ellipses_6d_chart2.cpp     -o cert_ellipses_6d_chart2 &
g++ $CHART6D_FLAGS cert_ellipses_6d_chart1.cpp     -o cert_ellipses_6d_chart1 &
g++ $STRICT_FLAGS  cert_d0_crit7_lemma.cpp         -o cert_d0_crit7_lemma &
g++ $STRICT_FLAGS  cert_near_circle_b4_med.cpp     -o cert_near_circle_b4_med &
g++ $STRICT_FLAGS  cert_near_circle_b4_small.cpp   -o cert_near_circle_b4_small &
g++ $STRICT_FLAGS  cert_near_circle_b4_parab.cpp   -o cert_near_circle_b4_parab &
g++ $STRICT_FLAGS  cert_parabolas_4d.cpp           -o cert_parabolas_4d &
g++ $STRICT_FLAGS  cert_parabola_cusp.cpp          -o cert_parabola_cusp &
g++ $STRICT_FLAGS  cert_parabola_perp_anti.cpp     -o cert_parabola_perp_anti &
wait

echo "[3/3] Verifying zero __muldc3/__divdc3 calls in 6D Chart I & II binaries..."
M1=$(objdump -d cert_ellipses_6d_chart1 | grep -c "__muldc3\|__divdc3" || true)
M2=$(objdump -d cert_ellipses_6d_chart2 | grep -c "__muldc3\|__divdc3" || true)
echo "  Chart I __muldc3/__divdc3 calls:  $M1"
echo "  Chart II __muldc3/__divdc3 calls: $M2"
test "$M1" -eq 0 && test "$M2" -eq 0
echo "BUILD COMPLETE."
