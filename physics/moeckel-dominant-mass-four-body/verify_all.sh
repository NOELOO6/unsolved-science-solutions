#!/usr/bin/env bash
# verify_all.sh
#
# Self-contained end-to-end verification of the proof of Moeckel's Dominant Mass
# Conjecture (Albouy-Cabral-Santos Problem 15) for n = 4:
#   Every planar Newtonian 4-body relative equilibrium (collinear, convex, or concave;
#   arbitrary positive masses; zero symmetry assumptions) with dominant-mass ratio
#   R = m_max / (M - m_max) <= 24 is spectrally and linearly unstable.
#
# Usage:
#   bash verify_all.sh           # Full certification: R <= 10, 20, 24 (~5-6 min total)
#   bash verify_all.sh --only 10 # Fast Problem 15 check: R <= 10 (~80 s total)

set -euo pipefail

SCRIPT_DIR="$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
cd "$SCRIPT_DIR"

CONCAVE_ARGS=()
CONCAVE_AUDIT="audit_concave_sample.txt"
if [[ "${1:-}" == "--only" && -n "${2:-}" ]]; then
    CONCAVE_ARGS=(--only "$2")
    CONCAVE_AUDIT="audit_concave_R${2}_sample.txt"
fi

STRICT_FLAGS=(-O2 -std=c++20 -frounding-math -fno-fast-math -ffp-contract=off -fopenmp -Wall -Wextra -Werror)

echo "================================================================================"
echo "  MOECKEL DOMINANT MASS CONJECTURE (n = 4) -- COMPLETE PROOF VERIFICATION"
echo "================================================================================"
echo ""

echo "[1/5] Exact zero-float rational verification of all 9 analytic boundary theorems + binary64 overlap..."
python3 verify_analytic_boundaries.py
echo ""

echo "[2/5] Compiling & running hardware-certified CONVEX certifier (R <= 10, 20, 24)..."
g++ "${STRICT_FLAGS[@]}" certify_convex.cpp -o certify_convex
./certify_convex --export-audit audit_convex_sample.txt
echo ""

echo "[3/5] Compiling & running hardware-certified CONCAVE certifier (transcendental-free + TM2 4x4 K4)..."
g++ "${STRICT_FLAGS[@]}" certify_concave.cpp -o certify_concave
./certify_concave "${CONCAVE_ARGS[@]}" --export-audit "$CONCAVE_AUDIT"
echo ""

echo "[4/5] Zero-float pure-Python exact rational auditor self-test + CONVEX leaf audit..."
python3 audit_boxes_rational.py --self-test
python3 audit_boxes_rational.py --file audit_convex_sample.txt
echo ""

echo "[5/5] Zero-float pure-Python exact rational audit of exported CONCAVE leaves..."
python3 audit_boxes_rational.py --file "$CONCAVE_AUDIT"
echo ""

echo "================================================================================"
echo "  ALL 5 VERIFICATION STAGES PASSED 100% (ZERO GAPS, ZERO WARNINGS, ZERO FLOATS IN AUDITS)!"
echo "================================================================================"
