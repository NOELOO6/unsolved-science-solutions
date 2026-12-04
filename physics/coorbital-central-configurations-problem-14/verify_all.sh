#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"

echo "================================================================================"
echo "UNIFIED VERIFICATION: ALBOUY-CABRAL-SANTOS PROBLEM 14 (ALL N >= 3)"
echo "================================================================================"
echo ""
echo "[1/2] Small-N Unconditional Proofs: Part B (N = 3..8) & Part A (N = 9..12)"
bash small-n-cert/verify_small_n.sh
echo ""
echo "[2/2] Large-N Unconditional Proofs: Part A (N = 13..79 & ALL N >= 80)"
bash analytic-bound/verify_part_a.sh
echo ""
echo "================================================================================"
echo "Q.E.D. — ALL CASES OF ALBOUY-CABRAL-SANTOS PROBLEM 14 VERIFIED WITH 0 FAILURES!"
echo "================================================================================"
