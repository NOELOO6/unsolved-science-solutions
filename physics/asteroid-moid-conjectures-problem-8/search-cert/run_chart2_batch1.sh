#!/usr/bin/env bash
set -euo pipefail
cd "$(cd "$(dirname "${BASH_SOURCE[0]}")" && pwd)"
mkdir -p logs

run_chunk() {
    local name="$1" nu0="$2" nu1="$3" s20="$4" s21="$5" e10="$6" e11="$7"
    local log="logs/${name}.log"
    if [[ -f "$log" ]] && grep -q "FAIL=0 " "$log"; then
        echo "[SKIP BANKED] $name: $(grep 'FAIL=0 ' "$log" | tail -n 1)"
        return 0
    fi
    echo "=== [START] $name: nu=[$nu0,$nu1] s2=[$s20,$s21] e1=[$e10,$e11] ($(date +%H:%M:%S)) ==="
    OMP_NUM_THREADS="${OMP_NUM_THREADS:-$(nproc)}" ./cert_ellipses_6d_chart2 "$nu0" "$nu1" "$s20" "$s21" "$e10" "$e11" 48 - 0 0 0 2>&1 | tee "$log"
    grep -q "FAIL=0 " "$log"
    echo "=== [BANKED FAIL=0] $name ($(date +%H:%M:%S)) ==="
}

# Slice s06: nu=[0.60,0.90] s2=[0.00,0.96] e1=[0.50,0.75] (12 bit-exact chunks)
for nu_pair in "0.60 0.75 a" "0.75 0.90 b"; do
    read -r nu0 nu1 nt <<< "$nu_pair"
    for e1_pair in "0.50 0.625 1" "0.625 0.75 2"; do
        read -r e10 e11 et <<< "$e1_pair"
        run_chunk "c2_s06_${nt}${et}_lo"  "$nu0" "$nu1" 0.00  0.192 "$e10" "$e11"
        run_chunk "c2_s06_${nt}${et}_mid" "$nu0" "$nu1" 0.192 0.576 "$e10" "$e11"
        run_chunk "c2_s06_${nt}${et}_hi"  "$nu0" "$nu1" 0.576 0.96  "$e10" "$e11"
    done
done

# Slice s05: nu=[0.30,0.60] s2=[0.00,0.96] e1=[0.50,0.75]
for nu_pair in "0.30 0.45 a" "0.45 0.60 b"; do
    read -r nu0 nu1 nt <<< "$nu_pair"
    for e1_pair in "0.50 0.625 1" "0.625 0.75 2"; do
        read -r e10 e11 et <<< "$e1_pair"
        run_chunk "c2_s05_${nt}${et}_lo"  "$nu0" "$nu1" 0.00  0.192 "$e10" "$e11"
        run_chunk "c2_s05_${nt}${et}_mid" "$nu0" "$nu1" 0.192 0.576 "$e10" "$e11"
        run_chunk "c2_s05_${nt}${et}_hi"  "$nu0" "$nu1" 0.576 0.96  "$e10" "$e11"
    done
done

# Slice s01: nu=[0.60,0.90] s2=[0.00,0.96] e1=[0.75,1.00]
for nu_pair in "0.60 0.75 a" "0.75 0.90 b"; do
    read -r nu0 nu1 nt <<< "$nu_pair"
    for e1_pair in "0.75 0.875 1" "0.875 1.00 2"; do
        read -r e10 e11 et <<< "$e1_pair"
        run_chunk "c2_s01_${nt}${et}_lo"  "$nu0" "$nu1" 0.00  0.192 "$e10" "$e11"
        run_chunk "c2_s01_${nt}${et}_mid" "$nu0" "$nu1" 0.192 0.576 "$e10" "$e11"
        run_chunk "c2_s01_${nt}${et}_hi"  "$nu0" "$nu1" 0.576 0.96  "$e10" "$e11"
    done
done

# Slice s02: nu=[0.30,0.60] s2=[0.00,0.96] e1=[0.75,1.00]
for nu_pair in "0.30 0.45 a" "0.45 0.60 b"; do
    read -r nu0 nu1 nt <<< "$nu_pair"
    for e1_pair in "0.75 0.875 1" "0.875 1.00 2"; do
        read -r e10 e11 et <<< "$e1_pair"
        run_chunk "c2_s02_${nt}${et}_lo"  "$nu0" "$nu1" 0.00  0.192 "$e10" "$e11"
        run_chunk "c2_s02_${nt}${et}_mid" "$nu0" "$nu1" 0.192 0.576 "$e10" "$e11"
        run_chunk "c2_s02_${nt}${et}_hi"  "$nu0" "$nu1" 0.576 0.96  "$e10" "$e11"
    done
done

echo "=== ALL BATCH 1 (s06 + s05 + s01 + s02) BANKED FAIL=0! ==="
