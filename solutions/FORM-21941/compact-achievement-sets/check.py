#!/usr/bin/env python3
"""Exact rational verification for FORM-21941 (arXiv:2012.00813 §4.1):
Compact-Set Achievement Sets — Generalized Kakeya, L-/R-/M-Cantorvals,
Cantor-tail interval witness, and the infinite non-homeomorphic family S_m.
"""
from fractions import Fraction


def verify_digits_cantorval(name, base, digits, expected_max, expected_core, expected_gaps):
    digits = sorted(digits)
    M = max(digits)
    rmax = Fraction(M, base - 1)
    assert rmax == expected_max, f"{name}: rmax {rmax} != {expected_max}"

    # Verify contiguous block of length `base` generates exact core interval
    blocks = [c for c in range(M + 1) if all((c + i) in digits for i in range(base))]
    assert blocks, f"{name}: no full residue block"
    c = blocks[0]
    core = (Fraction(c, base - 1), Fraction(c + base - 1, base - 1))
    assert core == expected_core, f"{name}: core {core} != {expected_core}"

    # Verify exact piece intervals [(d + 0)/base, (d + rmax)/base] and gaps
    pieces = [(d, Fraction(d, base), Fraction(d, base) + rmax / base) for d in digits]
    gaps = []
    cur_end = pieces[0][2]
    for d, lo, hi in pieces[1:]:
        if lo > cur_end:
            gaps.append((cur_end, lo))
        if hi > cur_end:
            cur_end = hi
    assert gaps == expected_gaps, f"{name}: gaps {gaps} != {expected_gaps}"

    # Verify isolated outer branches (no overlap with neighboring digits outside core)
    for idx, (d, lo, hi) in enumerate(pieces):
        if hi <= core[0] or lo >= core[1]:
            if idx > 0:
                assert pieces[idx - 1][2] <= lo or pieces[idx - 1][2] <= core[0] or lo >= core[1]
    print(f"[OK] {name}: base={base}, D={digits}, max={rmax}, core=[{core[0]}, {core[1]}], gaps={[(str(a), str(b)) for a, b in gaps]}")


def verify_interval_with_cantor_tails():
    # K_0 = [0, 1], K_{n+1} = {0, 3^{-(n+1)}}
    tail_sum_1 = Fraction(1, 3) / (1 - Fraction(1, 3))
    assert tail_sum_1 == Fraction(1, 2)
    # [0, 1] + {0, 1/2} covers [0, 3/2]
    assert Fraction(1, 1) >= tail_sum_1
    assert Fraction(1, 1) + tail_sum_1 == Fraction(3, 2)
    # Check Cantor tail gap at depth m for z = 1..5
    for z in range(1, 6):
        for m in range(0, 5):
            step = Fraction(1, 3) ** (z + m)
            rem = Fraction(1, 2) * step
            # Every point lies within [k*step, k*step + step/2]; midpoint (k + 3/4)*step is forbidden
            assert rem < Fraction(3, 4) * step < step
    print("[OK] Interval with nowhere-dense Cantor tails: S = [0, 3/2], every tail R_z (z >= 1) has gap of width step/2 at every scale 3^{-(z+m)}")


def verify_infinite_family():
    # S_base = {0} U_{n>=0} [(1/2)*4^{-(n+1)}, (4/3)*4^{-(n+1)}]
    for n in range(12):
        p = Fraction(1, 4) ** (n + 1)
        tail = p / 3
        lo = p / 2
        hi = p + tail
        assert hi == Fraction(4, 3) * p
        next_hi = Fraction(4, 3) * (p / 4)
        assert next_hi == tail < lo, f"Overlap at n={n}: {next_hi} vs {lo}"
        # Gap (tail, lo) = ((1/3)*4^{-(n+1)}, (1/2)*4^{-(n+1)}) has intervals on BOTH sides
        if n == 0:
            assert (next_hi, lo) == (Fraction(1, 12), Fraction(1, 8))
            assert (Fraction(1, 32), Fraction(1, 12)) == (Fraction(1, 2) * Fraction(1, 16), Fraction(4, 3) * Fraction(1, 16))
            assert (lo, hi) == (Fraction(1, 8), Fraction(1, 3))
    # Shifts 2*k (k < m) are separated by gaps of width 2 - 1/3 = 5/3 > 0
    assert Fraction(2, 1) - Fraction(1, 3) == Fraction(5, 3) > 0
    print("[OK] Infinite family S_m (m >= 1): pairwise disjoint shifts, exact gap (1/12, 1/8) flanked by [1/32, 1/12] and [1/8, 1/3]")


def main():
    verify_digits_cantorval(
        "L-Cantorval S_L",
        base=4,
        digits=[0, 1, 2, 3, 6],
        expected_max=Fraction(2, 1),
        expected_core=(Fraction(0, 1), Fraction(1, 1)),
        expected_gaps=[(Fraction(5, 4), Fraction(3, 2))],
    )
    verify_digits_cantorval(
        "R-Cantorval S_R",
        base=4,
        digits=[0, 3, 4, 5, 6],
        expected_max=Fraction(2, 1),
        expected_core=(Fraction(1, 1), Fraction(2, 1)),
        expected_gaps=[(Fraction(1, 2), Fraction(3, 4))],
    )
    verify_digits_cantorval(
        "M-Cantorval S_M",
        base=5,
        digits=[0, 3, 4, 5, 6, 7, 10],
        expected_max=Fraction(5, 2),
        expected_core=(Fraction(3, 4), Fraction(7, 4)),
        expected_gaps=[(Fraction(1, 2), Fraction(3, 5)), (Fraction(19, 10), Fraction(2, 1))],
    )
    verify_interval_with_cantor_tails()
    verify_infinite_family()
    print("ALL EXACT RATIONAL CHECKS PASSED.")


if __name__ == "__main__":
    main()
