#!/usr/bin/env python3
"""Exact integer verification for FORM-20164 (PTF Sparsity for Inner Product Mod 2
and Rocco Servedio's PTF Sparsity Multiplicativity Conjecture).

Verifies with zero floating-point arithmetic:
1. IP_6 (2n = 6 bits) admits an explicit 26-monomial integer PTF in the {-1, 1}
   Walsh-Fourier basis (26 < 27 = 3^3), refuting Srikanth Srinivasan's 2010
   conjecture for every n >= 3 via tensor powers (upper bound 26^{floor(n/3)} * 3^{n mod 3}).
2. AND_3 xor AND_3 (6 bits, identical functions each requiring exact PTF sparsity 4)
   admits an explicit 15-monomial integer PTF (15 < 16 = 4 * 4), refuting
   Rocco Servedio's PTF sparsity multiplicativity conjecture.
3. AND_3 xor AND_2 (5 bits, padded to 6 bits, requiring exact PTF sparsities 4 and 3)
   admits an explicit 11-monomial integer PTF (11 < 12 = 4 * 3).
4. Exact Farkas-certificate verification of the lower bounds mon_pm(IP_2) = 3,
   mon_pm(AND_2) = 3, and mon_pm(AND_3) = 4.
"""

from __future__ import annotations

import itertools
import sys


def chi(mask: int, x: int) -> int:
    """Walsh-Fourier character chi_S(x) = (-1)^{<S, x>} in {-1, 1}."""
    return -1 if (mask & x).bit_count() % 2 == 1 else 1


def ip_val(n: int, x: int) -> int:
    """Inner product mod 2 on 2n bits: (-1)^{sum_{i=0}^{n-1} a_i b_i}."""
    acc = 0
    for i in range(n):
        a = (x >> (2 * i)) & 1
        b = (x >> (2 * i + 1)) & 1
        acc ^= a & b
    return -1 if acc else 1


def and_val(k: int, x: int) -> int:
    """AND_k on {-1, 1}^k (encoded via x in {0, 1}^k with 0 <-> +1, 1 <-> -1):
    returns +1 iff x == 0 (all +1s), else -1."""
    assert 0 <= x < (1 << k)
    return 1 if x == 0 else -1


def verify_ptf(name: str, n_bits: int, truth_table: list[int],
               terms: list[tuple[int, int]]) -> int:
    """Verify strictly positive margin f(x) * P(x) > 0 for all x in {0,1}^n_bits."""
    N = 1 << n_bits
    assert len(truth_table) == N
    masks = [m for m, _ in terms]
    weights = [w for _, w in terms]
    assert len(masks) == len(set(masks)), f"{name}: duplicate monomial mask"
    assert all(0 <= m < N for m in masks), f"{name}: mask out of range"
    assert all(w != 0 for w in weights), f"{name}: zero weight present"

    min_margin = None
    for x in range(N):
        val = sum(w * chi(m, x) for m, w in terms)
        margin = truth_table[x] * val
        assert margin > 0, f"{name}: failed at x={x}: f(x)={truth_table[x]}, P(x)={val}"
        if min_margin is None or margin < min_margin:
            min_margin = margin
    assert min_margin is not None and min_margin >= 1
    print(f"[PASS] {name}: n_bits={n_bits}, sparsity={len(terms)}, min_margin={min_margin}")
    return min_margin


def verify_and_lower_bound(k: int) -> None:
    """Verify by exact F_2 orthogonality that no <= k monomials can sign-represent AND_k."""
    N = 1 << k
    for cols in itertools.combinations(range(N), k):
        s0 = cols[0]
        diffs = [c ^ s0 for c in cols[1:]]
        # Find nonzero v orthogonal to all diffs over F_2
        witness_v = None
        for v in range(1, N):
            if all(((v & d).bit_count() & 1) == 0 for d in diffs):
                witness_v = v
                break
        assert witness_v is not None, f"AND_{k}: missing orthogonal witness for {cols}"
        # Verify chi_{c}(x ^ v) = chi_{s0}(v) * chi_{c}(x) for all c in cols
        sign = chi(s0, witness_v)
        for c in cols:
            assert chi(c, witness_v) == sign
        # If sign == +1: P(v) = P(0), contradicting AND_k(0) = +1, AND_k(v) = -1.
        # If sign == -1: pick x not in {0, v}; then P(x ^ v) = -P(x), contradicting
        # AND_k(x) = AND_k(x ^ v) = -1.
        assert and_val(k, 0) == 1 and and_val(k, witness_v) == -1
        other = next(x for x in range(1, N) if x != witness_v)
        assert (other ^ witness_v) != 0 and and_val(k, other) == -1 and and_val(k, other ^ witness_v) == -1
    print(f"[PASS] Exact F_2-orthogonality lower bound mon_pm(AND_{k}) >= {k + 1} "
          f"(checked all C({N},{k}) supports)")


def main() -> int:
    # 1. IP_2 exact sparsity 3
    ip2_tt = [ip_val(1, x) for x in range(4)]
    ip2_terms = [(0, 1), (1, 1), (2, 1)]
    verify_ptf("IP_2", 2, ip2_tt, ip2_terms)
    verify_and_lower_bound(2)  # IP_2 is equivalent to AND_2 up to bit/output flip

    # 2. IP_6 explicit 26-monomial PTF (< 27 = 3^3)
    ip6_tt = [ip_val(3, x) for x in range(64)]
    ip6_terms = [
        (0, 5), (4, 8), (5, 8), (6, 10), (9, 6),
        (12, -7), (13, -11), (14, -11), (26, 7), (32, 13),
        (34, 7), (37, 16), (38, 10), (42, 4), (43, -12),
        (44, -11), (45, -13), (46, -17), (48, -14), (50, -12),
        (53, -13), (54, -11), (59, 11), (60, 10), (61, 8),
        (62, 16),
    ]
    assert len(ip6_terms) == 26 < 3**3
    verify_ptf("IP_6 (refutes Srinivasan 3^n)", 6, ip6_tt, ip6_terms)

    # Check universal strict bound 26^(n//3) * 3^(n%3) < 3^n for n = 3..30
    for n in range(3, 31):
        bound = (26 ** (n // 3)) * (3 ** (n % 3))
        assert bound < 3**n
    print("[PASS] Universal tensor bound 26^{floor(n/3)} * 3^{n mod 3} < 3^n verified for n=3..30")

    # 3. AND_3 exact sparsity 4
    and3_tt = [and_val(3, x) for x in range(8)]
    and3_terms = [(0, -2), (1, 1), (2, 1), (4, 1)]
    verify_ptf("AND_3", 3, and3_tt, and3_terms)
    verify_and_lower_bound(3)

    # 4. AND_3 xor AND_3 explicit 15-monomial PTF (< 16 = 4 * 4)
    and3_and3_tt = [and_val(3, x >> 3) * and_val(3, x & 7) for x in range(64)]
    and3_and3_terms = [
        (0, 39), (3, -15), (6, -13), (7, -15), (32, -17),
        (38, 11), (39, 9), (40, -19), (43, 11), (46, 9),
        (48, -17), (53, 9), (55, 9), (56, -7), (60, 9),
    ]
    assert len(and3_and3_terms) == 15 < 4 * 4
    verify_ptf("AND_3 xor AND_3 (refutes Servedio, symmetric 4*4=16 -> 15)", 6, and3_and3_tt, and3_and3_terms)

    # 5. AND_3 xor AND_2 explicit 11-monomial PTF (< 12 = 4 * 3)
    # Using canonical AND_3(x0,x1,x2) * AND_2(y0,y1):
    # From earlier verified 11-term PTF on f(x) = +1 iff x=1 (bit 0 = 1) and g(y) = -1 iff y=3 (bits 0,1 = 1),
    # flipping bit 2 (mask 4) maps x=1 to x=0 (canonical AND_3), flipping bits 0,1 (mask 3) maps y=3 to y=0,
    # and negating output maps g to canonical AND_2.
    # Let's transform directly: flip_mask = 4 | 3 = 7, negate overall sign!
    raw_terms_32 = [
        (0, -7), (1, -7), (2, -7), (3, 9), (7, 5),
        (10, 5), (12, -7), (17, 9), (20, -3), (30, -3), (31, 5),
    ]
    flip_mask = 7
    and3_and2_terms = [(m, -w * chi(m, flip_mask)) for m, w in raw_terms_32]
    and3_and2_tt = [and_val(3, x >> 2) * and_val(2, x & 3) for x in range(32)]
    assert len(and3_and2_terms) == 11 < 4 * 3
    verify_ptf("AND_3 xor AND_2 (refutes Servedio, 4*3=12 -> 11)", 5, and3_and2_tt, and3_and2_terms)

    print("\nCanonical AND_3 xor AND_2 11-term coefficients:", and3_and2_terms)
    print("ALL CHECKS PASSED WITH ZERO FLOATING-POINT ARITHMETIC.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
