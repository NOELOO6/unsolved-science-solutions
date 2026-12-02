#!/usr/bin/env python3
"""Exact stdlib verification for FORM-20408 (Baber-Talbot Question 1.2 refutation).

Verifies:
1. Exact Q_n^d-freeness of the 2-interval modular construction S_{n, d} by
   exhaustive enumeration of ALL d-subcubes t in Q_n^d for small (n, d),
   including d = 5 (m = 1), d = 6, d = 7, d = 8 (m = 2).
2. Exact finite-n density bound |S_{n, d}| / |Q_n^2| >= 1 - 1 / (2 a b c)
   verified both analytically and against exact enumeration.
3. Strict inequality 2 a(m) b(m) c(m) > (m + 1)^3 for all m = 1..500, and
   2 a(m) b(m) c(m) > max((m + 1)^3, (3m + 1)^2) for all m = 3..500.
4. Exact comparison table at m = 1..12 (including m = 7, d = 23: 863/864 > 511/512 > 483/484).
"""

from fractions import Fraction
from itertools import combinations, product
from math import comb


def params(d: int):
    """Return (T, a, b, c) for the two-interval modular construction at dimension d >= 3."""
    assert d >= 3
    T = (d + 1) // 2
    a = T // 2
    b = T - a
    c = d + 1 - T
    assert a >= 1 and b >= 1 and c >= 1
    assert a + b + c == d + 1
    return T, a, b, c


def min_residue(L: int, M: int) -> tuple[int, int]:
    """Return (r*, count) minimizing |{x in {0,1}^L : sum(x) == r (mod M)}|."""
    counts = [0] * M
    for w in range(L + 1):
        counts[w % M] += comb(L, w)
    assert sum(counts) == (1 << L)
    r_star = min(range(M), key=lambda r: counts[r])
    assert M * counts[r_star] <= (1 << L)
    return r_star, counts[r_star]


def build_construction(n: int, d: int):
    """Build the forbidden set F and allowed set S = Q_n^2 \\ F explicitly."""
    h = n // 2
    T, a, b, c = params(d)

    # Precompute min_residue(L, M)
    mr_cache = {}

    def get_mr(L: int, M: int) -> int:
        key = (L, M)
        if key not in mr_cache:
            mr_cache[key] = min_residue(L, M)[0]
        return mr_cache[key]

    forbidden = set()
    total_q2 = 0
    for i, j in combinations(range(n), 2):
        L0 = i
        L1 = j - i - 1
        L2 = n - 1 - j
        for bits in product((0, 1), repeat=n - 2):
            total_q2 += 1
            # Reconstruct 2-subcube tuple over {0, 1, '*'}
            w0 = sum(bits[:L0])
            w1 = sum(bits[L0 : L0 + L1])
            w2 = sum(bits[L0 + L1 :])
            is_forb = False
            if j < h:
                if (
                    w0 % a == get_mr(L0, a)
                    and w1 % b == get_mr(L1, b)
                    and w2 % c == get_mr(L2, c)
                ):
                    is_forb = True
            elif i >= h:
                if (
                    w0 % c == get_mr(L0, c)
                    and w1 % b == get_mr(L1, b)
                    and w2 % a == get_mr(L2, a)
                ):
                    is_forb = True
            if is_forb:
                s = list(bits[:L0]) + ["*"] + list(bits[L0 : L0 + L1]) + ["*"] + list(bits[L0 + L1 :])
                forbidden.add(tuple(s))

    assert total_q2 == comb(n, 2) * (1 << (n - 2))
    return total_q2, forbidden


def verify_qnd_free_exhaustive(n: int, d: int):
    """Exhaustively check EVERY d-subcube t in Q_n^d contains a forbidden 2-subcube."""
    total_q2, forbidden = build_construction(n, d)
    T, a, b, c = params(d)

    num_d_subcubes = 0
    for flip_pos in combinations(range(n), d):
        flip_set = set(flip_pos)
        fixed_pos = [idx for idx in range(n) if idx not in flip_set]
        for fixed_bits in product((0, 1), repeat=n - d):
            num_d_subcubes += 1
            # Check if ANY 2-subcube inside t is in forbidden
            found = False
            for i, j in combinations(flip_pos, 2):
                other_flips = [idx for idx in flip_pos if idx != i and idx != j]
                base = [None] * n
                for idx, val in zip(fixed_pos, fixed_bits):
                    base[idx] = val
                base[i] = "*"
                base[j] = "*"
                for assign in product((0, 1), repeat=d - 2):
                    for idx, val in zip(other_flips, assign):
                        base[idx] = val
                    if tuple(base) in forbidden:
                        found = True
                        break
                if found:
                    break
            assert found, f"Counterexample d-subcube at n={n}, d={d}, flip_pos={flip_pos}"

    assert num_d_subcubes == comb(n, d) * (1 << (n - d))
    allowed = total_q2 - len(forbidden)
    density = Fraction(allowed, total_q2)
    bound = Fraction(1) - Fraction(1, 2 * a * b * c)
    assert density >= bound, f"Density {density} < bound {bound}"
    print(
        f"[EXHAUSTIVE OK] n={n}, d={d} (T={T}, a={a}, b={b}, c={c}): "
        f"checked all {num_d_subcubes} {d}-subcubes; "
        f"|S|/|Q_n^2| = {allowed}/{total_q2} = {float(density):.6f} >= {bound} = {float(bound):.6f}"
    )


def verify_algebraic_bounds():
    """Verify exact inequalities for m = 1..500 and print table for m = 1..12."""
    print("\nExact comparison for d = 3m + 2:")
    print(f"{'m':>3} {'d':>4} {'(a,b,c)':>12} {'2abc':>8} {'(m+1)^3':>9} {'(3m+1)^2':>9} {'New LB':>12} {'C2 LB':>12} {'D2 LB':>12}")
    for m in range(1, 501):
        d = 3 * m + 2
        T, a, b, c = params(d)
        denom_new = 2 * a * b * c
        denom_c2 = (m + 1) ** 3
        denom_d2 = (3 * m + 1) ** 2
        assert denom_new > denom_c2, f"Failed beating C2 at m={m}"
        if m >= 3:
            assert denom_new > denom_d2, f"Failed beating D2 at m={m}"
        if m <= 12:
            print(
                f"{m:>3} {d:>4} {str((a, b, c)):>12} {denom_new:>8} {denom_c2:>9} {denom_d2:>9} "
                f"{1 - 1/denom_new:>12.7f} {1 - 1/denom_c2:>12.7f} {1 - 1/denom_d2:>12.7f}"
            )

    # Highlight m = 7 (d = 23), threshold of Question 1.2
    T7, a7, b7, c7 = params(23)
    assert (T7, a7, b7, c7) == (12, 6, 6, 12)
    assert 2 * a7 * b7 * c7 == 864
    assert Fraction(863, 864) > Fraction(511, 512) > Fraction(483, 484)
    print("\n[m=7, d=23 CHECK OK] pi_2(23) >= 863/864 > 511/512 (C2) > 483/484 (D2).")

    # Verify finite-n pair-count inequality 2*(C(h,2) + C(n-h,2)) <= C(n,2) for n = 2..1000
    for n in range(2, 1001):
        h = n // 2
        assert 2 * (comb(h, 2) + comb(n - h, 2)) <= comb(n, 2)
    print("[PAIR COUNT CHECK OK] 2*(C(floor(n/2),2) + C(ceil(n/2),2)) <= C(n,2) for all n=2..1000.")


if __name__ == "__main__":
    for (n, d) in [(5, 5), (6, 5), (7, 5), (8, 5), (6, 6), (7, 6), (8, 7), (8, 8), (9, 8)]:
        verify_qnd_free_exhaustive(n, d)
    verify_algebraic_bounds()
    print("\nALL CHECKS PASSED.")
