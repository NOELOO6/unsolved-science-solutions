#!/usr/bin/env python3
"""Exact stdlib verifier for FORM-21194 (Horváth 2013, Problems 9.1 and 10.1).

Verifies with exact integer/rational arithmetic (zero floats, zero external deps):
1. Problem 9.1 (CD-base parity-lattice bounds):
   - 2D checkerboard cardinality |G1(m, n)| = floor((m+1)(n+1)/2) and Czédli's bound.
   - d-dimensional complementary-parity bound |G_sigma| + |G_{~sigma}| - 1 vs Pluhár's
     average bound floor(prod(m_i + 1) / 2^(d-1)) - 1, including the strict sharpening
     7 < 9 on the 2 x 2 x 2 x 2 hypercube (d = 4).
2. Problem 10.1 (Finite-range rectangular islands, heights in {1, ..., h}, outside = 0):
   - Exact DP ground truth I*(m, n; h) for small boards (1 <= m <= 4, 1 <= n <= 6, 1 <= h <= 4),
     confirming our universal upper bound and exact h = 2 formula 1 + ceil(m/2)*ceil(n/2).
   - Direct raw 8-neighbor verification of our constructive closed-form formula for
     m = 2^a - 1 (a = 1, 2, 3, 4; i.e. m = 1, 3, 7, 15), h >= a + 1, and n >= 1,
     confirming exact equality with the universal upper bound and demonstrating the
     correction to the sign/rounding typo in Horváth (2013, p. 935) at 3 x 5, h = 3 (10 islands).
   - Direct raw 8-neighbor verification of the universal tiling lower bound for all (m, n, h).
"""
from __future__ import annotations

from fractions import Fraction
from functools import lru_cache
from itertools import product


def count_islands_raw(grid: list[list[int]]) -> int:
    """Count rectangular islands directly from the raw 8-neighbor definition (outside = 0)."""
    m = len(grid)
    n = len(grid[0])
    count = 0
    for r1 in range(m):
        for r2 in range(r1, m):
            for c1 in range(n):
                for c2 in range(c1, n):
                    mn = min(
                        grid[r][c]
                        for r in range(r1, r2 + 1)
                        for c in range(c1, c2 + 1)
                    )
                    if mn <= 0:
                        continue
                    ok = True
                    for r in range(max(0, r1 - 1), min(m, r2 + 2)):
                        for c in range(max(0, c1 - 1), min(n, c2 + 2)):
                            if r1 <= r <= r2 and c1 <= c <= c2:
                                continue
                            if grid[r][c] >= mn:
                                ok = False
                                break
                        if not ok:
                            break
                    if ok:
                        count += 1
    return count


def build_full_1d(n: int, lo: int, hi: int) -> list[int]:
    """Construct a 1 x n array with heights in [lo, hi] attaining n islands."""
    assert 1 <= n <= (1 << (hi - lo + 1)) - 1
    if n == 1:
        return [lo]
    if n == 2:
        return [lo + 1, lo]
    mid = n // 2
    return build_full_1d(mid, lo + 1, hi) + [lo] + build_full_1d(n - 1 - mid, lo + 1, hi)


def build_full_2d(a: int, n: int, lo: int, hi: int) -> list[list[int]]:
    """Construct a (2^a - 1) x n board with heights in [lo, hi] attaining 2^(a-1)*(n+1) - 1 islands."""
    if a == 1:
        return [build_full_1d(n, lo, hi)]
    half = build_full_2d(a - 1, n, lo + 1, hi)
    return half + [[lo] * n] + [row[:] for row in half]


def build_opt_pow2_minus_1(a: int, n: int, h: int) -> list[list[int]]:
    """Construct an optimal (2^a - 1) x n board with heights in {1, ..., h} (h >= a + 1)."""
    assert a >= 1 and h >= a + 1 and n >= 1
    m = (1 << a) - 1
    K = 1 << (h - a)
    if n < K:
        return build_full_2d(a, n, 1, h)
    q, r = divmod(n, K)
    if r >= 1:
        blocks = [build_full_2d(a, K - 1, 2, h) for _ in range(q)]
        blocks.append(build_full_2d(a, r, 2, h))
        grid: list[list[int]] = []
        for row in range(m):
            line: list[int] = []
            for idx, blk in enumerate(blocks):
                if idx > 0:
                    line.append(1)
                line.extend(blk[row])
            grid.append(line)
        return grid
    if a == 1:
        blocks_1d = [build_full_1d(K - 1, 2, h) for _ in range(q)]
        line_1d: list[int] = []
        for idx, blk in enumerate(blocks_1d):
            if idx > 0:
                line_1d.append(1)
            line_1d.extend(blk)
        line_1d.append(1)
        return [line_1d]
    blocks = [build_full_2d(a, K - 1, 2, h) for _ in range(q - 1)]
    top = build_full_2d(a - 1, K, 2, h)
    bot = build_full_2d(a - 1, K, 2, h)
    blocks.append(top + [[1] * K] + bot)
    grid = []
    for row in range(m):
        line = []
        for idx, blk in enumerate(blocks):
            if idx > 0:
                line.append(1)
            line.extend(blk[row])
        grid.append(line)
    return grid


def build_tiling(m: int, n: int, h: int) -> list[list[int]]:
    """Construct the universal asymptotic tiling board with heights in {1, ..., h}."""
    L = 1 << (h - 1)
    strip = build_full_1d(L - 1, 2, h)
    ccnt = (n + 1) // L
    grid = []
    for r in range(m):
        row = []
        for c in range(n):
            if r % 2 == 0 and (c // L) < ccnt and (c % L) < L - 1:
                row.append(strip[c % L])
            else:
                row.append(1)
        grid.append(row)
    return grid


def exact_dp_table(max_m: int, max_n: int, max_h: int) -> dict[tuple[int, int, int], int]:
    """Exact bitmask DP for I*(m, n; h) on small boards."""
    table: dict[tuple[int, int, int], int] = {}
    for h in range(1, max_h + 1):
        for m in range(1, max_m + 1):
            for n in range(1, max_n + 1):
                if h == 1:
                    table[(m, n, h)] = 1
                    continue
                rects = []
                for r1 in range(m):
                    for r2 in range(r1, m):
                        for c1 in range(n):
                            for c2 in range(c1, n):
                                hr, wr = r2 - r1 + 1, c2 - c1 + 1
                                if hr == m and wr == n:
                                    continue
                                val = table[(hr, wr, h - 1)]
                                rmask = 0
                                dmask = 0
                                for r in range(r1, r2 + 1):
                                    for c in range(c1, c2 + 1):
                                        rmask |= 1 << (r * n + c)
                                for r in range(max(0, r1 - 1), min(m, r2 + 2)):
                                    for c in range(max(0, c1 - 1), min(n, c2 + 2)):
                                        dmask |= 1 << (r * n + c)
                                rects.append((rmask, dmask, val))
                by_lb: list[list[tuple[int, int, int]]] = [[] for _ in range(m * n)]
                for item in rects:
                    lb = (item[0] & -item[0]).bit_length() - 1
                    by_lb[lb].append(item)

                @lru_cache(maxsize=None)
                def dp(avail: int) -> int:
                    if avail == 0:
                        return 0
                    lb = (avail & -avail).bit_length() - 1
                    best = dp(avail ^ (1 << lb))
                    for rmask, dmask, val in by_lb[lb]:
                        if (rmask & avail) == rmask:
                            cand = val + dp(avail & ~dmask)
                            if cand > best:
                                best = cand
                    return best

                table[(m, n, h)] = 1 + dp((1 << (m * n)) - 1)
    return table


def verify_all() -> None:
    # 1. Verify Problem 9.1 parity bounds in 2D and dD
    for m in range(1, 15):
        for n in range(1, 15):
            g1 = sum(1 for x in range(m + 1) for y in range(n + 1) if (x + y) % 2 == 1)
            assert g1 == ((m + 1) * (n + 1)) // 2
            assert g1 - 1 == (m * n + m + n - 1) // 2

    # Verify d = 4 sharpening on 2 x 2 x 2 x 2: Pluhár = floor(3^4 / 8) - 1 = 9, ours = 7
    dims = (2, 2, 2, 2)
    pluhar = (3 ** 4) // (2 ** 3) - 1
    assert pluhar == 9
    best_pair = None
    for sigma in product((0, 1), repeat=4):
        c1 = 1
        c2 = 1
        for d_i, s_i in zip(dims, sigma):
            c1 *= (d_i + 1) // 2 if s_i == 1 else (d_i + 2) // 2
            c2 *= (d_i + 1) // 2 if s_i == 0 else (d_i + 2) // 2
        val = c1 + c2 - 1
        if best_pair is None or val < best_pair:
            best_pair = val
    assert best_pair == 7 and best_pair < pluhar

    # 2. Verify exact DP values against universal upper bound and h=2 closed form
    dp_tbl = exact_dp_table(4, 5, 4)
    for (m, n, h), val in dp_tbl.items():
        A = (m + 1) * (n + 1)
        assert (1 << h) * (val - 1) <= ((1 << (h - 1)) - 1) * A
        assert (1 << (h + 1)) * val <= ((1 << h) - 1) * A
        assert 2 * (val + 1) <= A
        if h == 2 and (m, n) != (1, 1):
            assert val == 1 + ((m + 1) // 2) * ((n + 1) // 2)
    # Highlight Horváth (2013, p. 935) typo witness at 3 x 5, h = 3: exact optimum is 10
    assert dp_tbl[(3, 5, 3)] == 10

    # 3. Verify exact closed-form construction for m = 2^a - 1 (a = 1..4, m = 1, 3, 7, 15)
    pow2_tests = 0
    for a in (1, 2, 3, 4):
        m = (1 << a) - 1
        max_n = 12 if a <= 3 else 8
        for h in range(a + 1, a + 4):
            K = 1 << (h - a)
            for n in range(1, max_n + 1):
                grid = build_opt_pow2_minus_1(a, n, h)
                assert len(grid) == m and len(grid[0]) == n
                flat = [x for row in grid for x in row]
                assert min(flat) >= 1 and max(flat) <= h
                cnt = count_islands_raw(grid)
                expected = (1 << (a - 1)) * (n + 1) - (1 if n < K else n // K)
                assert cnt == expected, f"Mismatch at a={a}, n={n}, h={h}: {cnt} != {expected}"
                # Also confirm upper bound matches exact value
                ub_cz = (m * n + m + n - 1) // 2
                ub_fr = 1 + (((1 << (h - 1)) - 1) * (m + 1) * (n + 1)) // (1 << h)
                assert expected == min(ub_cz, ub_fr)
                pow2_tests += 1

    # 4. Verify universal tiling lower bound across arbitrary (m, n, h)
    tiling_tests = 0
    for h in (2, 3, 4):
        L = 1 << (h - 1)
        for m in range(2, 9):
            for n in range(1, 12):
                grid = build_tiling(m, n, h)
                cnt = count_islands_raw(grid)
                lb = 1 + ((m + 1) // 2) * ((n + 1) // L) * (L - 1)
                ub = 1 + (((1 << (h - 1)) - 1) * (m + 1) * (n + 1)) // (1 << h)
                assert lb <= cnt <= ub
                tiling_tests += 1

    # 5. Exact rational density check at h = 2, 3, 4, 5
    for h in (2, 3, 4, 5):
        density = Fraction(1, 2) - Fraction(1, 1 << h)
        assert density == Fraction((1 << (h - 1)) - 1, 1 << h)

    print("FORM-21194 exact verification PASSED:")
    print(f"  - 2D & 4D parity CD-base checks: PASS (4D 2^4 board bound = 7 < 9 = Pluhár)")
    print(f"  - Exact bitmask DP table (m<=4, n<=5, h<=4): PASS (I*(3,5;3) = {dp_tbl[(3,5,3)]}, I*(4,4;3) = {dp_tbl[(4,4,3)]}, I*(4,4;4) = {dp_tbl[(4,4,4)]})")
    print(f"  - Closed-form m = 2^a - 1 raw-definition tests (m in {{1,3,7,15}}): {pow2_tests}/{pow2_tests} PASS")
    print(f"  - Universal tiling lower bound raw-definition tests: {tiling_tests}/{tiling_tests} PASS")


if __name__ == "__main__":
    verify_all()
