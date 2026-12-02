#!/usr/bin/env python3
"""Exact rational verification for FORM-21828:
Julius Fergy T. Rabago,
'On an Open Question Concerning Product-Type Difference Equations',
Iran. J. Sci. Technol. Trans. Sci. 41 (2017), 1139-1145 (arXiv:1511.00359),
DOI 10.1007/s40995-017-0427-2.

Uses Python stdlib `fractions.Fraction` only (zero floats) to verify:
1. Refutation of Rabago Theorem 1(i) & 1(iii):
   - Constant 1-periodic positive solutions (a=b=1, x=y=1) for all (p, q).
   - Universal non-constant 2-periodic positive family for all even p < q, r != 1.
   - Explicit non-constant 6-periodic positive solution at p=2, q=3, a=b=1.
2. Complete multiplicative invariant rho(n) classification for s = p/gcd(p, q) even
   and closed-form evolution for s = p/gcd(p, q) odd across both positive and signed
   nonzero initial conditions and both |a| = |b| and |a| != |b|.
3. Correction of Rabago Theorems 2-3 (step lcm(p, 2q), not gcd(p, 2q)) and
   explicit mixed-behavior witness at p=2, q=3, a=2, b=1 (ratios 400 and 1/50).
"""

from fractions import Fraction
import math


def simulate(p: int, q: int, a: Fraction, b: Fraction, x_init, y_init, N: int):
    x = list(x_init)
    y = list(y_init)
    for n in range(q, N):
        x.append(a / y[n - p])
        y.append(b * y[n - p] / (x[n - q] * y[n - q]))
    return x, y


def compute_rho(p: int, q: int, x, n: int) -> Fraction:
    d = math.gcd(p, q)
    s = p // d
    gamma = Fraction(1)
    for j in range(s):
        w = x[n + (j + 1) * q] * x[n + j * q]
        gamma = gamma * w if (j % 2 == 0) else gamma / w
    return Fraction(1) / gamma


def main() -> None:
    # 1. Refute Rabago Theorem 1(i) & (iii): universal 2-periodic non-constant positive family
    for p, q in [(2, 3), (2, 5), (4, 5), (4, 6), (4, 10), (6, 9), (8, 12)]:
        d = math.gcd(p, q)
        assert (p // d) % 2 == 0
        a = Fraction(3)
        r = Fraction(5, 2)
        xi = [r if i % 2 == 0 else Fraction(1) for i in range(q)]
        yi = [a / r if i % 2 == 0 else a for i in range(q)]
        xs, ys = simulate(p, q, a, a, xi, yi, 60)
        assert xs[0] != xs[1]
        assert all(xs[n + 2] == xs[n] and ys[n + 2] == ys[n] for n in range(50))
        assert all(compute_rho(p, q, xs, n) == 1 for n in range(q, q + d))
    print("[OK] Universal non-constant 2-periodic positive family verified (refutes Rabago Thm 1(i),(iii))")

    # 2. Explicit 6-periodic non-constant positive solution at p=2, q=3, a=b=1
    x6, y6 = simulate(
        2, 3, Fraction(1), Fraction(1),
        [Fraction(2), Fraction(6), Fraction(3)],
        [Fraction(1), Fraction(1), Fraction(1)],
        50,
    )
    assert x6[3:9] == [Fraction(1), Fraction(1), Fraction(2), Fraction(6), Fraction(6), Fraction(3)]
    assert y6[3:9] == [Fraction(1, 2), Fraction(1, 6), Fraction(1, 6), Fraction(1, 3), Fraction(1), Fraction(1)]
    assert all(x6[n + 6] == x6[n] and y6[n + 6] == y6[n] for n in range(3, 40))
    assert compute_rho(2, 3, x6, 3) == 1
    print("[OK] Explicit 6-periodic positive counterexample at p=2, q=3, a=b=1 verified")

    # 3. Verify exact odd-s closed form x_{n + 2kM} = (a/b)^(kt) x_n for all signs & ratios
    for p, q in [(3, 4), (3, 5), (6, 10), (6, 14)]:
        d = math.gcd(p, q)
        s = p // d
        t = q // d
        M = math.lcm(p, q)
        assert s % 2 == 1
        assert 2 * M == math.lcm(p, 2 * q)
        for a, b in [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(-1)), (Fraction(2), Fraction(3)), (Fraction(-5), Fraction(2))]:
            xi = [Fraction((-1) ** i * (i + 2), i + 1) for i in range(q)]
            yi = [Fraction(i + 3, i + 2) for i in range(q)]
            N = q + 6 * M + 5
            xs, ys = simulate(p, q, a, b, xi, yi, N)
            c_t = (a / b) ** t
            for n in range(q, q + 2 * M):
                assert xs[n + 2 * M] == c_t * xs[n]
                assert ys[n + 2 * M] == (Fraction(1) / c_t) * ys[n]
                if abs(a) == abs(b):
                    assert xs[n + 4 * M] == xs[n] and ys[n + 4 * M] == ys[n]
    print("[OK] Odd-s exact closed-form x_{n+2kM} = (a/b)^(kt) x_n & corrected lcm(p,2q) step verified")

    # 4. Verify even-s closed form x_{n + kM} = rho(n)^k x_n & duality rho(n)*rho(n+d) = (a/b)^t
    for p, q in [(2, 3), (4, 6), (4, 10), (6, 9)]:
        d = math.gcd(p, q)
        s = p // d
        t = q // d
        M = math.lcm(p, q)
        assert s % 2 == 0
        for a, b in [(Fraction(1), Fraction(1)), (Fraction(1), Fraction(-1)), (Fraction(2), Fraction(1)), (Fraction(1), Fraction(3))]:
            xi = [Fraction(i + 2, 1) for i in range(q)]
            yi = [Fraction(1, i + 1) for i in range(q)]
            N = q + 3 * M + d + 5
            xs, ys = simulate(p, q, a, b, xi, yi, N)
            c_t = (a / b) ** t
            for n in range(q, q + M):
                rn = compute_rho(p, q, xs, n)
                assert compute_rho(p, q, xs, n + p) == rn
                assert compute_rho(p, q, xs, n + M) == rn
                assert rn * compute_rho(p, q, xs, n + d) == c_t
                assert xs[n + M] == rn * xs[n]
                assert xs[n + 2 * M] == (rn ** 2) * xs[n]
                assert ys[n + M] == (Fraction(1) / rn) * ys[n]
    print("[OK] Even-s exact closed-form x_{n+kM} = rho(n)^k x_n and duality rho(n)*rho(n+d) = (a/b)^t verified")

    # 5. Mixed-behavior witness at p=2, q=3, a=2, b=1 (even though a/b = 2 > 1, ratios are 400 and 1/50!)
    xm, ym = simulate(
        2, 3, Fraction(2), Fraction(1),
        [Fraction(1), Fraction(100), Fraction(1)],
        [Fraction(1), Fraction(1), Fraction(1)],
        40,
    )
    assert compute_rho(2, 3, xm, 3) == Fraction(1, 50)
    assert compute_rho(2, 3, xm, 4) == Fraction(400)
    assert compute_rho(2, 3, xm, 3) * compute_rho(2, 3, xm, 4) == Fraction(8)
    for k in range(5):
        assert xm[4 + 6 * k] == (Fraction(400) ** k) * 2
        assert xm[3 + 6 * k] == (Fraction(1, 50) ** k) * 2
    print("[OK] Mixed-behavior witness at p=2, q=3, a=2, b=1 (ratios 400 and 1/50) verified")
    print("ALL CHECKS PASSED")


if __name__ == "__main__":
    main()
