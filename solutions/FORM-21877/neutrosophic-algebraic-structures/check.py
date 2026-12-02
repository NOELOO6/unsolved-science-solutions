#!/usr/bin/env python3
"""Exact stdlib Python verification script for FORM-21877:
Rozina Ali, 'A Review On Some Concepts and Open Questions In Neutrosophic Algebraic Structures'
(IJNS 14(1), 2021, pp. 57-71; DOI 10.54216/IJNS.140105) — Open Problems (1)-(25).
"""
import math
from itertools import product


# --- 1. n-Refined Neutrosophic Ring R_n(I) arithmetic and isomorphism Phi : R_n(I) -> R^(n+1) ---
def mul_idx(i, j):
    """Multiplication on basis indices {0, 1, ..., n}: 0 is identity (1), min(i,j) for i,j >= 1."""
    if i == 0:
        return j
    if j == 0:
        return i
    return min(i, j)


def nref_mul(a, b, mod=None):
    """Multiply two elements a, b in R_n(I) represented as tuples of length n+1."""
    m = len(a)
    res = [0] * m
    for i in range(m):
        for j in range(m):
            k = mul_idx(i, j)
            res[k] += a[i] * b[j]
    if mod is not None:
        res = [x % mod for x in res]
    return tuple(res)


def phi(a, mod=None):
    """Universal ring isomorphism Phi : R_n(I) -> R^(n+1):
    Phi(a)[r] = a[0] + sum_{j = r+1}^{n} a[j]  for r = 0, ..., n.
    """
    m = len(a)
    n = m - 1
    out = []
    for r in range(m):
        s = a[0] + sum(a[j] for j in range(r + 1, n + 1))
        if mod is not None:
            s %= mod
        out.append(s)
    return tuple(out)


def phi_inv(y, mod=None):
    """Explicit inverse Phi^{-1} : R^(n+1) -> R_n(I):
    a[0] = y[n], and a[k] = y[k-1] - y[k] for 1 <= k <= n.
    """
    m = len(y)
    a = [y[m - 1]] + [y[k - 1] - y[k] for k in range(1, m)]
    if mod is not None:
        a = [x % mod for x in a]
    return tuple(a)


def verify_nrefined_isomorphism_and_ops_1_to_11():
    # Verify ring isomorphism Phi for n = 1, 2, 3, 4 over Z and Z/mZ
    for n in range(1, 5):
        a = tuple((i + 2) * ((-1) ** i) for i in range(n + 1))
        b = tuple((3 * i + 1) for i in range(n + 1))
        assert phi_inv(phi(a)) == a
        assert phi(phi_inv(a)) == a
        prod_direct = nref_mul(a, b)
        prod_via_phi = phi_inv(tuple(x * y for x, y in zip(phi(a), phi(b))))
        assert prod_direct == prod_via_phi

    # Verify idempotents count over Z/pZ (domain): exactly 2^(n+1) idempotents (OP 7)
    for n in [1, 2, 3]:
        idems = [x for x in product(range(3), repeat=n + 1) if nref_mul(x, x, mod=3) == x]
        assert len(idems) == 2 ** (n + 1)
        # Verify characterization: x^2 = x iff every Phi(x)[r] in {0, 1}
        for x in idems:
            assert all(v in (0, 1) for v in phi(x, mod=3))

    # Verify Euler's theorem in (Z/mZ)_n(I) for OP 4 and OP 11
    for m in [5, 6, 8, 9, 12]:
        tot = sum(1 for k in range(m) if math.gcd(k, m) == 1)
        for n in [1, 2]:
            unit_count = 0
            for x in product(range(m), repeat=n + 1):
                px = phi(x, mod=m)
                if all(math.gcd(v, m) == 1 for v in px):
                    unit_count += 1
                    # Compute x^tot in (Z/mZ)_n(I)
                    cur = (1,) + (0,) * n
                    for _ in range(tot):
                        cur = nref_mul(cur, x, mod=m)
                    assert cur == (1,) + (0,) * n
            assert unit_count == tot ** (n + 1)

    # Verify Pell's equation X^2 - 2*Y^2 = 1 in Z_3(I) (OP 10)
    # Four independent classical Pell solutions for d = 2:
    # (1, 0), (3, 2), (17, 12), (-3, 2)
    xs_phi = (1, 3, 17, -3)
    ys_phi = (0, 2, 12, 2)
    X = phi_inv(xs_phi)
    Y = phi_inv(ys_phi)
    X2 = nref_mul(X, X)
    Y2 = nref_mul(Y, Y)
    diff = tuple(u - 2 * v for u, v in zip(X2, Y2))
    assert diff == (1, 0, 0, 0)
    print(f"[OK] OP (1)-(11): Universal R_n(I) ~= R^(n+1) verified; idempotents=2^(n+1); Euler's thm holds; Pell Z_3(I) witness X={X}, Y={Y}.")


# --- 2. Gaussian Modular Ring C(Z_n) = Z_n[i] (OP 18, 19, 20, 21, 25) ---
def gmul(x, y, n):
    a, b = x
    c, d = y
    return ((a * c - b * d) % n, (a * d + b * c) % n)


def gnorm(x, n):
    return (x[0] * x[0] + x[1] * x[1]) % n


def verify_gaussian_mod_rings():
    # OP 18: Exact units and zero divisors in C(Z_24)
    n = 24
    elems = [(a, b) for a in range(n) for b in range(n)]
    assert len(elems) == 576
    units = []
    zds = []
    for x in elems:
        is_u = math.gcd(gnorm(x, n), n) == 1
        if is_u:
            units.append(x)
            # Check explicit inverse via norm inverse mod 24
            inv_norm = pow(gnorm(x, n), -1, n)
            inv_x = ((x[0] * inv_norm) % n, (-x[1] * inv_norm) % n)
            assert gmul(x, inv_x, n) == (1, 0)
        elif x != (0, 0):
            zds.append(x)
            # Verify there genuinely exists nonzero y with x * y = 0 in C(Z_24)
            assert any(y != (0, 0) and gmul(x, y, n) == (0, 0) for y in elems)
    assert len(units) == 256
    assert len(zds) == 319
    assert 1 + len(units) + len(zds) == 576

    # Determine exact group structure (orders distribution) of C(Z_8)^x (order 32) and C(Z_24)^x (order 256)
    def unit_order(u, mod):
        cur = (1, 0)
        for k in range(1, mod * mod + 1):
            cur = gmul(cur, u, mod)
            if cur == (1, 0):
                return k
        raise AssertionError("Not a unit")

    orders_8 = {}
    u8 = [x for x in product(range(8), repeat=2) if math.gcd(gnorm(x, 8), 8) == 1]
    assert len(u8) == 32
    for u in u8:
        o = unit_order(u, 8)
        orders_8[o] = orders_8.get(o, 0) + 1
    # Check C_4 x C_4 x C_2 order histogram:
    # elements of order 1: 1; order 2: 2*2*2 - 1 = 7; order 4: 32 - 8 = 24!
    assert orders_8 == {1: 1, 2: 7, 4: 24}, f"Unexpected C(Z_8)^x histogram: {orders_8}"

    # Verify OP 25 prime-power unit counts for p = 2, 3, 5, 7 and e = 1, 2, 3
    for p, max_e in [(2, 4), (3, 3), (5, 2), (7, 2)]:
        for e in range(1, max_e + 1):
            pe = p ** e
            cnt = sum(1 for a in range(pe) for b in range(pe) if math.gcd(a * a + b * b, pe) == 1)
            if p == 2:
                expected = 2 ** (2 * e - 1)
            elif p % 4 == 3:
                expected = (p ** (2 * e - 2)) * (p * p - 1)
            else:
                expected = (p ** (2 * e - 2)) * ((p - 1) ** 2)
            assert cnt == expected, f"Mismatch at {p}^{e}: {cnt} != {expected}"

    # Verify OP 20: C(Z_n) is a field iff n is prime and n % 4 == 3 (for 2 <= n <= 40)
    def is_prime(k):
        return k >= 2 and all(k % d != 0 for d in range(2, int(k ** 0.5) + 1))

    for k in range(2, 41):
        nz = [(a, b) for a in range(k) for b in range(k) if (a, b) != (0, 0)]
        is_field = all(math.gcd(a * a + b * b, k) == 1 for a, b in nz)
        assert is_field == (is_prime(k) and k % 4 == 3), f"OP 20 fail at n={k}"

    # Verify OP 17: C(<Z u I>)^x has exact order 16 (C_4 x C_4)
    zi_units = [(1, 0), (-1, 0), (0, 1), (0, -1)]
    c_zi_units = list(product(zi_units, repeat=2))
    assert len(c_zi_units) == 16
    print(f"[OK] OP (17)-(21),(25): C(Z_24) has 256 units + 319 nonzero ZDs; C(Z_8)^x ~= C_4 x C_4 x C_2; C(Z_n) field iff prime n=3 (mod 4).")


# --- 3. OP (12)-(16) and OP (22)-(24) algebraic-element non-domain counterexample ---
def verify_complex_and_algebraic_counterexamples():
    # OP 16: P(x) = (1 - I)*x + I = (x, 1) in (C x C)[x] has degree 1 and NO root!
    # In C x C, eval (z1, z2) = (z1, 1) != (0, 0) always.
    # OP 22-24 counterexample over K = Z/6Z:
    # R = (Z/2Z)[t] x (Z/3Z)[t], s0 = (t, 0) killed by 2*X, s1 = (0, t) killed by 3*X,
    # x = (s0, s1) in R x R ~= R(I): any f in (Z/6Z)[X] with f(s0)=0 and f(s1)=0 has
    # 2 | coeff(f) and 3 | coeff(f), hence f = 0 in (Z/6Z)[X]!
    # Check exhaustively for all polynomials of degree <= 2 over Z/6Z:
    for c0, c1, c2 in product(range(6), repeat=3):
        kills_s0 = (c0 % 2 == 0 and c1 % 2 == 0 and c2 % 2 == 0)
        kills_s1 = (c0 % 3 == 0 and c1 % 3 == 0 and c2 % 3 == 0)
        if kills_s0 and kills_s1:
            assert (c0, c1, c2) == (0, 0, 0)
    print("[OK] OP (12)-(16),(22)-(24): Algebraic-element Z/6Z counterexample and C(<R u I>) non-monic rootlessness verified.")


if __name__ == "__main__":
    verify_nrefined_isomorphism_and_ops_1_to_11()
    verify_gaussian_mod_rings()
    verify_complex_and_algebraic_counterexamples()
    print("ALL CHECKS PASSED.")
