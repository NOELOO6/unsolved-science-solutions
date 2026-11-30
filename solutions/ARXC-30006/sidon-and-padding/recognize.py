"""Recognize binary Golomb arrays by their reciprocal slope and a polynomial gcd."""
from itertools import permutations
from math import gcd


def remainder(a, b):
    while a.bit_length() >= b.bit_length():
        a ^= b << (a.bit_length()-b.bit_length())
    return a


def poly_gcd(a, b):
    while b:
        a, b = b, remainder(a, b)
    return a


def quotient(a, b):
    result = 0
    while a.bit_length() >= b.bit_length():
        k = a.bit_length()-b.bit_length()
        a ^= b << k
        result ^= 1 << k
    assert a == 0
    return result


def recognize(f):
    m = len(f)+1
    if m < 3 or (m+1) & m or set(f) != set(range(1, m)):
        return 0
    k = (f[0]-f[-1]) % m
    if gcd(k, m) != 1:
        return 0
    # Binary cyclotomic polynomial of order m, obtained by removing all
    # smaller-order roots; X^m-1 has simple roots because m is odd.
    poly = (1 << m) ^ 1
    for j in range(1, m):
        if m % j == 0:
            poly = quotient(poly, poly_gcd(poly, (1 << j) ^ 1))
    for i, y in enumerate(f, 1):
        poly = poly_gcd(poly, 1 ^ (1 << (k*i % m)) ^ (1 << y))
        if poly == 1:
            return 0
    return poly


def families(modulus):
    q = 1 << (modulus.bit_length()-1)
    def times(a, b):
        out = 0
        while b:
            if b & 1:
                out ^= a
            b >>= 1
            a <<= 1
            if a & q:
                a ^= modulus
        return out
    primitive = []
    for g in range(2, q):
        s = [1]
        for _ in range(q-2):
            s.append(times(s[-1], g))
        if len(set(s)) == q-1:
            primitive.append(s)
    return {tuple(b.index(1 ^ x) for x in a[1:]) for a in primitive for b in primitive}


if __name__ == '__main__':
    for modulus in (0b111, 0b1011, 0b10011, 0b100101):
        q = 1 << (modulus.bit_length()-1)
        expected = families(modulus)
        assert expected
        for f in expected:
            certificate = recognize(f)
            assert certificate.bit_length()-1 == q.bit_length()-1
            k = (f[0]-f[-1]) % (q-1)
            assert all((f[i-1]-f[q-2-i]-k*i) % (q-1) == 0 for i in range(1,q-1))
        if q <= 8:
            accepted = {f for f in permutations(range(1, q-1)) if recognize(f)}
            assert accepted == expected
        print(f"GF({q}): {len(expected)} distinct arrays, recovered primitive polynomial for each")
