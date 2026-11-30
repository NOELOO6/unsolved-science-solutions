"""Certify near-maximum folding heights, uniformly over field characteristics.

Polynomials are coefficient tuples indexed by increasing degree. The empty
tuple is zero. Only ordinary Euclidean division and integer resultants are used.
"""
from fractions import Fraction
from itertools import product


def trim(coeffs):
    coeffs = list(coeffs)
    while coeffs and coeffs[-1] == 0:
        coeffs.pop()
    return tuple(coeffs)


def subtract(a, b):
    return trim((a[i] if i < len(a) else 0) - (b[i] if i < len(b) else 0)
                for i in range(max(len(a), len(b))))


def multiply(a, b):
    out = [0] * (len(a)+len(b))
    for i, v in enumerate(a):
        for j, w in enumerate(b):
            out[i+j] += v*w
    return trim(out)


def divide(a, b, prime=0):
    assert b
    rem = list(a)
    quotient = [0]*max(0, len(a)-len(b)+1)
    while len(rem) >= len(b):
        offset = len(rem)-len(b)
        coeff = rem[-1]*pow(b[-1], -1, prime) % prime if prime else Fraction(rem[-1], b[-1])
        quotient[offset] = coeff
        for j, z in enumerate(b):
            rem[offset+j] -= coeff*z
            if prime:
                rem[offset+j] %= prime
        rem = list(trim(rem))
    return trim(quotient), tuple(rem)


def monic(a, p):
    if not a:
        return a
    if p:
        return tuple(v*pow(a[-1], -1, p) % p for v in a)
    return tuple(Fraction(v, a[-1]) for v in a)


def polynomial_gcd(a, b, p=0):
    while b:
        a, b = b, divide(a, b, p)[1]
    return monic(a, p)


def strip_small_orders(f, p):
    if not f:
        return f
    while f and f[0] == 0:
        f = f[1:]
    for order in range(1, 8):
        modulus = ((p-1 if p else -1),) + (0,)*(order-1) + (1,)
        while len(f) > 1:
            common = polynomial_gcd(f, modulus, p)
            if len(common) == 1:
                break
            f, remainder = divide(f, common, p)
            assert not remainder
    # The removed characteristic-zero factors are monic integer divisors
    # of X^order-1. Gauss's lemma makes these exact integer divisions.
    assert all(Fraction(v).denominator == 1 for v in f)
    return tuple(map(int, f))


def resultant(f, g):
    if not f or not g:
        return 0
    if len(g) == 1:
        return g[0]**(len(f)-1)
    sign = (-1)**((len(f)-1)*(len(g)-1))
    if len(f) < len(g):
        return sign*resultant(g, f)
    remainder = divide(f, g)[1]
    if not remainder:
        return 0
    return sign*g[-1]**(len(f)-len(remainder))*resultant(g, remainder)


def prime_factors(n):
    n = abs(int(n))
    factors = set()
    d = 2
    while d*d <= n:
        if n % d == 0:
            factors.add(d)
            while n % d == 0:
                n //= d
        d += 1
    if n > 1:
        factors.add(n)
    return factors


def rational_forms(family, k):
    forms = set()
    for a, b, c in product(range(1, k), repeat=3):
        d = k+2-a-b-c
        if d < 1:
            continue
        if family == 'Golomb':
            # X^(a+d) [b]_X [c]_X / ([a]_X [d]_X).
            top = (0,)*(a+d) + multiply((1,)*b, (1,)*c)
            bottom = multiply((1,)*a, (1,)*d)
        else:
            offset = max(a, d)-1
            top = [0]*(offset+max(b, c)+1)
            for power, coeff in [(b, 1), (c, 1), (1-a, -1), (1-d, -1)]:
                top[offset+power] += coeff
            top = trim(top)
            bottom = (0,)*offset + (1,)
        forms.add((top, bottom))
    return forms


def equal_at(first, second):
    a, b = first
    c, d = second
    return subtract(multiply(a, d), multiply(b, c))


def verify(family):
    exceptional = set()
    systems = []
    for first, second, third in product(*(rational_forms(family, k) for k in (3, 4, 5))):
        constraints = (equal_at(first, second), equal_at(first, third))
        systems.append(constraints)
        f, g = (strip_small_orders(h, 0) for h in constraints)
        if len(f) == 1 or len(g) == 1:
            constant = f[0] if len(f) == 1 else g[0]
        else:
            constant = resultant(f, g)
        assert constant != 0 and Fraction(constant).denominator == 1
        exceptional |= prime_factors(constant)
    for p in sorted(exceptional):
        for constraints in systems:
            f, g = (strip_small_orders(trim(v % p for v in h), p) for h in constraints)
            assert len(polynomial_gcd(f, g, p)) == 1
    print(f"{family}: {len(systems)} offset systems, exceptional primes {sorted(exceptional)}, "
          "no simultaneous collision for primitive order above seven")


if __name__ == '__main__':
    verify('Welch transpose')
    verify('Golomb')
