"""Small exact checks for the finite arithmetic steps in the two proofs."""
from fractions import Fraction
from itertools import combinations
from math import comb, gcd, isqrt, prod


def divisor_sieve(limit):
    divisors = [0] * (limit + 1)
    for divisor in range(1, limit + 1):
        for multiple in range(divisor, limit + 1, divisor):
            divisors[multiple] += 1
    return divisors


def split(number):
    remaining, squarefree, powerful, distinct = number, 1, 1, 0
    p = 2
    while p * p <= remaining:
        power = 1
        while remaining % p == 0:
            power *= p
            remaining //= p
        if power == p:
            squarefree *= p
            distinct += 1
        elif power > 1:
            powerful *= power
        p += 1
    if remaining > 1:
        squarefree *= remaining
        distinct += 1
    return squarefree, powerful, distinct


def check_barriers(limit):
    tau = divisor_sieve(limit)
    prefix = 0
    checks = 0
    for n in range(1, limit + 1):
        squarefree, powerful, distinct = split(n)
        assert squarefree * powerful == n and gcd(squarefree, powerful) == 1
        assert tau[n] == tau[powerful] * 2**distinct
        if n >= 2:
            prefix = max(prefix, n - 1 + tau[n-1])
            if n <= 500 or n % 127 == 0:
                assert prefix == max(m + tau[m] for m in range(1, n))
            # 2*ceil(sqrt(n)) is an integer upper bound for any prior tau.
            cutoff = 2 * (isqrt(n) + 1)
            for barrier in (0, 1, 2, 5, 15, 30):
                j0 = 5
                first = any(tau[n-j] > barrier+j for j in range(1, min(n, j0+1)))
                tail = any(tau[n-j] > barrier+j for j in range(j0+1, min(n, cutoff+1)))
                assert (prefix > n+barrier) == (first or tail)
                checks += 1
    return checks


def check_sieve(width, primes, t):
    modulus = prod(primes)
    hits = [tuple(any((n-j) % p == 0 for j in range(1, width+1))
                  for p in primes) for n in range(modulus)]
    for k in range(len(primes)+1):
        for subset in combinations(range(len(primes)), k):
            denominator = prod(primes[i] for i in subset)
            joint = sum(all(hit[i] for i in subset) for hit in hits)
            assert joint * denominator == width**k * modulus
    exact = sum((1-t)**sum(hit) for hit in hits) / modulus
    assert exact == prod(1-t*Fraction(width, p) for p in primes)
    for hit in hits:
        count = sum(hit)
        for depth in range(0, len(primes)+1, 2):
            upper = sum((-t)**k * comb(count, k) for k in range(min(depth, count)+1))
            assert (1-t)**count <= upper


if __name__ == "__main__":
    total = check_barriers(8000)
    for width in (2, 3):
        check_sieve(width, (5, 7, 11), Fraction(2, 5))
    print(f"{total} finite witness tests; 8000 factorizations; two complete CRT periods passed")
