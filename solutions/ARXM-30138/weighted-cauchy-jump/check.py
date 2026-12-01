"""Exact Fourier-moment tests for the monomial Clark functions, with no numerical FFT."""
from fractions import Fraction as F


def moment(index, k, r):
    return r ** (abs(index) // k) if index % k == 0 else F(0)


def inner(poly, other, k, r):
    return sum(a * b * moment(n - t, k, r)
               for n, a in poly.items() for t, b in other.items())


def output_coefficient(poly, index, k, r):
    return sum(a * moment(index - degree, k, r) for degree, a in poly.items())


def run():
    trace_checks = gram_checks = 0
    for slope in [F(1, 7), F(1, 4), F(1, 2), F(2, 3)]:
        r = (1 - slope**2) / (1 + slope**2)
        d = 2 * slope / (1 + slope**2)
        assert r*r + d*d == 1
        for k in range(1, 6):
            vectors = [{-n: 1/d, k-n: -r/d} for n in range(1, 9)]
            for n, f in enumerate(vectors, 1):
                for t, g in enumerate(vectors, 1):
                    assert inner(f, g, k, r) == (n == t)
                    gram_checks += 1
                for j in range(-20, 15):
                    # R_+ drops negative frequencies; R_- negates them.
                    value = output_coefficient(f, j, k, r)
                    expected = d*r**((-n-j)//k) if j <= -n and (n+j) % k == 0 else 0
                    assert value == expected
                    if j >= 0:
                        assert value == 0
                    else:
                        # Product of C_- f = d/r z^(k-n) with exterior denominator.
                        shifted = j - (k-n)
                        denominator_coefficient = -moment(shifted, k, r) if shifted < 0 else 0
                        assert -value == d/r * denominator_coefficient
                    trace_checks += 1
    print(f'{trace_checks} boundary Fourier coefficients and {gram_checks} orthonormality identities passed')


if __name__ == '__main__':
    run()
