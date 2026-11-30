"""Small independent oracle using legal rook moves and direct factorial moments."""
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, factorial
from verify import transfer


@cache
def board(target):
    if not any(target):
        return 1
    return sum(board(target[:i] + (x,) + target[i+1:])
               for i, extent in enumerate(target) for x in range(extent))


def explicit_state(d, n):
    # Coefficients of u=p_n and q=p_(n+1)-p_n by their binomial definitions.
    u = {k: Fraction(comb(n-1, k-1), factorial(k)) for k in range(1, n+1)}
    q = {k: Fraction(comb(n-1, k-2), factorial(k)) for k in range(2, n+2)}
    row = []
    for j in range(d):
        polynomial = {0: Fraction(1)}
        for factor in [u]*(d-j) + [q]*j:
            out = {}
            for i, k in product(polynomial, factor):
                out[i+k] = out.get(i+k, 0) + polynomial[i]*factor[k]
            polynomial = out
        row.append(sum(factorial(k)*v for k, v in polynomial.items()))
    assert row[0] == board((n,)*d)
    return row


if __name__ == '__main__':
    for dim in range(2, 6):
        for size in range(1, 4):
            inp = explicit_state(dim, size)
            expected = explicit_state(dim, size+1)
            matrix, den = transfer(dim, size)
            assert [sum(v*w for v, w in zip(row, inp)) for row in matrix] == [den*y for y in expected]
    print('All 12 transfer matrices agree with direct moments and legal rook moves.')
