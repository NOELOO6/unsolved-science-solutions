"""Exact rational checks of kernel slices, competitors and the predictive volume bound."""
from fractions import Fraction as F
from math import comb, factorial
from itertools import product


def slice_checks():
    cases = 0
    for s, k, c in [(1, 1, 0), (1, 1, F(3,5)), (1, 1, F(-2,3)),
                    (1, F(1,4), F(1,2)), (F(1,2), F(1,2), F(-1,2))]:
        det = s*k-c*c
        for budget, u, v in product([F(1,4), F(1,2), F(1), F(3,2)],
                                     [F(i,8) for i in range(9)], [F(i,12) for i in range(13)]):
            left = s*(k*u*u-2*c*u*v+s*v*v-budget*det)
            right = (s*v-c*u)**2-(s*budget-u*u)*det
            assert left == right
            if det == 0:
                assert (right <= 0) == (s*v == c*u)
            cases += 1
    assert F(1,2)**2 + F(1,2)**2 == F(1,2)
    assert F(1,2)**2 + F(1,4)**2 < F(1,2)
    for i in range(101):
        v = F(i,100)
        assert (v >= F(3,5)*(F(1,2)+v)) == (v >= F(3,4))
    return cases


def simplex_checks():
    # On a d-simplex take observations with distinct barycentric success factors.
    # The normalized Dirichlet moment is exact, as is the maximizing type vector.
    count = 0
    for dim in [1,2,3]:
        for successes in product(range(4), repeat=dim+1):
            t = sum(successes)
            if not t:
                continue
            likelihood = F(1)
            mixture = F(factorial(dim),factorial(t+dim))
            for k in successes:
                likelihood *= F(k,t)**k
                mixture *= factorial(k)
            assert likelihood <= comb(t+dim,dim)*mixture
            if max(successes) == t:
                assert likelihood == comb(t+dim,dim)*mixture
            count += 1
    return count


def endpoint_tests():
    cases = 0
    for n in range(1,61):
        for k in range(n+1):
            evidence = F(1, (n+1)*comb(n,k))
            maximum = F(k,n)**k * F(n-k,n)**(n-k)
            assert evidence <= maximum <= (n+1)*evidence
            cases += 1
    return cases


if __name__ == '__main__':
    print(f'{slice_checks()} Gram completions, 101 structured challengers, '
          f'{simplex_checks()} simplex likelihood integrals and {endpoint_tests()} Bernoulli streams passed')
