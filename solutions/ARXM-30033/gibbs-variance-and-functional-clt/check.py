"""Exact small-state covariance and stationary excursion checks."""
from fractions import Fraction as F
from itertools import product

states = list(product((-1, 1), repeat=2))


def apply(matrix, h):
    return [sum(a*b for a, b in zip(row, h)) for row in matrix]


def tent(s, length):
    return max(0, length-abs(s-length))


covariances = budgets = tents = 0
for r in (F(1, 5), F(1, 3), F(1, 2), F(2, 3), F(4, 5)):
    pi = [(1+r*x*y)/4 for x, y in states]
    def inner(h, g):
        return sum(p*a*b for p, a, b in zip(pi, h, g))

    for lazy_a, lazy_b in [(0, 0), (F(1, 3), F(1, 4)), (F(2, 5), 0)]:
        def update(which, lazy):
            return [[lazy*(s == t)+(1-lazy)*(s[which] == t[which])*2*pi[j]
                     for j, t in enumerate(states)] for s in states]
        a, b = update(0, lazy_a), update(1, lazy_b)
        for coeff in [-(1+r*r)/(2*r), -2, -1, 0, 1]:
            h = [y+coeff*x for x, y in states]
            g, negative = h, 0
            limit = min(inner(h, h)-inner(h, apply(f, h)) for f in (a, b))/4
            for k in range(1, 17):
                g = apply(a, apply(b, g))
                gamma = inner(h, g)
                negative += max(0, -gamma)
                assert negative <= limit
                budgets += 1
                if not lazy_a and not lazy_b and coeff == -(1+r*r)/(2*r):
                    assert gamma == -(1-r*r)**2*r**(2*k-2)/4
                    assert negative == limit*(1-r**(2*k))
                    covariances += 1

for length in range(1, 15):
    for n in range(1, 2*length+5):
        endpoint = sum((tent(s+n,length)-tent(s,length))**2
                       for s in range(-n, 2*length+1))
        increments = [tent(i+1,length)-tent(i,length) for i in range(2*length)]
        autocov = sum(x*x for x in increments)*n
        for lag in range(1, min(n,len(increments))):
            autocov += 2*(n-lag)*sum(x*y for x,y in zip(increments,increments[lag:]))
        assert endpoint == autocov
        kernel = F(endpoint, n*length**2)
        assert kernel <= 12*min(F(length,n), F(n,length))
        if length == n:
            assert kernel >= F(1,8)
        tents += 1

print(f'{covariances} sharp Gibbs covariances, {budgets} budget comparisons, {tents} stationary pulse identities')
