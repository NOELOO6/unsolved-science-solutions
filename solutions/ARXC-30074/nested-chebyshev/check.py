"""Small exact checks of odd Chebyshev residuals and numerical prefix regressions."""
from fractions import Fraction
from math import ceil, pi, sin, sqrt


def residuals(count):
    # Coefficients in ascending powers of x. Store d*P_d.
    polys = [[1], [3, -4]]
    while len(polys) < count:
        a, b = polys[-2:]
        c = [0] * (len(b) + 1)
        for i, v in enumerate(b):
            c[i] += 2*v
            c[i+1] -= 4*v
        for i, v in enumerate(a):
            c[i] -= v
        polys.append(c)
    return polys


def divides(a, b):
    r = list(map(Fraction, b))
    while len(r) >= len(a):
        top = r[-1] / a[-1]
        offset = len(r) - len(a)
        for j, v in enumerate(a):
            r[offset+j] -= top*v
        while r and not r[-1]:
            r.pop()
    return not r


def steps(d, excluded=0):
    return [1 / sin(j*pi/d)**2 for j in range((d-1)//2, 0, -1)
            if not excluded or j % excluded]


def check():
    polys = residuals(33)
    pairs = 0
    for m, b in enumerate(polys):
        assert b[0] == 2*m+1 and sum(b) == (-1)**m
        for n in range(1, m):
            assert divides(polys[n], b) == ((2*m+1) % (2*n+1) == 0)
            pairs += 1
    grid = sorted({*(j/96 for j in range(97)), *(2.0**(-j) for j in range(1, 21))})
    nested = [1.0]*len(grid)
    t = 0
    d = 1
    for _ in range(4):
        e = 3*d
        block = [1.0]*len(grid)
        for h in steps(e, 3):
            t += 1
            for i, x in enumerate(grid):
                block[i] *= 1-h*x
                nested[i] *= 1-h*x
                assert abs(block[i]) <= 1+1e-10
                assert sqrt(x)*abs(nested[i]) <= 3/(2*t+1)+1e-10
        assert t == (e-1)//2
        assert abs(abs(nested[-1])-1/e) < 1e-10
        d = e
    t2 = 0
    p = [1.0]*len(grid)
    for m in [1, 2, 4, 8, 16, 32]:
        for h in steps(2*m+1):
            t2 += 1
            for i, x in enumerate(grid):
                p[i] *= 1-h*x
                for s in (0.25, 0.5, 1, 1.5, 2):
                    k = ceil(2*s)
                    assert x**s*abs(p[i]) <= (2**(k+1)/(t2+1))**(2*s) + 1e-10
    print(f"{pairs} exact polynomial pairs; {t} nested and {t2} dyadic prefixes on {len(grid)} eigenvalues.")


if __name__ == "__main__":
    check()
