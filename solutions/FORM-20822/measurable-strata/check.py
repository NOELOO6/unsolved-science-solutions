"""Exact integration of the two-cell witness, and independent Bernoulli checks."""
from fractions import Fraction as F
from itertools import product

ZERO = F(0)
ONE = F(1)
HALF = F(1, 2)
E = F(1, 64)
REMOVE = (ZERO, E, ONE - 2*E, ONE - E)
ADD = (HALF, HALF + E, HALF, HALF + E)
WEIGHTS = [F(n, 288) for n in (19, 75, 50, 50, 75, 19)]


def box_cdf(x, y, box):
    a, b, c, d = box
    return max(ZERO, min(b, x) - a) * max(ZERO, min(d, y) - c)


def costs(x, y):
    vol = x*y
    old = vol - max(ZERO, x+y-1)**2/2
    new = old - box_cdf(x, y, REMOVE) + box_cdf(x, y, ADD)
    return tuple(vol/2 - v*v - (vol-v)**2 for v in (old, new))


def clip(vertices, side):
    """Split at x+y=1 so that the CDF is polynomial on each polygon."""
    out = []
    for a, b in zip(vertices, vertices[1:] + vertices[:1]):
        sa, sb = side*(sum(a)-1), side*(sum(b)-1)
        if sa >= 0:
            out.append(a)
        if sa*sb < 0:
            u = sa/(sa-sb)
            out.append(tuple(a[j] + u*(b[j]-a[j]) for j in (0, 1)))
    return out


def integrate_triangle(a, b, c):
    cross = abs((b[0]-a[0])*(c[1]-a[1]) - (b[1]-a[1])*(c[0]-a[0]))
    values = [ZERO, ZERO]
    for i, wi in enumerate(WEIGHTS):
        u = F(i, 5)
        for j, wj in enumerate(WEIGHTS):
            v = F(j, 5)
            p = tuple(a[k] + u*(b[k]-a[k]) + (1-u)*v*(c[k]-a[k])
                      for k in (0, 1))
            for k, f in enumerate(costs(*p)):
                values[k] += cross*(1-u)*wi*wj*f
    return values


def witness():
    xs = sorted({ZERO, ONE, REMOVE[0], REMOVE[1], ADD[0], ADD[1]})
    ys = sorted({ZERO, ONE, REMOVE[2], REMOVE[3], ADD[2], ADD[3]})
    values = [ZERO, ZERO]
    triangles = 0
    for x, X in zip(xs, xs[1:]):
        for y, Y in zip(ys, ys[1:]):
            vertices = [(x,y), (X,y), (X,Y), (x,Y)]
            for side in (-1, 1):
                poly = clip(vertices, side)
                for i in range(1, len(poly)-1):
                    pair = integrate_triangle(poly[0], poly[i], poly[i+1])
                    values = [v+w for v, w in zip(values, pair)]
                    triangles += 1
    old, new = values
    assert old == F(1,20), old
    assert old-new > F(55,33554432), (old, new)
    return old, new, triangles


def expected(ps, p, a):
    total = ZERO
    for bits in product((0, 1), repeat=len(ps)):
        prob = ONE
        for bit, q in zip(bits, ps):
            prob *= q if bit else 1-q
        total += prob * abs(sum(bits)-a)**p
    return total


def losses():
    checks = 0
    for p, k, m, l in product((1,2,3,4), range(1,5), range(1,5), (1,3,7)):
        a, t = F(l,3), F(1,12)
        x, y = F(k,6), F(m,6)
        rest = [F(1,5), F(2,7)]
        base = expected([x,y]+rest,p,a)
        plus = expected([x+t,y-t]+rest,p,a)
        minus = expected([x-t,y+t]+rest,p,a)
        delta = sum((expected(rest,p,a-i)*v for i,v in enumerate((1,-2,1))),ZERO)
        assert 2*base-plus-minus == 2*t*t*delta
        assert delta >= 0 and (p==1 or delta>0)
        checks += 1
    return checks


if __name__ == '__main__':
    for j in range(6):
        assert sum(w*F(i,5)**j for i,w in enumerate(WEIGHTS)) == F(1,j+1)
    old, new, triangles = witness()
    print(f'{triangles} rational triangles: {old} -> {new}, gain {old-new}')
    print(f'{losses()} independent count-distribution curvature checks')
