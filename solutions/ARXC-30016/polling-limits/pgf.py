"""Certified joint polling-epoch PGF intervals for a nondegenerate exponential G/1-L model."""
from fractions import Fraction as F


def indices(limit):
    return [(a, total - a) for total in range(limit) for a in range(total + 1)]


def product(left, right, limit):
    out = {}
    for (a, b), x in left.items():
        for (c, d), y in right.items():
            if a+b+c+d < limit:
                key = a+c, b+d
                out[key] = out.get(key, 0) + x*y
    return out


L1, L2 = F(1, 100), F(3, 200)
B1, B2, S1, S2 = F(1), F(2), F(1, 2), F(1, 4)
ONE = {(0, 0): F(1)}
Z = {(1, 0): F(1)}


def transform(mean, first, limit):
    """Coefficients of 1/[1+mean(lambda1(1-first)+lambda2(1-r))]."""
    shifts = {key: value*mean*L1 for key, value in first.items()}
    shifts[0, 1] = shifts.get((0, 1), 0) + mean*L2
    constant = 1 + mean*(L1+L2) - shifts.pop((0, 0), 0)
    out = {(0, 0): 1/constant}
    for a, b in indices(limit)[1:]:
        out[a, b] = sum((weight*out[a-u, b-v] for (u, v), weight in shifts.items()
                         if u <= a and v <= b), F(0))/constant
    return out


def scalar(mean, z, r):
    denominator = 1 + mean*(L1*(1-z)+L2*(1-r))
    assert denominator > 0
    return 1 / denominator


def certify(level=10, visits=17, digits=24):
    h = transform(B1, Z, level)
    zero = product(transform(S1, Z, level), transform(S2, h, level), level)
    busy = product(zero, transform(B2, h, level), level)
    powers = [ONE]
    for _ in range(level-1):
        powers.append(product(powers[-1], h, level))

    states = indices(level)
    positions = {state: j for j, state in enumerate(states)}
    scale = 10**digits
    kernel = []
    for k, m in states:
        base = busy if m else zero
        coefficients = product(powers[k], base, level - max(m-1, 0))
        row = []
        for (a, b), value in coefficients.items():
            child = a, b + max(m-1, 0)
            if child != (0, 0):
                weight = value.numerator * scale // value.denominator
                if weight:
                    row.append((positions[child], weight))
        kernel.append(row)

    # Upper certificate for all omitted space and time, independent of truncation.
    t = F(8)
    h_t = scalar(B1, t, t)
    a0 = scalar(S1, t, t) * scalar(S2, h_t, t)
    ap = a0 * scalar(B2, h_t, t)
    q = max(ap/t, a0*h_t/t)
    assert h_t < t and q < 1
    occupation = a0/(1-q)
    error = (occupation*q**(visits-1) + visits*occupation/t**level
             + F(visits*(visits+1)*len(states), scale))

    totals = [0]*len(states)
    current = [scale] + [0]*(len(states)-1)
    for _ in range(visits):
        totals = [a+b for a, b in zip(totals, current)]
        outgoing = [0]*len(states)
        for mass, row in zip(current, kernel):
            for j, weight in row:
                outgoing[j] += mass*weight
        current = [v//scale for v in outgoing]

    mass = F(sum(totals), scale)
    def interval(z, r):
        reward = sum(F(count, scale)*z**k*r**m for count, (k,m) in zip(totals,states))
        return reward/(mass+error), min(F(1), (reward+error)/mass)

    empty_level = 1 - L2*(S1+S2)/(1-L1*B1-L2*B2)
    lo, hi = interval(F(1), F(0))
    assert lo <= empty_level <= hi
    print(f'Stationary Q2-empty probability {empty_level} lies in its verified interval.')
    print(f'Geometric factor {q}; {len(states)} states; {visits} occupation terms.')
    lo, hi = interval(F(1,2), F(1,3))
    denominator = 10**9
    lower = lo.numerator*denominator//lo.denominator
    upper = -((-hi.numerator*denominator)//hi.denominator)
    assert upper-lower < 200
    print(f'{lower}/{denominator} <= F2(1/2,1/3) <= {upper}/{denominator}')


if __name__ == '__main__':
    certify()
