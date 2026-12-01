"""Independent exact Sturm root counts, coefficient checks and limiting-root brackets."""
from fractions import Fraction as F
from math import gcd, lcm, prod


def trim(p):
    while p and not p[-1]:
        p.pop()
    return p


def primitive(p):
    if not p:
        return []
    denominator = lcm(*(F(v).denominator for v in p))
    integers = [int(x * denominator) for x in p]
    content = gcd(*integers)
    return [v // content for v in integers]


def sturm(p):
    sequence = [primitive(p)]
    derivative = [i * c for i, c in enumerate(sequence[0]) if i]
    if derivative:
        sequence.append(primitive(derivative))
    while len(sequence[-1]) > 1:
        remainder, divisor = sequence[-2][:], sequence[-1]
        while len(remainder) >= len(divisor):
            multiplier = F(remainder[-1], divisor[-1])
            offset = len(remainder) - len(divisor)
            for i, coefficient in enumerate(divisor):
                remainder[i + offset] -= multiplier * coefficient
            trim(remainder)
        if not remainder:
            break
        sequence.append(primitive([-v for v in remainder]))
    return sequence


def evaluate(p, x):
    value = 0
    for a in reversed(p):
        value = value * x + a
    return value


def changes(sequence, point):
    values = [p[-1] * (-1)**(len(p)-1) if point is None else evaluate(p, point) for p in sequence]
    signs = [v > 0 for v in values if v]
    return sum(a != b for a, b in zip(signs, signs[1:]))


def polys(a, max_n):
    p, q = [F(1)], [a*a]
    yield p
    yield trim(q)
    for n in range(max_n-1):
        factor = 2*n*n+3*n*(a+1)+a*a+3*a+1
        following = [F(0)]*max(len(q), len(p)+1)
        for k, v in enumerate(q):
            following[k] += factor*v
        for k, v in enumerate(p):
            following[k] -= (n+1)*(n+a)**3*v
            following[k+1] += (n+1)*v
        p, q = q, trim(following)
        yield q


def main():
    cases = 0
    for a in map(F, ['-91/3','-13/2','-4','-3/2','-1','-1/4','0','1/8','1','7/2','9']):
        for n, p in enumerate(polys(a, 21)):
            if not p:
                assert n == 1 and a == 0
                continue
            k = n//2
            even = prod(range(1,2*k,2))
            leading = even if n%2 == 0 else even*(2*k+1)*((a+k)**2+F(k*(3*k+2),5))
            assert len(p) == k+1 and p[-1] == leading
            assert p[0] == prod(a+i for i in range(n))**2
            nonzero = p[:]
            while not nonzero[0]:
                nonzero.pop(0)
            seq = sturm(nonzero)
            assert changes(seq, None)-changes(seq, 0) == len(nonzero)-1
            cases += 1
    brackets = 0
    for a in map(F, ['1','2','3/2']):
        # Horner evaluation by the original recurrence permits large n at constant space.
        for j in [0,1,2]:
            boundary = -(a+j)**3
            # A wide, disjoint interval around the known limiting location.
            width = (a+j)**2 * F(2,5)
            signs = []
            for x in [boundary-width,boundary+width]:
                prev, cur = F(1), a*a
                for n in range(510):
                    q = 2*n*n+3*n*(a+1)+a*a+3*a+1
                    prev,cur = cur,q*cur+(n+1)*(x-(n+a)**3)*prev
                signs.append(cur>0)
            if signs[0] != signs[1]:
                brackets += 1
    assert brackets == 9
    print(f'{cases} exact polynomial Sturm/leading/constant checks and {brackets} limiting-root brackets passed')


if __name__ == '__main__':
    main()
