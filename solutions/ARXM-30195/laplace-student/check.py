"""Independent checks for §4.5 Example 3 and the multi-predictor extension."""
from fractions import Fraction as F
from itertools import combinations_with_replacement, product
from math import comb, cos, exp, factorial, pi, sqrt


def fifth_cusp():
    # Multiply exp(-x) by the t5 Bessel polynomial through degree five.
    exponential = [F((-1)**k, factorial(k)) for k in range(6)]
    polynomial = [F(1), F(1), F(1,3)]
    jet = [sum(polynomial[j]*exponential[n-j] for j in range(min(n,2)+1))
           for n in range(6)]
    assert jet == [1, 0, F(-1,6), 0, F(1,24), F(-1,45)]
    # Variance is one, and raw fourth moment is three plus the fourth cumulant.
    fourth = lambda x: 3+3*(1-x)**2+6*x**2
    assert fourth(F(1,6)) == fourth(F(1,2)) == F(21,4)


def numerator(t, students):
    p = F(1)
    for q in students:
        p *= 1+q*t+(q*t)**2/3
    return p


def denominator(t, laplaces):
    p = F(1)
    for u in laplaces:
        p *= 1+u*t*t
    return p


def positive_difference():
    # Test the strictly positive and polynomial-annihilation alternatives exactly.
    count = 0
    for rs, rl in [(1,1),(2,1),(1,2),(2,2)]:
        order = 2*(rs+rl)+1
        for q in combinations_with_replacement([F(0),F(1,3),F(2)], rs):
            for u in combinations_with_replacement([F(0),F(1,2),F(3)], rl):
                for k in [F(1),F(101,100),F(5,3)]:
                    diff = sum((-1)**(order-n)*comb(order,n)*k**n
                               *numerator(n,q)*denominator(n,u) for n in range(order+1))
                    assert (diff == 0 if k == 1 else diff > 0), (q,u,k)
                    count += 1
    return count


def finite_fibers():
    # q is an integer and k=2^(-sum q) mimics a positive exponential on a grid.
    checked = 0
    for rs, rl in [(1,1),(2,1),(1,2),(2,2)]:
        seen = {}
        order = 2*(rs+rl)+1
        for q in combinations_with_replacement([F(0),F(1),F(2),F(3)],rs):
            for u in combinations_with_replacement([F(0),F(1,3),F(2),F(4)],rl):
                k = F(1,2)**int(sum(q))
                data = tuple(k**n*numerator(n,q)/denominator(n,u)
                             for n in range(1,order+1))
                assert data not in seen, (seen.get(data),(q,u))
                seen[data] = (q,u)
                checked += 1
    return checked


def independent_fourier():
    # x=sqrt(3)*tan(t) maps the standardized t5 density to
    # (8/(3*pi))*cos(t)^4 dt on [-pi/2,pi/2].
    n = 12000
    step = pi/(2*n)
    from math import tan
    nodes = [(sqrt(3)*tan((j+0.5)*step), cos((j+0.5)*step)**4)
             for j in range(n)]
    for freq,b in product([0,0.25,0.6,1.1,2.3], [0,0.4,1.0,1.7]):
        q = sqrt(3)*abs(b)*freq
        actual = 16*step/(3*pi)*sum(w*cos(freq*b*x) for x,w in nodes)
        expected = exp(-q)*(1+q+q*q/3)
        assert abs(actual-expected) < 3e-8, (q, actual, expected)


if __name__ == "__main__":
    fifth_cusp()
    print(positive_difference(), "exact finite-difference identities or strict inequalities")
    print(finite_fibers(), "distinct exact mixture signatures")
    independent_fourier()
    print("20 independent density integrals and the four-moment ambiguity passed")
