"""Rational endpoint certificates for the Russo exponent and the sharp tail."""
from fractions import Fraction as Q
from functools import lru_cache

SCALE = 2**128


def round_out(lo, hi):
    return Q(lo * SCALE // 1, SCALE), Q(-(-hi * SCALE // 1), SCALE)


def log_unit(x):
    """Enclose log x for rational 1 <= x <= 2 by the atanh series."""
    assert 1 <= x <= 2
    t = (x - 1) / (x + 1)
    terms = 48
    lo = 2 * sum(t**(2*j+1) / (2*j+1) for j in range(terms))
    tail = 2*t**(2*terms+1) / ((2*terms+1)*(1-t*t))
    return round_out(lo, lo + tail)


@lru_cache(maxsize=None)
def logarithm(n):
    m = n.bit_length() - 1
    a, b = log_unit(Q(2))
    c, d = log_unit(Q(n, 2**m))
    return round_out(m*a+c, m*b+d)


def exponential(x):
    """Enclose exp x, first bounding exp(x/32) by Taylor and a geometric tail."""
    u = x / 32
    assert 0 <= u <= 1
    term = total = Q(1)
    for j in range(1, 41):
        term = term*u/j
        total += term
    tail = term*u/41 / (1-u/42)
    a, b = round_out(total, total + tail)
    return round_out(a**32, b**32)


def real_power(n, exponents):
    lo, hi = logarithm(n)
    a, b = exponents
    assert 0 <= a <= b
    return exponential(lo*a)[0], exponential(hi*b)[1]


def gap(p, q, exponents):
    lo, hi = real_power(p, exponents)
    a, b = real_power(q, exponents)
    return a-hi, b-lo


def display(lo, hi, places):
    den = 10**places
    def decimal(integer):
        return f'{integer//den}.{integer%den:0{places}d}'
    return decimal(lo*den//1) + ' .. ' + decimal(-(-hi*den//1))


def main():
    a, b = Q(567148130201, 10**12), Q(567148130203, 10**12)
    assert gap(113, 127, (a, a))[1] < 1 < gap(113, 127, (b, b))[0]
    assert (Q(1427, 100))**16 < 113**9
    assert 127**9 < (Q(1526, 100))**16
    assert Q(9, 16) < a
    primes = [n for n in range(2, 30) if all(n%d for d in range(2, n))]
    assert max(Q(q, p) for p,q in zip(primes,primes[1:]) if p != 3) == Q(11,7)
    assert 29 < Q(26,25)**111 and Q(26,25)*Q(36,77) < Q(1,2)
    assert 396738 < 2**111 and logarithm(396738)[0] > 12
    assert exponential(Q(512,111))[1] < 243
    assert (25*512**2)**5 > 2**111
    assert gap(3, 5, (Q(1,2), Q(1,2)))[1] * real_power(2, (2*a,2*b))[1] < 2
    for k, lower, upper in [(25919, 99999491, 99999492), (25920, 100000009, 100000010)]:
        c, d = gap(3, 5, (Q(1,k), Q(1,k)))
        v, w = real_power(k, (2*a,2*b))
        lo, hi = c*v/2, d*w/2
        assert Q(lower,10**8) < lo <= hi < Q(upper,10**8)
        print(f'H({k}) in {display(lo,hi,11)}')
    print('Parameter, global prime ranges and both crossing certificates passed.')


if __name__ == '__main__':
    main()
