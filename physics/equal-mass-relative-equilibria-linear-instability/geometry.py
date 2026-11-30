"""Exact two-frequency certificate for the planar pair-distance inequality."""
from fractions import Fraction as F
from functools import lru_cache

FREQUENCIES = (F(27,10), F(23,5))
WEIGHTS = (F(23,10), F(37,40))
QUADRATIC = F(311,1000)
ENDPOINTS = ((F(1), F(7,10)), (F(17,20), F(527,500)))


@lru_cache(None)
def bessel_upper(x):
    # The integrated degree-72 cosine polynomial majorizes J_0(x).
    term = result = F(1)
    u = x*x/4
    for k in range(1,37):
        term *= -u/(k*k)
        result += term
    return min(F(1),result)


def gap_on(a,b,c,intercept):
    mid = (a+b)/2
    upper = sum(w*min(F(1),bessel_upper(f*mid)+f*(b-a)/2)
                for w,f in zip(WEIGHTS,FREQUENCIES))
    return 1/b**3-c/a-intercept+QUADRATIC*a*a-upper


def verify(c,intercept):
    left,right = F(2,5),F(4)
    assert (1-c*left**2)/left**3-intercept-sum(WEIGHTS)>0
    assert QUADRATIC*right**2-c/right-intercept-sum(WEIGHTS)>0
    cells=[(left,right)]; count=0
    while cells:
        a,b=cells.pop()
        if gap_on(a,b,c,intercept)>0:
            count+=1
        else:
            assert b-a>F(1,10**8), (a,b,c,intercept)
            mid=(a+b)/2
            cells.extend(((a,mid),(mid,b)))
    return count


def main():
    for c,b in ENDPOINTS:
        print('Pair potential coefficient',c,'verified on',verify(c,b),'intervals')
    b0,b1 = (pair[1] for pair in ENDPOINTS)
    # The resulting lower bound is concave in t=10/n on [0,1].
    assert b1>b0
    at_zero = b0-2*QUADRATIC
    at_one = b1*F(9,10)-2*QUADRATIC-sum(WEIGHTS)/10
    assert min(at_zero,at_one)>0
    print('Endpoint margins:',at_zero,at_one)


if __name__=='__main__':
    main()
