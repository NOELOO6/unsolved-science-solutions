"""Finite exact checks of the near-nonexpansive construction and its bounds."""
from fractions import Fraction as F
from itertools import product

def caps(n):
    return F(1,2**((n+1).bit_length()-1))
def tri(s):
    k=s.numerator//s.denominator
    return s-k if k%2==0 else 1-(s-k)
def check():
    # A closed dyadic tour of the unit interval. Each two blocks supply one
    # unit of arc length, with room in the displacement budget for the height.
    arc=F(0)
    x=[F(0)]
    for n in range(4095):
        arc+=caps(n)/2
        x.append(tri(arc))
        assert abs(x[-1]-x[-2])<=caps(n)/2
    for j in range(1,13):
        assert x[(1<<j)-1]==tri(F(j,2))
    q=F(9,10)
    path_pairs=0
    # The finite-coordinate weighted shift inequality includes the tail term
    # by putting zero differences after the last stored coordinate.
    for y in product(range(3),repeat=7):
        first=sum((1-q)*q**i*d for i,d in enumerate(y))
        second=sum((1-q)*q**i*d for i,d in enumerate(y[1:]))
        assert q*second<=first and first-q*second==(1-q)*y[0]
        path_pairs+=1
    # Compare every increasing interval of the bounded complete ray and
    # check nonexpansiveness, exact cap and separated points.
    S=[F(0)]
    for n in range(256):
        S.append(S[-1]+caps(n))
    count=0
    for i in range(255):
        for j in range(i,255):
            d=lambda u,v:min(F(1),abs(S[u]-S[v]))
            assert d(i+1,j+1)<=d(i,j)
            count+=1
    for j in range(1,8):
        assert S[(1<<j)-1]==j
    # Consecutive approximants in a finite ultrametric fixed set obey the
    # tube estimate. The two coarse clusters lie at distance 4.
    Fset=[(0,0),(0,1),(1,0),(1,1)]
    def ud(p,q):
        return 0 if p==q else 4 if p[0]!=q[0] else 1
    walks=0
    for path in product(Fset,repeat=5):
        r=max(ud(u,v) for u,v in zip(path,path[1:]))
        assert max(ud(u,v) for u in path for v in path)<=r
        walks+=1
    print(len(x)-1,'dyadic steps;',path_pairs,'shift comparisons;',
          count,'ray intervals;',walks,'ultrametric walks')
if __name__=='__main__':
    check()
