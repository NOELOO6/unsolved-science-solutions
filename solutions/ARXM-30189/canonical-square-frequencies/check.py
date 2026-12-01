"""Small exact checks of canonical patch frequencies using integer-label columns."""
from fractions import Fraction as F
from itertools import product
from math import ceil, floor


def gap(a, b, points):
    circle=sorted({(a*i+b*j)%1 for i,j in points})
    return {y-x for x,y in zip(circle,circle[1:]+[circle[0]+1])}


def direct(a, b, points):
    L=1+a+b
    breaks={F(0),L}
    for i,j in points:
        slope=a*i+b*j
        for edge in [slope,slope+L]:
            for z in range(ceil(-edge),floor(L-edge)+1):
                breaks.add(z+edge)
    freq={}
    z=sorted(breaks)
    for left,right in zip(z,z[1:]):
        w=(left+right)/2
        key=tuple((ceil(a*i+b*j-w),floor(L+a*i+b*j-w)) for i,j in points)
        assert key not in freq
        freq[key]=(right-left)/L
    assert sum(freq.values())==1
    return set(freq.values())


def run():
    tested=witnesses=0
    for a,b in [(F(17,97),F(31,101)),(F(108,83),F(19,79)),(F(11,101),F(74,101))]:
        for m,n in product(range(1,6),range(1,5)):
            lowx,lowy=-(m//2),-(n//2)
            D=list(product(range(lowx,lowx+m),range(lowy,lowy+n)))
            full=set(product(range(lowx,lowx+m+1),range(lowy,lowy+n+1)))
            union=set(D)|{(i+1,j+1) for i,j in D}
            assert full-union=={(lowx,lowy+n),(lowx+m,lowy)}
            freq=direct(a,b,D)
            lengths=gap(a,b,union)
            assert freq=={v/(1+a+b) for v in lengths}
            big=gap(a,b,full)
            assert len(big)-4<=len(lengths)<=len(big)+2
            tested+=1
            witnesses+=len(freq)
    print(tested,'canonical rectangles;',witnesses,'distinct-length checks passed across cases')


if __name__=='__main__':
    run()
