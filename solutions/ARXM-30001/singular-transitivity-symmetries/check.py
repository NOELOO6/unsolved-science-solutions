"""Exact group, bracket-line, contact pullback and singular-piece certificates."""
from fractions import Fraction as F
from itertools import product
from random import Random

V=((1,0),(0,1),(1,1))
zero=(0,)*8


def mul(a,b):
    return tuple(a[i]+b[i] for i in range(6))+tuple(
        a[6+j]+b[6+j]+sum(a[i]*b[3+i]*V[i][j] for i in range(3)) for j in range(2))


def move(i,t):
    return tuple(t if j==i else 0 for j in range(8))


def shear(g,i):
    y=g[3+i]
    delta=list(zero)
    delta[i]=3*y*y
    for j in range(2):
        delta[6+j]=y**3*V[i][j]
    return tuple(a+b for a,b in zip(g,delta))


def alpha(g,d):
    return tuple(d[6+j]-sum(g[i]*d[3+i]*V[i][j] for i in range(3)) for j in range(2))


if __name__=='__main__':
    rng=Random(1700)
    trials=250
    for _ in range(trials):
        a,b,c=(tuple(F(rng.randrange(-7,8),3) for _ in zero) for _ in range(3))
        assert mul(mul(a,b),c)==mul(a,mul(b,c))
        for i in range(3):
            loop=zero
            for edge in (move(i,a[0]),move(3+i,b[0]),move(i,-a[0]),move(3+i,-b[0])):
                loop=mul(loop,edge)
            assert loop[:6]==zero[:6]
            assert loop[6:]==tuple(a[0]*b[0]*v for v in V[i])
            ds=list(b)
            y=a[3+i]
            ds[i]+=6*y*b[3+i]
            for j in range(2):
                ds[6+j]+=3*y*y*b[3+i]*V[i][j]
            assert alpha(shear(a,i),ds)==alpha(a,b)
    covectors=0
    for p,q in product(range(-7,8),repeat=2):
        if p or q:
            assert sum(p*x+q*y==0 for x,y in V)<=1
            covectors+=1
    print(f'{trials} associative triples, {3*trials} exact area loops, {3*trials} shear pullbacks and {covectors} nonzero covectors passed')
