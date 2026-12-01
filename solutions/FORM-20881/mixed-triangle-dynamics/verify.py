"""Reconstruct the four triangle maps with exact rational arithmetic."""
from fractions import Fraction as Q
from itertools import product


def times(m,n):
    a,b,c,d = m
    e,f,g,h = n
    return (a*e+b*g,a*f+b*h,c*e+d*g,c*f+d*h)


def power(m,n):
    result = (1,0,0,1)
    for _ in range(n):
        result = times(m,result)
    return result


def same(m,n):
    i = next(i for i,v in enumerate(n) if v)
    return m[i]!=0 and all(x*n[i]==y*m[i] for x,y in zip(m,n))


def constructed(l):
    # A vertex is p*z+q in the complex chart (A,B,C)=(0,1,z).
    a,b,c = (0,0),(0,1),(1,0)
    def split(u,v):
        return tuple((1-l)*i+l*j for i,j in zip(u,v))
    ab,bc,ca = split(a,b),split(b,c),split(c,a)
    def shape(v):
        a,b,c = v
        return tuple(x-y for z in (c,b) for x,y in zip(z,a))
    return [shape(v) for v in ((a,ab,ca),(ab,b,bc),(ca,bc,c),(ab,bc,ca))]


def evaluate():
    records = 0
    for l in (Q(1,8),Q(1,3),Q(3,7),Q(1,2),Q(4,7),Q(2,3),Q(8,9)):
        k = (1-l)/l
        a,b,c,f = constructed(l)
        assert all(same(v,w) for v,w in zip((a,b,c,f),(
            (k,0,0,1),(1,k-1,0,k),(1,0,1-k,k),(1-l,-l,l,1-2*l))))
        j,jinv = (0,1,-1,1),(1,-1,1,0)
        for v,w in ((a,c),(c,b),(b,a)):
            assert same(times(times(j,v),jinv),w)
        if k==1:
            continue
        t = 1-1/k
        for word in product((0,1),repeat=7):
            mat = (1,0,0,1)
            alpha, shift = Q(1),Q(0)
            for letter in word:
                mat = times((a,b)[letter],mat)
                alpha *= (k,1/k)[letter]
                if letter:
                    shift += t/alpha
                assert same(mat,(alpha,alpha*shift,0,1))
                records += 1
        for n in range(1,8):
            an,bn = power(a,n),power(b,n)
            assert same(times(bn,an),(1,1-k**(-n),0,1))
            assert same(times(an,bn),(1,k**n-1,0,1))
        u = 1-1/k if k>1 else k-1
        assert 0<abs(u)<1
        upper = (1,u,0,1)
        lower = times(times(j,upper),jinv)
        assert same(lower,(1,0,-u,1))
        m = times(upper,lower)
        assert m[0]+m[3]==2-u*u and 1<m[0]+m[3]<2
    for sign in (-1,1):
        m,n = (1,sign,0,1),(1,0,-sign,1)
        assert power(times(m,n),3)==(-1,0,0,-1)
        assert same(times(times(m,n),m),(0,-1,1,0))
    print(f"Four labeled vertex maps, all modular identities, and {records} affine prefix identities verified.")


if __name__=="__main__":
    evaluate()
