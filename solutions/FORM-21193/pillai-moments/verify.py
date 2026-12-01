"""Reproduce the exact gcd sum, dyadic obstruction and polynomial transfer."""
from fractions import Fraction as F
from math import gcd, comb
from random import Random

def pillai_factor(n):
    p=2
    rem=n
    val=F(n)
    while p*p<=rem:
        e=0
        while rem%p==0:
            rem//=p
            e+=1
        val*=1+e*(1-F(1,p))
        p+=1
    if rem>1:
        val*=2-F(1,rem)
    assert val.denominator==1
    return int(val)

def derivative(p):
    return [i*q for i,q in enumerate(p) if i]+[F(0)]

def transfer(q,k):
    # Solve (k+1+D) R=(1+D) Q from the top coefficient down.
    dq=derivative(q)
    r=[F(0)]*len(q)
    for i in reversed(range(len(q))):
        nextterm=(i+1)*r[i+1] if i+1<len(q) else 0
        r[i]=(q[i]+dq[i]-nextterm)/(k+1)
    return r

if __name__=='__main__':
    P=[0]+[pillai_factor(n) for n in range(1,513)]
    for n,p in enumerate(P[1:],1):
        assert p==sum(gcd(i,n) for i in range(1,n+1))
    count=0
    for k in range(2,9):
        a=[F(p,n)**k for n,p in enumerate(P) if n]
        raw=F(0)
        prefix=F(0)
        boundary=F(0)
        for i,v in enumerate(a,1):
            raw+=P[i]**k
            boundary+=(i**k-(i-1)**k)*prefix
            prefix+=v
            assert raw==i**k*prefix-boundary
            count+=1
        for m in range(1,257):
            assert sum(p**k for p in P[m+1:2*m+1])>=m**(k+1)
    rng=Random(21193)
    polys=0
    for deg in range(17):
        for k in range(2,10):
            q=[F(rng.randrange(-20,21),rng.randrange(1,8)) for i in range(deg+1)]
            r=transfer(q,k)
            for i,(v,dv,dq) in enumerate(zip(r,derivative(r),derivative(q))):
                assert (k+1)*v+dv==q[i]+dq
            assert r[-1]==q[-1]/(k+1)
            polys+=1
    # Cancel the first local Euler coefficient at s=1 exactly for integer k.
    euler=0
    for p in [2,3,5,7,11,13,17]:
        for k in range(2,7):
            z=2**k
            raw=[(1+j*(1-F(1,p)))**k for j in range(9)]
            g=[sum((-1)**i*comb(z,i)*raw[j-i] for i in range(min(z,j)+1)) for j in range(9)]
            for j in range(9):
                assert sum(g[j-i]*comb(z+i-1,i) for i in range(j+1))==raw[j]
                euler+=1
    print(len(P)-1,'gcd sums;',count,'weighted prefixes;',7*256,'dyadic blocks;',
          polys,'polynomial transfers;',euler,'Euler coefficients')
