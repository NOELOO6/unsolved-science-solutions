"""Exact finite prime-power, CRT and independent-sign checks for the atom criterion."""
from collections import Counter
from fractions import Fraction
from itertools import product
from math import comb,prod
from random import Random

def val(n,p,cap):
    i=0
    while i<cap and n%p==0:
        n//=p
        i+=1
    return i

def local(p,b,k):
    # Both valuations are truncated at L=b+k; k>=1.
    inv=Fraction(1,p)
    law={0:1-2*inv**(b+1)}
    for j in range(1,k+1):
        mass=inv**(b+j)*(1-inv if j<k else 1)
        law[j]=law[-j]=mass
    return law

def empirical(p,b,k,h):
    period=p**(b+k)
    cnt=Counter(val(n+h,p,b+k)-val(n,p,b+k) for n in range(period))
    return {j:Fraction(c,period) for j,c in cnt.items()}

if __name__=='__main__':
    checks=0
    for p in (2,3,5,7,11):
        for b in range(3):
            for k in range(1,5):
                if p**(b+k)>60000:
                    continue
                for unit in (1,p+1):
                    got=empirical(p,b,k,p**b*unit)
                    assert got=={j:v for j,v in local(p,b,k).items() if v}
                    checks+=1
    joint=0
    for h in range(1,12):
        primes=(2,3,5)
        caps=[val(h,p,5)+1 for p in primes]
        period=prod(p**e for p,e in zip(primes,caps))
        freq=Counter(tuple(val(n+h,p,e)-val(n,p,e) for p,e in zip(primes,caps))
                     for n in range(period))
        for x in product((-1,0,1),repeat=3):
            expected=prod(local(p,e-1,1)[v] for p,e,v in zip(primes,caps,x))
            assert Fraction(freq[x],period)==expected
            joint+=1
    rng=Random(21605)
    signs=0
    for m in range(1,12):
        for weights in ([1]*m,[rng.randrange(1,15) for _ in range(m)]):
            counts=Counter(sum(a*s for a,s in zip(weights,pattern))
                           for pattern in product((-1,1),repeat=m))
            assert max(counts.values())<=comb(m,m//2)
            signs+=sum(counts.values())
    print(checks,'local laws;',joint,'joint CRT probabilities;',signs,'signed sums')
