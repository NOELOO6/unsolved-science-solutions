"""Finite projectivity, bulk link counts, and naturally labeled swap defects."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations,product
from math import comb


def rows(word):
    return tuple(sum(1<<j for j in range(i)
                     if word[j]!=0 and (word[i]==0 or word[j]==word[i]))
                 for i in range(len(word)))


def restrict(order,keep):
    return tuple(sum(1<<s for s,j in enumerate(keep) if order[i]>>j&1) for i in keep)


def tail(n,p,v):
    return sum(comb(n,k)*p**k*(1-p)**(n-k) for k in range(v+1,n+1))


def main():
    restrictions=0
    for word in product(range(3),repeat=6):
        rel=rows(word)
        for m in (2,3,4):
            for keep in combinations(range(6),m):
                assert restrict(rel,keep)==rows(tuple(word[i] for i in keep))
                restrictions+=1
    N=6
    marks={0:F(1,3),1:F(1,2),2:F(1,6)}
    q=1-marks[0]
    frequencies=[marks[i]/q for i in (1,2)]
    num,den=Counter(),Counter()
    for word in product(marks,repeat=N):
        mass=F(1)
        for symbol in word:
            mass*=marks[symbol]
        rel=rows(word)
        for i,past in enumerate(rel):
            nonmax=0
            for j in range(i):
                if past>>j&1:
                    nonmax |= rel[j]
            num[past.bit_count()]+=mass*(past&~nonmax).bit_count()
            den[past.bit_count()]+=mass
    for v in range(1,N):
        A=(1-q)/q*tail(N,q,v)
        B=sum(tail(N,q*f,v) for f in frequencies)
        K=sum(1-(1-f)**v for f in frequencies)
        assert num[v]==A*K+B and den[v]==A+B
    edges=Counter()
    for w in product(marks,repeat=3):
        mass=marks[w[0]]*marks[w[1]]*marks[w[2]]
        edges[rows(w)]+=mass
    defect=q*q*(1-q)*(1-sum(f*f for f in frequencies))
    assert edges[(0,1,0)]-edges[(0,0,1)]==defect>0
    print(f"{restrictions} pathwise induced orders, all five positive bulk bins and an exact covariance gap verified.")


if __name__=="__main__":
    main()
