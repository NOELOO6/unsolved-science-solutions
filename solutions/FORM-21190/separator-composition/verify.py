"""Sparse separator inversion against full union-frame commonality inversion."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import combinations
from random import Random


def subsets(x):
    u=x
    while u:
        yield u
        u=(u-1)&x


def left_sep(B):
    return (B&3)|(B>>2)


def right_sep(C):
    return sum(1<<s for s in range(2) if C&(3<<(2*s)))


def restrict(C,H):
    return C & sum(3<<(2*s) for s in range(2) if H>>s&1)


def join(B,C,H):
    return sum(1<<(4*i+2*s+j) for i in range(2) for s in range(2) for j in range(2)
               if H>>s&1 and B>>(2*i+s)&1 and C>>(2*s+j)&1)


def projections(A):
    B=C=0
    for v in range(8):
        if A>>v&1:
            i,s,j=v//4,(v//2)%2,v%2
            B |= 1<<(2*i+s)
            C |= 1<<(2*s+j)
    return B,C


def clean(table):
    return {v:w for v,w in table.items() if w}


def normalize(table):
    s=sum(table.values())
    return {v:w/s for v,w in clean(table).items()} if s>0 else None


def tail(law,U):
    return sum(w for A,w in law.items() if A&U==U)


def sep_law(right):
    law=defaultdict(F)
    for C,w in right.items():
        law[right_sep(C)]+=w
    return law


def compositions(left,right):
    marginal=sep_law(right)
    inverted=defaultdict(F)
    factor=defaultdict(F)
    for B,p in left.items():
        R=left_sep(B)
        if not marginal.get(R):
            factor[join(B,15,R)]+=p
        for C,q in right.items():
            S=right_sep(C)
            I=R&S
            if R==S:
                factor[join(B,C,R)]+=p*q/marginal[R]
            for H in subsets(I):
                weight=sum((-1)**((U^H).bit_count())/tail(marginal,U)
                           for U in subsets(I) if U&H==H)
                inverted[join(B,C,H)]+=p*q*weight
    return normalize(inverted),clean(factor)


def dense(left,right):
    marginal=sep_law(right)
    mass=[F(0)]*256
    for A in range(1,256):
        B,C=projections(A)
        q=tail(marginal,left_sep(B))
        if q:
            mass[A]=tail(left,B)*tail(right,C)/q
    for i in range(8):
        for A in range(1,256):
            if not (A>>i&1):
                mass[A]-=mass[A|(1<<i)]
    return normalize(dict(enumerate(mass)))


def compatible(right):
    support=sep_law(right)
    def restriction_law(S,U):
        law=defaultdict(F)
        for C,p in right.items():
            if right_sep(C)==S:
                law[restrict(C,U)]+=p/support[S]
        return dict(law)
    return all(restriction_law(S,S&T)==restriction_law(T,S&T)
               for S,T in combinations(support,2))


def main():
    rng=Random(21190)
    def random_law():
        keys=rng.sample(range(1,16),rng.randrange(1,6))
        return normalize({k:F(rng.randrange(1,6)) for k in keys})
    neg=equal=0
    for _ in range(100):
        p,q=random_law(),random_law()
        d,f=compositions(p,q)
        assert d==dense(p,q)
        if d:
            neg+=min(d.values())<0
            equal+=d==f
    cases=0
    for n in (1,2,3):
        for support in combinations(range(1,16),n):
            q=normalize({C:F(i+1) for i,C in enumerate(support)})
            sep=sep_law(q)
            proper=equal_for_all=True
            for S in sep:
                # A full left cylinder for S is a faithful projection witness.
                d,f=compositions({S|(S<<2):F(1)},q)
                assert d is not None
                proper &= min(d.values())>=0
                equal_for_all &= d==f
            assert proper==equal_for_all==compatible(q)
            cases+=1
    print(f"100 dense and sparse compositions matched ({neg} signed, {equal} equal to factor composition); {cases} separator-law equivalences passed.")


if __name__=="__main__":
    main()
