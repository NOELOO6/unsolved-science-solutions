"""Finite unbiased masks, sharp one-bit Hamming distortion, and exact BER."""
from fractions import Fraction
from itertools import product
from math import comb


def optimal(T):
    m=T//2
    return Fraction(comb(2*m,m),4**m)


def sign(x):
    # A fair tie contributes zero to expected signed agreement.
    return (x>0)-(x<0)


def majority(L,flip):
    return sum(Fraction(comb(L,j))*flip**j*(1-flip)**(L-j)
               * (Fraction(1,2) if 2*j==L else 1)
               for j in range((L+1)//2,L+1))


def main():
    pairchecks=0
    for T in range(1,9):
        # Symmetry of the cube reduces all pairs to their Hamming distance m.
        scores=[]
        for m in range(T+1):
            aligned=[1]*(T-m)+[-1]*m
            twice=0
            for y in product((-1,1),repeat=T):
                twice+=max(sum(y),sum(a*b for a,b in zip(y,aligned)))
            scores.append(Fraction(twice,T*(2**T)))
            pairchecks+=1
        assert max(scores)==optimal(T)
        assert [m for m,x in enumerate(scores) if x==max(scores)]==(
            [T] if T%2 else [T-1,T])
        # Each coordinate sees the same conditional bias by masking.
        for y in product((-1,1),repeat=T):
            if T>5 and any(a<0 for a in y):
                continue
            terms=[0]*T
            for mask in product((-1,1),repeat=T):
                decision=sign(sum(a*b for a,b in zip(y,mask)))
                for j in range(T):
                    terms[j]+=decision*mask[j]*y[j]
            assert all(Fraction(v,2**T)==optimal(T) for v in terms)
    tests=0
    for L in range(1,20):
        for p in (Fraction(0),Fraction(1,7),Fraction(1,3),Fraction(1,2)):
            for T in range(1,9):
                a=(1-2*p)*optimal(T)
                e=majority(L,(1-a)/2)
                assert 0<=e<=Fraction(1,2)
                assert (2*e)**2<=(1-a*a)**L
                tests+=1
    print(f"{pairchecks} decoder-distance optima, exact coordinate masks through eight bits, and {tests} exact majority tail inequalities passed.")


if __name__=="__main__":
    main()
