"""Exact small graphs, exhaustive finite exceptions and every stable residue."""
from itertools import combinations
from math import gcd,lcm
from absorption import has_absorbant,domination,equal_numbers


def brute(n,d):
    targets=[sum(1<<((d*v+i)%n) for i in range(d)) for v in range(n)]
    def test(selected):
        mask=sum(1<<v for v in selected)
        absorbs=all(mask>>i&1 or row&mask for i,row in enumerate(targets))
        out=mask
        for v in selected:
            out |= targets[v]
        return absorbs,out==(1<<n)-1
    best=[n,n]
    for k in range((n+d)//(d+1),(n+d-1)//d+1):
        for selected in combinations(range(n),k):
            for i,yes in enumerate(test(selected)):
                if yes:
                    best[i]=min(k,best[i])
        if max(best)<=k:
            break
    return best


def formula(k,h,d):
    if k==4:
        return {1:d%5!=1,2:d%3!=1,3:d==5,4:d%8!=1}[h]
    return {1:d%6!=1,2:d in (5,6,7),3:d in (6,8),4:d==6,5:d%2==0}[h]


def main():
    small=0
    for n in range(2,18):
        for d in range(2,n+1):
            absorb,dom=brute(n,d)
            assert domination(n,d)==dom and equal_numbers(n,d)==(absorb==dom)
            for k in range(max(0,(n+d)//(d+1)-1),(n+d-1)//d+1):
                assert has_absorbant(n,d,k)==(absorb<=k)
            small+=1
    finite=stable=0
    for k in (4,5):
        for h in range(1,k+1):
            for d in range(k,9*k*k+1):
                assert has_absorbant(k*d+h,d,k)==formula(k,h,d)
                finite+=1
            for g in range(1,h+1):
                if h%g:
                    continue
                period=lcm(k,h//g,k+h)
                for residue in range(period):
                    if gcd(residue,h//g)!=1:
                        continue
                    D=residue+period*(9*k*k+1)
                    d=g*D
                    assert has_absorbant(k*d+h,d,k)==formula(k,h,d)
                    stable+=1
    print(f"{small} graph pairs by raw subset search, {finite} finite band cases, {stable} stable residue classes verified.")


if __name__=="__main__":
    main()
