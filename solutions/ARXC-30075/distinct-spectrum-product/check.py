"""Exact character sums in Z[zeta_p]; independent additive tuple counts for small fields."""
from collections import Counter
from itertools import product
from math import gcd


class Field:
    def __init__(self, p, modulus):
        self.p = p
        self.n = len(modulus) - 1
        self.q = p**self.n
        self.modulus = modulus
        self.vectors = [tuple((a//p**i)%p for i in range(self.n)) for a in range(self.q)]
        self.index = {v: i for i,v in enumerate(self.vectors)}
        self.sums = [[self.index[tuple((x+y)%p for x,y in zip(u,v))] for v in self.vectors] for u in self.vectors]
        self.neg = [self.index[tuple(-x%p for x in v)] for v in self.vectors]
        self.times = [[self.multiply(u,v) for v in self.vectors] for u in self.vectors]
        assert all(len(set(row)) == self.q for row in self.times[1:]), 'reducible modulus'
        self.trace = []
        for x in range(self.q):
            total=0
            y=x
            for _ in range(self.n):
                total=self.sums[total][y]
                y=self.power(y,p)
            assert total<p
            self.trace.append(total)

    def multiply(self,u,v):
        c=[0]*(2*self.n-1)
        for i,x in enumerate(u):
            for j,y in enumerate(v):
                c[i+j]+=x*y
        for i in range(len(c)-1,self.n-1,-1):
            for j,m in enumerate(self.modulus[:-1]):
                c[i-self.n+j]-=c[i]*m
        return self.index[tuple(x%self.p for x in c[:self.n])]

    def power(self,a,s):
        x=1
        while s:
            if s%2: x=self.times[x][a]
            a=self.times[a][a]
            s//=2
        return x


class Cyclotomic:
    def __init__(self,p):
        self.p=p
        self.zero=(0,)*(p-1)
        self.one=(1,)+self.zero[1:]

    def reduce(self,c):
        return tuple(v-c[-1] for v in c[:-1])

    def mul(self,a,b):
        c=[0]*self.p
        for i,x in enumerate(a):
            if x:
                for j,y in enumerate(b):
                    c[(i+j)%self.p]+=x*y
        return self.reduce(c)

    def add(self,a,b):
        return tuple(x+y for x,y in zip(a,b))


def check(field):
    p,q=field.p,field.q
    ring=Cyclotomic(p)
    runs=irrational=moment_checks=0
    for s in range(1,max(q-1,2)):
        if gcd(s,q-1)!=1: continue
        fx=[field.power(x,s) for x in range(q)]
        spec=[]
        for a in range(q):
            counts=[0]*p
            for x,y in enumerate(fx):
                t=field.sums[y][field.neg[field.times[a][x]]]
                counts[field.trace[t]]+=1
            spec.append(ring.reduce(counts))
        assert spec[0]==ring.zero
        roots=set(spec)-{ring.zero}
        # Evaluate both signed polynomial values exactly using the cyclotomic basis.
        signed=at_q=ring.one
        for z in roots:
            neg=tuple(-x for x in z)
            signed=ring.mul(signed,neg)
            at_q=ring.mul(at_q,ring.add((q,)+ring.zero[1:],neg))
        assert signed[1:]==ring.zero[1:] and signed[0]%q==0
        assert at_q[1:]==ring.zero[1:] and at_q[0]%q==0
        if any(any(z[1:]) for z in roots): irrational+=1
        if q<=17:
            # Build all tuple-sum multiplicities by group convolution independently.
            distribution={(0,0):1}
            powers=[ring.one]*q
            for k in range(1,5):
                nxt=Counter()
                for (u,v),mult in distribution.items():
                    for x,y in enumerate(fx):
                        nxt[field.sums[u][x],field.sums[v][y]]+=mult
                distribution=nxt
                powers=[ring.mul(w,z) for w,z in zip(powers,spec)]
                moment=tuple(map(sum,zip(*powers)))
                assert moment[1:]==ring.zero[1:]
                N=distribution.get((0,0),0)
                assert q*q*N==q**k+(q-1)*moment[0]
                if k>=2:
                    assert (N-1)%(q-1)==0 and moment[0]%(q*q)==0
                moment_checks+=1
        runs+=1
    return runs,irrational,moment_checks


if __name__=='__main__':
    fields=[(p,[0,1]) for p in (2,3,5,7,11,13,17,19,23,29,31)]
    fields.extend([(2,[1,1,1]),(2,[1,1,0,1]),(2,[1,1,0,0,1]),(2,[1,0,1,0,0,1]),
                   (3,[1,0,1]),(3,[1,2,0,1]),(5,[2,0,1]),(7,[1,0,1])])
    totals=[0,0,0]
    for p,modulus in fields:
        results=check(Field(p,modulus))
        totals=[x+y for x,y in zip(totals,results)]
    runs,irrational,moments=totals
    assert irrational>0
    print(f'{runs} power permutations across {len(fields)} fields, {irrational} nonrational spectra, {moments} independent tuple moment identities passed')
