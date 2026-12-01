"""Build the cyclic parity certificates and independently enumerate small labelings."""
from collections import Counter
from itertools import combinations
from math import comb


def one_chunk(m):
    def fill(left,h):
        if h==0:
            return []
        for x in sorted(left):
            y=x+h
            if y in left:
                tail=fill(left-{x,y},h-1)
                if tail is not None:
                    return [(x,y)]+tail
        return None
    return fill(set(range(2*m)),m)


def double_chunk(m):
    path=[j//2 if j%2==0 else m-1-j//2 for j in range(m)]
    pairs=[]
    for block in range(4):
        for j in range(int(block>=2),m-1,2):
            pairs.append((block*m+path[j],block*m+path[j+1]))
    used={x for p in pairs for x in p}
    for block in (0,2):
        pairs.extend((i,i+m) for i in range(block*m,(block+1)*m) if i not in used)
    return pairs


def designs(m,d,partners=None,matching=None):
    n=2*m*d+1
    if partners is None:
        partners=tuple(range(1,m+1))
        matching=[]
        pos=m+1
        if (d-1)%2:
            matching.extend((pos+x,pos+y) for x,y in one_chunk(m))
            pos+=2*m
        for _ in range((d-1)//2):
            matching.extend((pos+x,pos+y) for x,y in double_chunk(m))
            pos+=4*m
    blocks={tuple(sorted((u,(u+h)%n))):{u,(u+h)%n} for u in range(n) for h in partners}
    for w in range(n):
        for x,y in matching:
            blocks[tuple(sorted(((w+x)%n,(w+y)%n)))].add(w)
    incidence=Counter()
    for u in range(n):
        petals=[E-{u} for e,E in blocks.items() if u in e]
        assert len(petals)==2*m and all(len(p)==d for p in petals)
        assert len(set.union(*petals))==n-1
        incidence.update(tuple(sorted(p|{u})) for p in petals)
    assert all(v%2==0 for v in incidence.values())


def sharp(n,edges,copies,denominator):
    ids={frozenset(e):i for i,e in enumerate(edges)}
    masks=[sum(1<<ids[frozenset(e)] for e in copy) for copy in copies]
    best=min(sum((mask & f).bit_count()%2==0 for mask in masks) for f in range(1<<len(edges)))
    assert best*denominator==len(masks)
    return 1<<len(edges)


def perfect_matchings(left,d):
    if not left:
        yield []
        return
    u=min(left)
    for tail in combinations(left-{u},d-1):
        block=frozenset((u,)+tail)
        for rest in perfect_matchings(left-block,d):
            yield [block]+rest


def inverse_count(n,d):
    edges=list(map(frozenset,combinations(range(n),d)))
    ids={e:i for i,e in enumerate(edges)}
    pivots={}
    for M in perfect_matchings(set(range(n)),d):
        eq=sum(1<<ids[e] for e in M)
        rhs=1
        while eq:
            lead=eq.bit_length()-1
            if lead not in pivots:
                pivots[lead]=(eq,rhs)
                break
            prev,y=pivots[lead]
            eq^=prev
            rhs^=y
        else:
            assert not rhs
    exponent=len(edges)-len(pivots)
    assert exponent==(n-1 if n//d>=4 else comb(n,d)//2)


if __name__=='__main__':
    tested=0
    for m in range(1,10):
        for d in range(1,8):
            if d%2 or m%4 in (0,1):
                designs(m,d)
                tested+=1
    for m,d,partners,pairs in (
        (3,2,(1,2,4),((3,5),(6,10),(7,8))),
        (2,4,(1,4),((2,15),(3,7),(5,6),(8,9),(10,14),(11,12))),
        (3,4,(1,2,4),((3,5),(6,7),(8,9),(10,12),(11,15),(13,14),(16,20),(17,19),(18,22)))):
        designs(m,d,partners,pairs)
        tested+=1
    edges=list(combinations(range(5),2))
    match=[(a,b) for a,b in combinations(edges,2) if set(a).isdisjoint(b)]
    stars=[[e for e in edges if v in e] for v in range(5)]
    checked=sharp(5,edges,match,5)+sharp(5,edges,stars,5)
    for n,d in ((4,1),(4,2),(6,3),(8,2),(10,5)):
        inverse_count(n,d)
    print(f'{tested} full cyclic star designs, {checked} labelings and five exact extremal-space dimensions passed')
