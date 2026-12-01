"""Cross-check word algorithms independently by vertex-subset enumeration."""
from itertools import combinations, product, permutations
from math import prod
from random import Random
from word_counts import clique_counts, double_word_independent, uniformize, add_private_leaves


def graph(word):
    vertices=list(dict.fromkeys(word))
    edges=set()
    for a,b in combinations(vertices,2):
        pair=[c for c in word if c==a or c==b]
        if all(x!=y for x,y in zip(pair,pair[1:])):
            edges.add(frozenset((a,b)))
    return vertices,edges


def brute(vertices, edges, w):
    all_c=max_c=ind=max_ind=0
    for m in range(1<<len(vertices)):
        s=[v for i,v in enumerate(vertices) if m>>i&1]
        z=prod(w[v] for v in s)
        if all(frozenset(p) in edges for p in combinations(s,2)):
            all_c+=z
            if all(any(frozenset((v,u)) not in edges for u in s) for v in vertices if v not in s):
                max_c+=z
        if all(frozenset(p) not in edges for p in combinations(s,2)):
            ind+=z
            if all(any(frozenset((v,u)) in edges for u in s) for v in vertices if v not in s):
                max_ind+=z
    return all_c,max_c,ind,max_ind


def test_reduction():
    count=0
    for n in range(1,6):
        pairs=list(combinations(range(n),2))
        for mask in range(1<<len(pairs)):
            edges=[p for j,p in enumerate(pairs) if mask>>j&1]
            base=2**(n+1)
            oracle=0
            independent=0
            for bits in range(1<<n):
                e=sum((bits>>a&1) and (bits>>b&1) for a,b in edges)
                oracle+=base**e
                independent+=int(e==0)
            assert oracle%base==independent
            count+=1
    # Incidence poset of a triangle, with all three orderings supplied.
    vertices=[0,1,2]
    edges=[(0,1),(0,2),(1,2)]
    orders=[]
    for first in vertices:
        others=[v for v in vertices if v!=first]
        a,b=others
        # Put the edge opposite first below it in this order; rotate the
        # other two vertices to balance their pairwise orders across blocks.
        a,b=(first+1)%3,(first+2)%3
        orders.append([a,b,tuple(sorted((a,b))),first,tuple(sorted((first,a))),tuple(sorted((first,b)))])
    for twins in [1,2,4]:
        blocks=[]
        for i,order in enumerate(orders):
            block=[]
            for x in order:
                if isinstance(x,int):
                    block.append(('v',x))
                else:
                    indices=list(range(twins))
                    if i==1:
                        indices.reverse()
                    block.extend(('e',x,j) for j in indices)
            blocks+=block
        vs,actual=graph(blocks)
        expected={frozenset((('v',v),('e',e,j))) for e in edges for v in e for j in range(twins)}
        assert actual==expected
        weights=dict.fromkeys(vs,1)
        assert brute(vs,actual,weights)[2]==sum(2**(twins*sum(x in s and y in s for x,y in edges))
                                                   for k in range(4) for s in combinations(vertices,k))
    return count


def main():
    rng=Random(10262)
    nwords=ndouble=nleaf=0
    words=[()]
    for m in range(1,7):
        words.extend(product(range(3),repeat=m))
    for k in [2,3,4]:
        for n in [3,4,5,6,7]:
            for _ in range(12):
                word=list(range(n))*k
                rng.shuffle(word)
                words.append(word)
    for word in words:
        vs,es=graph(word)
        w={v:2*i-1 for i,v in enumerate(vs)}
        c,h,j,_=brute(vs,es,w)
        assert clique_counts(word,w)==(c,h)
        assert graph(uniformize(word))[1]==es
        if all(word.count(v)==2 for v in vs):
            assert double_word_independent(word,w)==j
            ndouble+=1
        if vs and 2<=len(vs)<=4 and len({word.count(v) for v in vs})==1 and word.count(vs[0])>=2:
            vv,ee=graph(add_private_leaves(word))
            expected={frozenset((0,u) for u in e) for e in es}|{frozenset(((0,u),(1,u))) for u in vs}
            assert ee==expected
            assert brute(vv,ee,dict.fromkeys(vv,1))[3]==brute(vs,es,dict.fromkeys(vs,1))[2]
            nleaf+=1
        nwords+=1
    ng=test_reduction()
    print(f'{nwords} words, {ndouble} chord recurrences, {nleaf} private-leaf words, '
          f'{ng} graph residue identities and 3 explicit incidence realizers passed.')


if __name__=='__main__':
    main()
