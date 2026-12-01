"""Finite rooted realizations and the obstruction for a prescribed linear order."""
from itertools import product, combinations_with_replacement
from fractions import Fraction


def depths(table,root):
    times = []
    for x in range(len(table)):
        seen = set()
        while x!=root and x not in seen:
            seen.add(x)
            x = table[x]
        if x!=root:
            return []
        times.append(len(seen))
    return times


def realize(table,ds):
    # Within each depth level, compare parent ranks before comparing vertex names.
    rank = {0:0}
    levels = [[0]]
    for depth in range(1,max(ds)+1):
        layer = sorted((x for x,t in enumerate(ds) if t==depth),key=lambda x:(rank[table[x]],x))
        rank.update((x,i) for i,x in enumerate(layer))
        levels.append(layer)
    order = [x for layer in reversed(levels) for x in layer]
    pos = {x:i for i,x in enumerate(order)}
    assert all(pos[table[x]]<=pos[table[y]] for x,y in zip(order,order[1:]))
    weight = [0 if d==0 else Fraction(1,2)**(max(ds)-d) for d in ds]
    def distance(x,y):
        return max(weight[x],weight[y]) if x!=y else 0
    for x in range(len(ds)):
        for y in range(len(ds)):
            assert 2*distance(table[x],table[y])<=distance(x,y)
    assert order[-1]==0


def main():
    rooted = prescribed = 0
    for n in range(1,7):
        for parents in product(range(n),repeat=n-1):
            table = (0,)+parents
            ds = depths(table,0)
            if ds:
                realize(table,ds)
                rooted += 1
        for table in combinations_with_replacement(range(n),n):
            roots = [x for x,v in enumerate(table) if x==v]
            for p in roots:
                ds = depths(table,p)
                # With the fixed, finite linear order the cofinal-cut condition
                # is equivalent to strict motion toward the unique fixed point.
                moving = all(table[x]>x for x in range(p)) and all(table[x]<x for x in range(p+1,n))
                assert bool(ds)==moving
                prescribed += 1
    print(f"{rooted} rooted maps realized and {prescribed} prescribed-order cases checked.")


if __name__=="__main__":
    main()
