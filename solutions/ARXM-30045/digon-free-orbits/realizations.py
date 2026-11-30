"""Exact finite checks of the row families underlying the Euclidean classification."""
from itertools import permutations, product
from math import factorial


def rank(rows):
    pivots = {}
    for x in rows:
        while x and x.bit_length() in pivots:
            x ^= pivots[x.bit_length()]
        if x:
            pivots[x.bit_length()] = x
    return len(pivots)


def remap(x, perm):
    return sum(1 << perm[i] for i in range(len(perm)) if x & (1 << i))


def check():
    count = 0
    for d in [5,6,7]:
        w = (1 << (d-1))-1
        # Every row family is invariant under the point stabilizer. Inspect
        # its d cosets via the transpositions swapping coordinate i with d.
        reps = []
        for i in range(d):
            p = list(range(d))
            p[i], p[-1] = p[-1], p[i]
            reps.append(p)
        for t,c,s,u in product(range(2),repeat=4):
            rows = [(1<<i) ^ (t*w) ^ (c<<(d-1)) for i in range(d-1)]
            rows.append((s*w) ^ (u<<(d-1)))
            condition = (u*(1+t*(d-1))+c*s*(d-1)) % 2
            assert condition == (rank(rows) == d)
            if not condition:
                continue
            for last_weight in [1,2]:
                weighted = sorted(zip(rows,[1]*(d-1)+[last_weight]))
                def fixed(p):
                    return sorted((remap(b,p),a) for b,a in weighted) == weighted
                index = d//sum(fixed(p) for p in reps)
                assert index in [1,d]
                if d == 5:
                    assert index*sum(fixed(p) for p in permutations(range(d))) == factorial(d)
                count += 1
        comp = [((1<<d)-1) ^ (1<<i) for i in range(d)]
        assert (rank(comp) == d) == (d%2 == 0)
    print(f"{count} weighted binary choices checked across d=5,6,7.")


if __name__ == "__main__":
    check()
