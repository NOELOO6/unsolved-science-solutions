"""Finite row-partition and truth-assignment checks independent of a join optimizer."""
from itertools import combinations, product


def partitions(rows):
    if rows == 0:
        yield ()
        return
    for p in partitions(rows-1):
        for block in range(max(p,default=-1)+2):
            yield p+(block,)


def degrees(rows, determinants, scope, limit):
    grouped = {}
    for row in rows:
        key=tuple(row[i] for i in determinants)
        grouped.setdefault(key,set()).add(tuple(row[i] for i in scope))
    return all(len(fiber)<=limit for fiber in grouped.values())


def finite_example():
    counts = [0]*4
    for parts in product(partitions(3),repeat=4):
        rows=list(zip(*parts))
        if len(set(rows))!=3:
            continue
        if not all(degrees(rows,(),pair,2) for pair in [(0,2),(1,3),(2,3),(0,1)]):
            continue
        ab, ba = degrees(rows,(0,),(1,),1), degrees(rows,(1,),(0,),1)
        for mask in range(4):
            if (not mask & 1 or ab) and (not mask & 2 or ba):
                counts[mask]+=1
    assert counts[3]==0 and all(counts[j]>0 for j in range(3))
    for N in range(2,10):
        for forward in [True,False]:
            rows=[(a,0,0,b) if forward else (0,a,b,0) for a,b in product(range(N),repeat=2)]
            assert len(set(rows))==N*N
            assert all(degrees(rows,(),p,N) for p in [(0,2),(1,3),(2,3),(0,1)])
            assert degrees(rows,(0,) if forward else (1,),(1,) if forward else (0,),1)
    return counts


def conflict_cost(clauses):
    return min(sum((i,False) in roots and (i,True) in roots for i in range(3))
               for roots in product(*clauses))


def satisfiable(clauses):
    return any(all(any(bits[i]==sign for i,sign in clause) for clause in clauses)
               for bits in product([False,True],repeat=3))


def boolean_examples():
    universe=[tuple(enumerate(bits)) for bits in product([False,True],repeat=3)]
    count=0
    for length in (1,2,3,7,8):
        for formula in combinations(universe,length):
            cost=conflict_cost(formula)
            assert (cost==0)==satisfiable(formula)
            if length==8:
                assert cost==1
            count+=1
    return count


if __name__=='__main__':
    print('Exact three-row pattern counts by FD mask:',finite_example())
    print('Boolean representative-cost checks:',boolean_examples())
