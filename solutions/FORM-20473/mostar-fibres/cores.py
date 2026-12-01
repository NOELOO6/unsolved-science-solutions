"""Enumerate every suppressed core of a fixed rank by vertex splitting."""
from itertools import combinations, permutations, product
from collections import defaultdict
import argparse

def degrees(core):
    out=[0]*(max(max(e) for e in core)+1)
    for i,j in core:
        out[i]+=1
        out[j]+=1
    return out

def canonical(core):
    cells=defaultdict(list)
    for v,d in enumerate(degrees(core)):
        cells[d].append(v)
    order=[cells[d] for d in sorted(cells)]
    best=None
    for blocks in product(*(permutations(g) for g in order)):
        relabel={v:i for i,v in enumerate(v for group in blocks for v in group)}
        key=tuple(sorted(tuple(sorted((relabel[x],relabel[y]))) for x,y in core))
        if best is None or key<best:
            best=key
    return best

def kernels(rank):
    if rank<2:
        raise ValueError('the kernel theorem requires rank at least two')
    frontier={((0,0),)*rank}
    while frontier:
        yield from sorted(frontier)
        nxt=set()
        for core in frontier:
            ds=degrees(core)
            for v,d in enumerate(ds):
                half=[(i,j) for i,e in enumerate(core) for j in (0,1) if e[j]==v]
                # Keep the first halfedge on v to quotient swap of the two new vertices.
                for k in range(2,d-1):
                    for moved in combinations(half[1:],k):
                        moved=set(moved)
                        split=[tuple(len(ds) if (a,b) in moved else x
                               for b,x in enumerate(e)) for a,e in enumerate(core)]
                        nxt.add(canonical(split+[(v,len(ds))]))
        frontier=nxt

def two_connected(core):
    # For rank >= 2 a loop in a suppressed core gives a cut vertex.
    if any(a==b for a,b in core):
        return False
    nodes=set(range(len(degrees(core))))
    for cut in nodes:
        left=nodes-{cut}
        if not left:
            return False
        reached={min(left)}
        for _ in left:
            for a,b in core:
                if cut not in (a,b) and (a in reached or b in reached):
                    reached.update((a,b))
        if left!=reached:
            return False
    return True

if __name__=='__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('rank',type=int)
    p.add_argument('--two-connected',action='store_true')
    args=p.parse_args()
    for core in kernels(args.rank):
        if not args.two_connected or two_connected(core):
            print(','.join(f'{a}-{b}' for a,b in core))
