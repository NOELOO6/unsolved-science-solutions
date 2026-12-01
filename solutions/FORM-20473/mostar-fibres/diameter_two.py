"""Enumerate the complete diameter-at-most-two spectrum at cycle rank four."""
from collections import defaultdict
from itertools import combinations
from cores import kernels, degrees
from verify import subdivide

def diameter_two_value(n, edges):
    neighbors=[1<<i for i in range(n)]
    for i,j in edges:
        if i==j or neighbors[i] & 1<<j:
            return None
        neighbors[i]|=1<<j
        neighbors[j]|=1<<i
    full=(1<<n)-1
    for i,adj in enumerate(neighbors):
        reach=adj
        for j in range(n):
            if adj & 1<<j:
                reach |= neighbors[j]
        if reach!=full:
            return None
    ds=[m.bit_count()-1 for m in neighbors]
    return sum(abs(ds[i]-ds[j]) for i,j in edges)

def compositions(total, size):
    if size==1:
        yield (total,)
        return
    for first in range(total+1):
        for rest in compositions(total-first,size-1):
            yield (first,)+rest

def cone_offsets():
    offsets=defaultdict(set)
    for es in combinations(combinations(range(8),2),4):
        ds=[0]*8
        for i,j in es:
            ds[i]+=1
            ds[j]+=1
        used=sum(d>0 for d in ds)
        offsets[used].add(sum(abs(ds[i]-ds[j]) for i,j in es))
    return offsets

def rank_four():
    by_n=defaultdict(set)
    for h,rs in cone_offsets().items():
        for s in range(h,11):
            by_n[s+1].update(s*(s-1)-8+r for r in rs)
    for core in kernels(4):
        b=len(degrees(core))
        cap=min(11,13-b)
        for n in range(b,cap+1):
            for extra in compositions(n-b,len(core)):
                lens=[x+1 for x in extra]
                if any(i==j and k<3 for (i,j),k in zip(core,lens)):
                    continue
                count,edges=subdivide(core,lens)
                val=diameter_two_value(count,edges)
                if val is not None:
                    by_n[n].add(val)
    return by_n

if __name__=='__main__':
    print('Cone offsets by occupied vertices:',dict(sorted(cone_offsets().items())))
    for n,vals in sorted(rank_four().items()):
        if vals:
            print(n, sorted(vals))
