"""All single-tile occurrence counts from forward and backward frontier weights."""
from collections import Counter
from functools import lru_cache
from benzel import indexed


def marginals(k,fixed=False):
    cells,tiles=indexed(k,fixed)
    starts=[[] for p in cells]
    for number,(i,j,h) in enumerate(tiles):
        starts[i].append((number,1 | 1<<(j-i) | 1<<(h-i)))

    def edges(i,mask):
        if mask & 1:
            yield None,mask>>1
        else:
            for tile,occupies in starts[i]:
                if not (occupies & mask):
                    yield tile,(occupies|mask)>>1

    @lru_cache(None)
    def suffix(i,mask):
        if i==len(cells):
            return int(mask==0)
        return sum(suffix(i+1,b) for _,b in edges(i,mask))

    total=suffix(0,0)
    before={0:1}
    occurrences=[0]*len(tiles)
    for i in range(len(cells)):
        after=Counter()
        for mask,w in before.items():
            for tile,b in edges(i,mask):
                ways=suffix(i+1,b)
                if ways:
                    after[b]+=w
                    if tile is not None:
                        occurrences[tile]+=w*ways
        before=after
    assert before=={0:total} and sum(occurrences)==total*len(cells)//3
    return total,occurrences


if __name__=='__main__':
    for k in (2,3):
        total,counts=marginals(k)
        print('k',k,'forced',counts.count(total),'unusable',counts.count(0),
              'largest proper frequency',max(x for x in counts if x<total))
        if k==3:
            assert 42587 in counts
