"""Reconstruct the two #724 tilings and verify the single-edge gluing."""
from collections import Counter
from itertools import combinations
import json
from pathlib import Path

steps = ((1,0),(0,1),(-1,1),(-1,0),(0,-1),(1,-1))
region = {tuple(p) for p in json.loads(Path(__file__).with_name('chamber.json').read_text())['cells']}


def neighbors(p):
    x,y=p
    return {(x+i,y+j) for i,j in steps}


def legal(tile):
    a,b,c = tile
    if b in neighbors(a) and c in neighbors(a) and c in neighbors(b):
        return True
    for i,p in enumerate(tile):
        u,v=tile[i-2],tile[i-1]
        if u in neighbors(p) and 2*p[0]==u[0]+v[0] and 2*p[1]==u[1]+v[1]:
            return True
    return False


def tilings(reg):
    by_cell={p:[] for p in reg}
    for t in combinations(sorted(reg),3):
        if legal(t):
            for p in t:
                by_cell[p].append(frozenset(t))
    def visit(free):
        if not free:
            yield frozenset()
            return
        choices=min(([t for t in by_cell[p] if t<=free] for p in free),key=len)
        for t in choices:
            for rest in visit(free-t):
                yield rest|{t}
    return list(visit(reg))


def connected(reg):
    if not reg:
        return True
    todo=[next(iter(reg))]
    seen=set(todo)
    while todo:
        new=(neighbors(todo.pop())&reg)-seen
        todo.extend(new)
        seen.update(new)
    return seen==reg


def disk(reg):
    hull={(x,y) for x in range(min(x for x,y in reg)-1,max(x for x,y in reg)+2)
                 for y in range(min(y for x,y in reg)-1,max(y for x,y in reg)+2)}
    return connected(reg) and connected(hull-reg)


if __name__ == '__main__':
    a,b=tilings(region)
    assert len(region)==36 and not (a&b) and len(a)==len(b)==12 and disk(region)
    second={(x+8,y-3) for x,y in region}
    bridges={(p,q) for p in region for q in neighbors(p)&second}
    assert bridges=={((3,-1),(4,-1))} and disk(region|second)
    print('36 cells, two disjoint 12-tile covers, and a single joining edge')
