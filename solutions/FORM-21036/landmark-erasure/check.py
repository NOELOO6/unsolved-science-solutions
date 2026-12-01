"""Cross-check class-specific formulas against ordinary shortest paths."""
from fractions import Fraction
from itertools import combinations, product
from random import Random
from landmarks import (brute_curve, cube_best, cycle_curve, distinguishing_masks,
                       grid_best, grid_cuts, installed_reliability, tree_curve)


def graph(n,edges):
    rows = [[] for _ in range(n)]
    for u,v in edges:
        rows[u].append(v)
        rows[v].append(u)
    return rows


def tree(code):
    n = len(code)+2
    degree = [1]*n
    for v in code:
        degree[v] += 1
    edges = []
    for v in code:
        u = next(i for i,d in enumerate(degree) if d==1)
        edges.append((u,v))
        degree[u] -= 1
        degree[v] -= 1
    edges.append(tuple(i for i,d in enumerate(degree) if d==1))
    return graph(n,edges)


def grid(m,n):
    edges = [(i*n+j,(i+1)*n+j) for i in range(m-1) for j in range(n)]
    edges += [(i*n+j,i*n+j+1) for i in range(m) for j in range(n-1)]
    return graph(m*n,edges)


def minimal(cuts):
    return {c for c in cuts if not any(d!=c and d&c==d for d in cuts)}


def main():
    probs = [Fraction(0),Fraction(1,3),Fraction(1,2),Fraction(4,5)]
    trees = [graph(1,[])]
    for n in range(2,6):
        trees.extend(tree(c) for c in product(range(n),repeat=n-2))
    rng = Random(21036)
    for n in range(6,11):
        trees.extend(tree([rng.randrange(n) for _ in range(n-2)]) for _ in range(8))
    # Three distinct branch points with capped terminal legs.
    trees.append(graph(13,[(0,1),(1,2),(0,3),(0,4),(1,5),(2,6),(2,7),
                           (3,8),(8,9),(4,10),(6,11),(7,12)]))
    budget_checks = 0
    for adj in trees:
        cuts = distinguishing_masks(adj)
        for q in probs:
            assert tree_curve(adj,q)==brute_curve(len(adj),cuts,q)
            budget_checks += len(adj)+1
    for n in range(3,13):
        adj = graph(n,[(i,(i+1)%n) for i in range(n)])
        for q in probs:
            assert cycle_curve(n,q)==brute_curve(n,distinguishing_masks(adj),q)
    grid_count = 0
    for m in range(2,9):
        for n in range(m,10):
            assert minimal(distinguishing_masks(grid(m,n)))==minimal(grid_cuts(m,n))
            grid_count += 1
    q = Fraction(1,2)
    for m,n in [(2,3),(2,7),(3,3),(3,4)]:
        expected = brute_curve(m*n,distinguishing_masks(grid(m,n)),q)
        for k in range(min(m*n,4)+1):
            assert grid_best(m,n,k,q)==expected[k]
    # Compress a widely spaced order type and compare every survivor set.
    xs = [0,4,8,11]
    ys = [0,3,7,9,13]
    pts = [(0,13),(4,3),(8,7),(11,0),(4,9)]
    cuts = grid_cuts(12,14)
    shrunk = grid_cuts(len(xs),len(ys))
    for k in range(6):
        for sub in combinations(pts,k):
            a = [x*14+y for x,y in sub]
            b = [xs.index(x)*len(ys)+ys.index(y) for x,y in sub]
            assert installed_reliability(a,cuts,q)==installed_reliability(b,shrunk,q)
    cube_checks = 0
    for d in range(1,5):
        n = 1<<d
        adj = graph(n,[(i,i^(1<<j)) for i in range(n) for j in range(d) if i>>j & 1])
        cuts = distinguishing_masks(adj)
        for q in probs[1:3]:
            expected = brute_curve(n,cuts,q)
            for k in range(min(n,4)+1):
                assert cube_best(d,k,q)==expected[k]
                cube_checks += 1
    print(len(trees),'trees;',budget_checks,'exact tree budget checks; 40 cycle curves;',
          grid_count,'grid bisector families;',cube_checks,'cube budget checks.')


if __name__ == '__main__':
    main()
