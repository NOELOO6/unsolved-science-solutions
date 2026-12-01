"""Construct an optimal-support permutation over a prime field by matroid intersection."""
from collections import deque
from itertools import combinations


def echelon(rows, n, p):
    a = [[x % p for x in v] for v in rows]
    if any(len(v) != n for v in a):
        raise ValueError('inconsistent word length')
    pivots = []
    for j in range(n):
        k = len(pivots)
        idx = next((i for i in range(k, len(a)) if a[i][j]), None)
        if idx is None:
            continue
        a[k], a[idx] = a[idx], a[k]
        v = [x*pow(a[k][j], -1, p) % p for x in a[k]]
        a[k] = v
        for i in range(len(a)):
            if i != k and a[i][j]:
                b = a[i][j]
                a[i] = [(x-b*y) % p for x, y in zip(a[i], v)]
        pivots.append(j)
    return a[:len(pivots)], pivots


def orth(rows, n, p):
    basis, pivots = echelon(rows, n, p)
    result = []
    for j in set(range(n)).difference(pivots):
        v = [0]*n
        v[j] = 1
        for k, row in zip(pivots, basis):
            v[k] = -row[j] % p
        result.append(v)
    return result


def two_spaces(c, d, n, p):
    return orth(orth(c,n,p)+orth(d,n,p), n,p), orth(c+d,n,p)


def common_set(ground, independent, target):
    """Shortest augmenting paths for two independence oracles."""
    chosen = set()
    while len(chosen) < target:
        outside = sorted(ground - chosen)
        parent = {e: None for e in outside if independent(0, chosen | {e})}
        queue = deque(parent)
        while queue:
            e = queue.popleft()
            if e not in chosen and independent(1, chosen | {e}):
                break
            if e in chosen:
                neighbors = (f for f in outside if independent(0, (chosen-{e}) | {f}))
            else:
                neighbors = (f for f in chosen if independent(1, (chosen-{f}) | {e}))
            for f in neighbors:
                if f not in parent:
                    parent[f] = e
                    queue.append(f)
        else:
            return chosen
        while e is not None:
            chosen.symmetric_difference_update({e})
            e = parent[e]
    return chosen


def optimal_swaps(c, d, n, p, loss, allowed=None):
    """Return swaps of second-code columns in application order, or None if infeasible.

    Inputs are row lists, the common length, a prime modulus and a nonnegative target.
    `allowed` optionally specifies the coordinates that may move. Rank need not be full.
    """
    if loss < 0:
        raise ValueError('negative dimension loss')
    if not loss:
        return []
    ground = set(range(n)) if allowed is None else set(allowed)
    if not ground <= set(range(n)):
        raise ValueError('invalid coordinate')
    k, h = two_spaces(c, d, n, p)
    columns = [[[1]+[v[j] for v in rows] for j in range(n)] for rows in (k,h)]
    t = loss+1

    def independent(which, subset):
        data = columns[which]
        return len(echelon([data[i] for i in subset], len(data[0]), p)[1]) == len(subset)

    shared = common_set(ground, independent, t)
    bases = [set(shared), set(shared)]
    for i, basis in enumerate(bases):
        for e in sorted(ground-shared):
            if len(basis) == t:
                break
            if independent(i, basis | {e}):
                basis.add(e)
        if len(basis) < t:
            return None
    support = sorted(bases[0] | bases[1])
    current = [list(v) for v in d]
    plan = []
    for step in range(loss):
        if step:
            k, h = two_spaces(c, current, n, p)
        i,j = next((i,j) for i,j in combinations(support,2)
                   if all(any((v[i]-v[j]) % p for v in rows) for rows in (k,h)))
        plan.append((i,j))
        for v in current:
            v[i],v[j] = v[j],v[i]
    return plan
