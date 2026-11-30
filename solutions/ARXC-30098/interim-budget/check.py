"""Exact BIC/interim-IR optimum, independently of the graph upper bound."""
from itertools import combinations


def maximum_charges(value):
    """value[i][j] is type i's gross utility if it reports j, summed over rivals.

    Each truthful row sum of charges is bounded by value[i][i] and by the
    shortest-path inequalities for misreports. The simultaneous largest
    feasible charges are the distances from the IR source.
    """
    n = len(value)
    p = [value[i][i] for i in range(n)]
    for _ in range(n):
        updated = [min([p[i]] + [p[j] + value[i][i] - value[i][j]
                                  for j in range(n)]) for i in range(n)]
        if updated == p:
            return p
        p = updated
    return None


def solve(n, edges):
    d = len(edges)
    gap = 4*(n+d+1)
    L, H, B = gap, 2*gap-1, 2*gap
    types = [(i,) for i in range(n)] + list(edges)
    utility = [[0] + [(B if len(t) == 1 else L+1) if j in t else 0
                      for j in range(n)] for t in types]
    cost = [[0] + [c]*n for c in (L, H)]
    count = n+d
    cells = [(i, j) for i in range(count) for j in range(2)]
    scores = [[utility[i][o]-cost[j][o] for o in range(n+1)] for i, j in cells]
    remaining = [0]*(len(cells)+1)
    for h in reversed(range(len(cells))):
        remaining[h] = remaining[h+1] + max(scores[h])
    baseline = gap*n+d
    table = [[0, 0] for _ in types]
    best = -1
    tested = 0

    def search(h, welfare):
        nonlocal best, tested
        if welfare+remaining[h] < baseline:
            return
        if h == len(cells):
            tested += 1
            buyer = maximum_charges([[sum(utility[i][outcome] for outcome in row)
                                      for row in table] for i in range(count)])
            seller = maximum_charges([[-sum(cost[j][row[reported]] for row in table)
                                       for reported in range(2)] for j in range(2)])
            if buyer is not None and seller is not None and sum(buyer)+sum(seller) >= 0:
                best = max(best, welfare)
            return
        i, j = cells[h]
        for o, reward in enumerate(scores[h]):
            table[i][j] = o
            search(h+1, welfare+reward)

    search(0, 0)
    independent = max((set(s) for length in range(n+1) for s in combinations(range(n), length)
                       if not any(v in s and w in s for v, w in edges)), key=len)
    assert best == baseline+len(independent)

    # Independently check the strongest (per-profile) requirements on the
    # lower-bound construction. Each cell stores (outcome, buyer-to-seller charge).
    menu = []
    for v in range(n):
        menu.append([(v+1, H), (v+1, H)] if v in independent else [(v+1, L), (0, 0)])
    for edge in edges:
        v = next(v for v in edge if v not in independent)
        menu.append([(v+1, L), (0, 0)])
    for i, j in cells:
        o, p = menu[i][j]
        own, other = utility[i][o]-p, p-cost[j][o]
        assert min(own, other) >= 0
        assert all(utility[i][row[j][0]]-row[j][1] <= own for row in menu)
        assert all(fee-cost[j][outcome] <= other for outcome, fee in menu[i])
    assert sum(utility[i][menu[i][j][0]]-cost[j][menu[i][j][0]] for i, j in cells) == best
    return tested, best


if __name__ == '__main__':
    graphs = [(2, [(0, 1)]), (3, [(0, 1), (1, 2)]), (3, list(combinations(range(3), 2))),
              (4, [(0, 1), (1, 2), (2, 3)]), (4, [(0, 1), (1, 2), (2, 3), (0, 3)])]
    for n, edges in graphs:
        maps, opt = solve(n, edges)
        print(f"n={n}, edges={len(edges)}, all {maps} competitive maps checked, optimum={opt}")
