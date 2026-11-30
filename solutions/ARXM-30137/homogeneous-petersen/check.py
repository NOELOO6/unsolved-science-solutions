"""Small exact certificates for the generalized Petersen classification."""
from collections import Counter
from itertools import permutations, product


def valid_open(cols):
    return (all(a != b for a, b in cols)
            and all(a[0] != b[0] for a, b in zip(cols, cols[1:]))
            and all(a[1] != c[1] for a, c in zip(cols, cols[2:]))
            and all(len({a[0], c[0], b[1]}) == 2 for a, b, c in zip(cols, cols[1:], cols[2:]))
            and all(len({a[1], e[1], c[0]}) == 2 for a, c, e in zip(cols, cols[2:], cols[4:])))


def local_matrix():
    columns = list(permutations(range(3), 2))
    states = [s for s in product(columns, repeat=4) if valid_open(s)]
    return {s: [s[1:]+(a,) for a in columns if valid_open(s+(a,))] for s in states}


def reachable(start, adj):
    todo = [start]
    seen = {start}
    for state in todo:
        for target in adj[state]:
            if target not in seen:
                seen.add(target)
                todo.append(target)
    return seen


def component_polynomial(vertices, adj):
    """Newton identities from traces of powers of the component adjacency matrix."""
    size = len(vertices)
    indices = {s: i for i, s in enumerate(vertices)}
    incoming = [[] for _ in vertices]
    for i, s in enumerate(vertices):
        for t in adj[s]:
            if t in indices:
                incoming[indices[t]].append(i)
    power = [[int(i == j) for j in range(size)] for i in range(size)]
    coeffs, traces = [1], [0]
    for k in range(1, size+1):
        power = [[sum(row[i] for i in pred) for pred in incoming] for row in power]
        traces.append(sum(power[i][i] for i in range(size)))
        numerator = -sum(coeffs[k-j]*traces[j] for j in range(1, k+1))
        assert numerator % k == 0
        coeffs.append(numerator//k)
    return tuple((i, c) for i, c in enumerate(coeffs) if c)


def verify_determinant():
    adj = local_matrix()
    reach = {s: reachable(s, adj) for s in adj}
    components = {frozenset(t for t in reach[s] if s in reach[t]) for s in adj}
    profiles = Counter((len(c), component_polynomial(sorted(c), adj)) for c in components)
    assert profiles == {
        (1, ((0, 1),)): 12,
        (3, ((0, 1), (3, -1))): 4,
        (6, ((0, 1), (6, -1))): 6,
        (24, ((0, 1), (6, -4), (12, -1))): 2,
    }
    assert len(adj) == 108


def cyclic(cols):
    return valid_open(cols + (cols * 2)[:4])


def verify_walks():
    start = ((0, 1), (1, 2), (2, 0), (0, 1))
    walks = {
        3: ((1, 2), (2, 0), (0, 1)),
        8: ((2, 1), (1, 0), (0, 2), (2, 3), (0, 1), (1, 2), (2, 0), (0, 1)),
        10: ((2, 1), (1, 2), (3, 2), (2, 3), (1, 3), (3, 0), (0, 1), (1, 2), (2, 0), (0, 1)),
    }
    for k, walk in walks.items():
        assert len(walk) == k and valid_open(start+walk) and (start+walk)[-4:] == start
    assert cyclic(((0, 1), (1, 0), (2, 0), (0, 2), (3, 1)))
    for n in range(8, 151):
        base = {0: (), 1: walks[10], 2: walks[8]}[n % 3]
        recipe = base + walks[3]*((n-len(base))//3)
        assert len(recipe) == n and cyclic(recipe)


def unrestricted(n):
    """Choose the unique equal pair in each neighborhood. Distinct equality
    classes can be assigned distinct fresh colors when all choices are made."""
    edges = [(i, (i+1) % n) for i in range(n)]
    edges += [(n+i, n+(i+2) % n) for i in range(n)] + [(i, n+i) for i in range(n)]
    neighbors = [[] for _ in range(2*n)]
    for x, y in edges:
        neighbors[x].append(y)
        neighbors[y].append(x)
    visited = 0

    def search(i, classes, unequal):
        nonlocal visited
        visited += 1
        if any(classes[x] == classes[y] for x, y in unequal):
            return False
        if i == 2*n:
            return True
        a, b, c = neighbors[i]
        for x, y, z in ((a, b, c), (a, c, b), (b, c, a)):
            merged = tuple(classes[x] if label == classes[y] else label for label in classes)
            if search(i+1, merged, unequal+[(x, z)]):
                return True
        return False

    return search(0, tuple(range(2*n)), edges), visited


if __name__ == "__main__":
    verify_determinant()
    verify_walks()
    result, nodes = unrestricted(7)
    assert not result and unrestricted(5)[0]
    print(f"All 108 states, 24 component polynomials, constructive walks and "
          f"{nodes} unrestricted-palette search nodes for GP(7,2) checked.")
