"""Reproduce the two-word constructions and check their congruences."""
from itertools import permutations, product


def visibility(word):
    points = list(enumerate(word))
    arrows = {i: set() for i, _ in points}
    for x, y in points:
        nw = [(a, b) for a, b in points if a < x and b > y]
        se = [(a, b) for a, b in points if a > x and b < y]
        if not (nw and se):
            continue
        arrows[x].update(a for a, b in nw if not any(a < c <= x and d > b for c, d in points))
        arrows[x].update(a for a, b in se if not any(b < d <= y and c > a for c, d in points))
    return arrows


def reachable(arrows):
    result = {i: ancestors | {i} for i, ancestors in arrows.items()}
    for mid in result:
        for i in result:
            if mid in result[i]:
                result[i].update(result[mid])
    return result


def direct_congruences(word):
    """Compute each principal congruence in the actual lattice operation tables."""
    n = len(word)
    closed = sorted({
        sum(1 << x for x, y in enumerate(word) if x >= a and y >= b)
        for a in range(n+1) for b in range(n+1)
    })
    index = {s: i for i, s in enumerate(closed)}

    def closure(s):
        return min((v for v in closed if s & v == s), key=int.bit_count)

    meet = [[index[a & b] for b in closed] for a in closed]
    join = [[index[closure(a | b)] for b in closed] for a in closed]
    pairs = []
    for q in range(n):
        j = closure(1 << q)
        pairs.append((index[j], index[j ^ (1 << q)]))

    def principal(first):
        parent = list(range(len(closed)))

        def rep(k):
            while parent[k] != k:
                k = parent[k]
            return k

        todo = [first]
        while todo:
            i, j = todo.pop()
            u, v = rep(i), rep(j)
            if u != v:
                parent[u] = v
                for table in (meet, join):
                    todo.extend(zip(table[i], table[j]))
        return {p for p, (a, b) in enumerate(pairs) if rep(a) == rep(b)}

    forced_by = [principal(pair) for pair in pairs]
    return len(closed), {p: {q for q in range(n) if p in forced_by[q]} for p in range(n)}


def graph_words(r, s, multiplicities):
    rows = [('A', i) for i in range(r)]
    cols = [('B', j) for j in range(s)]
    edges = [(i, j, k) for i in range(r) for j in range(s) for k in range(multiplicities[i*s+j])]
    first = [x for i, a in enumerate(rows) for x in [a, *(e for e in edges if e[0] == i)]] + cols
    second = [x for j, b in enumerate(cols) for x in [b, *(e for e in edges if e[1] == j)]] + rows
    rank = {label: i for i, label in enumerate(second)}
    expected = {p: set() for p in range(len(first))}
    indices = {label: i for i, label in enumerate(first)}
    for e in edges:
        expected[indices[e]] = {indices[rows[e[0]]], indices[cols[e[1]]]}
    return tuple(rank[label] for label in first), expected


def anchored(core):
    return (len(core)+1, *(x+1 for x in core), 0)


def test_component_obstruction(core):
    full = reachable(visibility(anchored(core)))
    k = len(core)
    up = {frozenset(full[i] - {0, k+1}) for i in range(1, k+1)}
    # Strict order of upper cones is reverse inclusion.
    greatest = [q for q in up if not any(r < q for r in up)]
    assert all(sum(r <= q for r in greatest) == 1 for q in up)


def check_star_forests(sizes):
    core = []
    groups = []
    for leaves in sizes:
        start = len(core)
        if leaves:
            core.extend([*(start+i+1 for i in range(leaves)), start+leaves+1, start])
            groups.append((list(range(start+1, start+leaves+1)), {start+leaves+1, start+leaves+2}))
        else:
            core.append(start)
            groups.append(([], {start+1}))
    points = anchored(core)
    up = reachable(visibility(points))
    hats = {0, len(points)-1}
    for leaves, root in groups:
        for r in root:
            assert up[r] == hats | root
        for leaf in leaves:
            assert up[leaf] == hats | root | {leaf}


if __name__ == '__main__':
    direct = 0
    for n in range(1, 6):
        for word in permutations(range(n)):
            size, intrinsic = direct_congruences(word)
            assert reachable(visibility(word)) == intrinsic
            inversions = sum(a > b for i, a in enumerate(word) for b in word[i+1:])
            assert size == 1+n+inversions
            direct += 1
    example = (4, 1, 3, 0, 2)
    size, up = direct_congruences(example)
    assert size == 13 and up == {0:{0}, 1:{0,1,3}, 2:{0,2,4}, 3:{3}, 4:{4}}
    assert sum(all(not(mask >> q & 1) or mask >> p & 1 for p in up for q in up[p])
               for mask in range(32)) == 13
    for m in product(range(3), repeat=4):
        word, expected = graph_words(2, 2, m)
        assert visibility(word) == expected
    cores = 0
    for n in range(7):
        for core in permutations(range(n)):
            test_component_obstruction(core)
            cores += 1
    for sizes in product(range(4), repeat=3):
        check_star_forests(sizes)
    print(f'{direct} complete operation-table tests; 81 multigraphs; {cores} patch cores; 64 star forests passed')
