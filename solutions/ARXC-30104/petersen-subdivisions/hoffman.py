"""Enumerate uniform solutions and check the six-cycle Gram matrix of Hoffman–Singleton."""
import argparse
from itertools import combinations


def uniform_length(diameter):
    """Return the unique segment length in the bounded system, or None."""
    return (diameter + 1) // 3 if diameter >= 2 and diameter % 6 == 2 else None


def coordinate_graph():
    def vertex(layer, row, column):
        return 25 * layer + 5 * row + column % 5

    edges = set()
    for i in range(5):
        for j in range(5):
            for layer, step in [(0, 1), (1, 2)]:
                u, v = vertex(layer, i, j), vertex(layer, i, j + step)
                edges.add(tuple(sorted((u, v))))
            for k in range(5):
                edges.add((vertex(0, i, j), vertex(1, k, i * k + j)))
    return sorted(edges)


def six_cycles(adjacency):
    def extend(vertices, segments):
        for w, edge in adjacency[vertices[-1]]:
            if len(vertices) == 6:
                if w == vertices[0] and vertices[1] < vertices[-1]:
                    yield segments + [edge]
            elif w > vertices[0] and w not in vertices:
                yield from extend(vertices + [w], segments + [edge])

    for root in range(len(adjacency)):
        yield from extend([root], [])


def check_gram():
    edges = coordinate_graph()
    assert len(edges) == 175
    adjacency = [[] for _ in range(50)]
    for e, (u, v) in enumerate(edges):
        adjacency[u].append((v, e))
        adjacency[v].append((u, e))
    neighbors = [{w for w, _ in row} for row in adjacency]
    assert all(len(n) == 7 for n in neighbors)
    for u, v in combinations(range(50), 2):
        assert len(neighbors[u] & neighbors[v]) == int(v not in neighbors[u])

    gram = [[0] * len(edges) for _ in edges]
    count = 0
    for cycle in six_cycles(adjacency):
        count += 1
        for e in cycle:
            for f in cycle:
                gram[e][f] += 1
    assert count == 5250
    for e, (a, b) in enumerate(edges):
        for f, (c, d) in enumerate(edges):
            if e == f:
                expected = 180
            elif a in (c, d) or b in (c, d):
                expected = 30
            elif {c, d} & (neighbors[a] | neighbors[b]):
                expected = 5
            else:
                expected = 2
            assert gram[e][f] == expected, (e, f, gram[e][f], expected)
    print(f'Checked {count} simple six-cycles and all {len(edges)**2} Gram entries.')


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('diameter', type=int, nargs='?')
    parser.add_argument('--check', action='store_true')
    args = parser.parse_args()
    if args.diameter is None and not args.check:
        parser.error('supply a diameter or --check')
    if args.check:
        check_gram()
    if args.diameter is not None:
        length = uniform_length(args.diameter)
        print('No positive solution.' if length is None else f'One solution: length {length} on every edge.')
