"""Count all strong edge colorings of the nine-vertex gadget and its bridged double."""
from collections import Counter
from itertools import combinations
from math import perm


def conflicts(edges):
    edges = [frozenset(e) for e in edges]
    adj = [set() for _ in edges]
    for i, j in combinations(range(len(edges)), 2):
        if edges[i] & edges[j] or any(e & edges[i] and e & edges[j] for e in edges):
            adj[i].add(j)
            adj[j].add(i)
    return adj


def polynomial(edges):
    """Enumerate independent-set partitions once, introducing labels on first use."""
    adj = conflicts(edges)
    counts = Counter()

    def extend(remaining, blocks):
        if not remaining:
            counts[len(blocks)] += 1
            return
        v = max(remaining, key=lambda w: (sum(bool(adj[w] & b) for b in blocks), len(adj[w]), -w))
        rest = remaining-{v}
        for block in blocks:
            if not adj[v] & block:
                block.add(v)
                extend(rest, blocks)
                block.remove(v)
        extend(rest, blocks+[{v}])

    extend(set(range(len(edges))), [])
    return dict(sorted(counts.items()))


def evaluate(coeffs, colors):
    return sum(c * perm(colors, j) for j, c in coeffs.items())


if __name__ == "__main__":
    gadget = [(start+a, start+b) for start in (0, 3, 6) for a, b in combinations(range(3), 2)]
    gadget += [(0, 3), (1, 6), (4, 7), (5, 8)]
    bare = polynomial(gadget)
    leaf = polynomial(gadget+[(2, 9)])
    assert bare == dict(enumerate((126, 836, 1285, 766, 204, 24, 1), 7))
    assert leaf == dict(enumerate((252, 2634, 5976, 5115, 1990, 372, 32, 1), 7))
    pairs = evaluate(leaf, 7)**2 * perm(4, 2)
    divisor = 7 * perm(6, 2)
    assert pairs % divisor == 0 and pairs//divisor == 92177326080
    print("Bare", tuple(bare.values()), "pendant", tuple(leaf.values()))
    print("Seven-color counts for bare, pendant, and 18-vertex double:",
          evaluate(bare, 7), evaluate(leaf, 7), pairs//divisor)
