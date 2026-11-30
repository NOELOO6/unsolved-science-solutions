"""Finite certificates completing the k=1,3,4 homogeneous classifications."""
from itertools import permutations


def build(step, palette):
    columns = list(permutations(range(palette), 2))

    def append(s, e):
        if s and s[-1][0] == e[0] or len(s) >= step and s[-step][1] == e[1]:
            return False
        if len(s) >= 2 and len({s[-2][0], e[0], s[-1][1]}) != 2:
            return False
        return len(s) < 2*step or len({s[-2*step][1], e[1], s[-step][0]}) == 2

    windows = [()]
    for _ in range(2*step):
        windows = [s+(e,) for s in windows for e in columns if append(s, e)]
    ids = {s: i for i, s in enumerate(windows)}
    adj = [[ids[s[1:]+(e,)] for e in columns if append(s, e)] for s in windows]
    return windows, adj


def visits(adj, start, horizon):
    active = {start}
    lengths = set()
    for n in range(1, horizon+1):
        active = {v for u in active for v in adj[u]}
        if start in active:
            lengths.add(n)
    return lengths


def cyclic_word(step, word):
    cols = [tuple(map(int, x)) for x in word.split()]
    size = len(cols)
    for i, (a, b) in enumerate(cols):
        left, right = cols[(i-1) % size][0], cols[(i+1) % size][0]
        near, far = cols[(i-step) % size][1], cols[(i+step) % size][1]
        assert a != b and a != left and b != near
        assert len({left, right, b}) == len({near, far, a}) == 2


def norm_lengths(windows, adj, horizon):
    # Rename colors on the first spoke to (0,1).
    result = set()
    for i, s in enumerate(windows):
        if s[0] == (0, 1):
            result.update(visits(adj, i, horizon))
    return result


def verify():
    windows, adj = build(1, 3)
    assert len(adj) == 18
    assert all(len(succ) <= 1 for succ in adj)
    for i, succ in enumerate(adj):
        if succ:
            assert visits(adj, i, 3) == {3}
    windows, adj = build(1, 4)
    start = windows.index(((0, 1), (1, 2)))
    assert {3, 4, 5} <= visits(adj, start, 5)

    windows, adj = build(3, 3)
    assert len(adj) == 522
    assert set(range(9, 15)) <= norm_lengths(windows, adj, 14)
    assert 8 not in norm_lengths(windows, adj, 8)
    base = windows.index(((0, 1), (1, 0), (2, 0), (0, 2), (1, 2), (0, 1)))
    assert {10, *range(15, 25)} <= visits(adj, base, 24)
    cyclic_word(3, "01 12 02 10 23 13 23 30")

    windows, adj = build(4, 3)
    assert len(adj) == 3408
    assert {10, 11, 13} <= visits(adj, 38, 13)
    # The order of state 38 is fixed by the lexicographic column enumeration.
    all_lengths = norm_lengths(windows, adj, 38)
    assert set(range(9, 39))-all_lengths == {14, 16, 17, 28}
    semigroup = {0}
    for i in range(49):
        if i in semigroup:
            semigroup.update(i+j for j in (10, 11, 13))
    assert set(range(39, 49)) <= semigroup
    for target, word in {
        14: "01 12 02 12 02 10 23 13 20 01 10 21 03 23",
        16: "01 12 02 12 02 10 21 01 10 31 23 10 02 10 31 23",
        17: "01 12 02 12 02 10 20 01 10 21 03 32 01 30 21 31 23",
        28: "01 12 02 12 02 10 20 01 10 21 01 10 21 02 12 02 10 20 03 21 13 23 12 03 10 20 13 20",
    }.items():
        assert len(word.split()) == target
        cyclic_word(4, word)


if __name__ == "__main__":
    verify()
    print("All-period proofs for steps 1, 3 and 4 checked.")
