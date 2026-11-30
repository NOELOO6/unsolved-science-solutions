"""Exact verification of the poset protocol and independent controller synthesis on small graphs."""
from functools import cache
from itertools import permutations


def closure(n, pairs):
    reach = list(pairs)
    for middle in range(n):
        for source in range(n):
            if reach[source] & (1 << middle):
                reach[source] |= reach[middle]
    return tuple(reach)


def exchange(state, i, j):
    updated = list(state)
    updated[i] = updated[j] = state[i] | state[j]
    return tuple(updated)


def poset_check(above):
    n = len(above)
    initial = tuple(1 << i for i in range(n))
    full = (1 << n) - 1
    states, seen = [initial], {initial}
    used = set()
    for state in states:
        enabled = []
        for i, j in permutations(range(n), 2):
            required = above[i] | above[j]
            if state[i] & (1 << j) or required & ~state[i]:
                continue
            enabled.append((i, j))
            used.add((i, j))
            successor = exchange(state, i, j)
            assert successor[i] != state[i]
            if successor not in seen:
                seen.add(successor)
                states.append(successor)
        if not enabled:
            assert all(s == full for s in state)
    allowed = {(i, j) for i, j in permutations(range(n), 2) if not above[i] & (1 << j)}
    assert used == allowed
    return len(seen)


def synthesize(n, arcs):
    """Search all secret-set-dependent guards without using the poset characterization."""
    initial = tuple(1 << i for i in range(n))
    full = (1 << n) - 1

    @cache
    def actions(state):
        return {(i, state[i], j): (None if state[j] & ~state[i] == 0 else exchange(state, i, j))
                for i, j in arcs}

    def search(rules):
        states, seen = [initial], {initial}
        deadlocks = []
        forbidden = set()
        for state in states:
            table = actions(state)
            forbidden.update(action for action, outcome in table.items() if outcome is None)
            enabled = rules & table.keys()
            for action in enabled:
                child = table[action]
                if child is None:
                    return False
                if child not in seen:
                    states.append(child)
                    seen.add(child)
            if not enabled and any(s != full for s in state):
                deadlocks.append(state)
        if not deadlocks:
            return True
        options = min((actions(state).keys() - forbidden for state in deadlocks), key=len)
        return any(search(rules | {action}) for action in sorted(options))

    return search(frozenset())


def check(n):
    arcs = tuple(permutations(range(n), 2))
    posets = set()
    feasible = 0
    for mask in range(1 << len(arcs)):
        missing = [0] * n
        for k, (i, j) in enumerate(arcs):
            if mask & (1 << k):
                missing[i] |= 1 << j
        reach = closure(n, missing)
        if any(reach[i] & (1 << i) for i in range(n)):
            continue
        feasible += 1
        posets.add(reach)
    states = sum(poset_check(poset) for poset in posets)
    for length in range(2, n + 1):
        cycle = {(i, (i + 1) % length) for i in range(length)}
        assert not synthesize(n, set(arcs) - cycle)
    print(f'n={n}: {feasible} feasible labelled digraphs / {1 << len(arcs)}; '
          f'{len(posets)} exact active graphs; {states} reachable protocol states; '
          f'{max(0,n-1)} maximal obstructions independently unsynthesizable.')


if __name__ == '__main__':
    for size in range(1, 5):
        check(size)
