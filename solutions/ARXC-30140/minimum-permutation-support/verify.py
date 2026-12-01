"""Compare the support formulas and swap distances with actual coordinate permutations.

Small spaces are stored as bit sets of words. No linear-programming package is required.
"""
from itertools import permutations, product
from construct import optimal_swaps


def check_field(q, n):
    words = list(product(range(q), repeat=n))
    index = {x: i for i, x in enumerate(words)}
    full = (1 << len(words)) - 1
    coordinates = range(n)
    subsets = range(1 << n)
    all_coords = (1 << n) - 1
    unit_perms = list(permutations(coordinates))
    hyperplanes = {sum(1 << j for j, y in enumerate(words)
                       if sum(a*b for a, b in zip(x, y)) % q == 0) for x in words}
    # Every subspace is an intersection of hyperplanes, including the empty intersection.
    spaces = {full}
    for plane in hyperplanes:
        spaces.update([s & plane for s in spaces])
    spaces = sorted(spaces)
    dimension = {q**i: i for i in range(n+1)}

    def dim(s):
        return dimension[s.bit_count()]

    def members(s):
        return (i for i in range(len(words)) if (s >> i) & 1)

    annihilators = [sum(1 << j for j, y in enumerate(words)
                        if sum(a*b for a, b in zip(x, y)) % q == 0) for x in words]
    duals = {}
    for s in spaces:
        d = full
        for i in members(s):
            d &= annihilators[i]
        duals[s] = d
    cost = [1 + (i*3+2) % 7 for i in coordinates]
    costs = [sum(cost[i] for i in coordinates if m >> i & 1) for m in subsets]
    fixed = [sum(1 << j for j, x in enumerate(words)
                 if len({x[i] for i in coordinates if m >> i & 1}) <= 1) for m in subsets]
    rank = {s: [dim(s)-dim(s & fix)+(m != 0) for m, fix in enumerate(fixed)] for s in spaces}
    actions = []
    for perm in unit_perms:
        support = sum(1 << i for i in coordinates if perm[i] != i)
        seen = set()
        cycles = 0
        for a in coordinates:
            if a not in seen:
                cycles += 1
                while a not in seen:
                    seen.add(a)
                    a = perm[a]
        mapping = [1 << index[tuple(x[i] for i in perm)] for x in words]
        images = {s: sum(mapping[i] for i in members(s)) for s in spaces}
        cycle_fixed = sum(1 << i for i, v in enumerate(mapping) if v == 1 << i)
        actions.append((support, n-cycles, cycle_fixed, images))

    frozen = budgets = cycle_tests = calls = 0
    for c in spaces:
        for d in spaces:
            k = c & d
            h = duals[c] & duals[d]
            old = dim(k)
            rk, rh = rank[k], rank[h]
            expected = [max(0, min(a,b)-1) for a,b in zip(rk,rh)]
            record = [0 for _ in subsets]
            optimal = {}
            for support, distance, cycle_fixed, images in actions:
                drop = old - dim(c & images[d])
                saturated = all(dim(s)-dim(s & cycle_fixed) == distance for s in (k,h))
                assert (drop == distance) == saturated
                record[support] = max(record[support], drop)
                if drop >= 0:
                    optimal.setdefault(drop, []).append((support.bit_count(), costs[support], distance))
                if support and rk[support] == rh[support] == support.bit_count():
                    assert drop == distance
                    cycle_tests += 1
            for i in coordinates:
                for m in subsets:
                    if (m >> i) & 1:
                        record[m] = max(record[m], record[m ^ (1 << i)])
            assert record == expected
            frozen += len(fixed)
            for r in range(1, expected[all_coords]+1):
                t = r+1
                common = max(m.bit_count() for m in subsets if m.bit_count() <= t
                             and rk[m] == rh[m] == m.bit_count())
                min_card = 2*t-common
                min_cost = min(costs[m] for m in subsets if min(rk[m],rh[m]) >= t)
                obs = optimal[r]
                assert min(x[0] for x in obs) == min_card
                assert min(x[1] for x in obs) == min_cost
                assert any(size == min_card and dist == r for size, _, dist in obs)
                assert any(w == min_cost and dist == r for _, w, dist in obs)
                if (c+d) % 17 == 0:
                    rows = lambda s: [words[i] for i in members(s)]
                    plan = optimal_swaps(rows(c),rows(d),n,q,r)
                    assert plan is not None and len(plan) == r
                    perm = list(coordinates)
                    for i,j in plan:
                        perm[i],perm[j] = perm[j],perm[i]
                    resulting = sum(1 << index[tuple(words[a][i] for i in perm)] for a in members(d))
                    assert old-dim(c & resulting) == r
                    assert sum(i != v for i,v in enumerate(perm)) == min_card
                    calls += 1
                budgets += 1
    print(f'F_{q}^{n}: {len(spaces)**2} ordered pairs, {frozen} frozen-set optima, '
          f'{budgets} positive budgets, {cycle_tests} independent-support permutations, '
          f'{len(actions)*len(spaces)**2} exact cycle tests, {calls} constructed optima')


if __name__ == '__main__':
    for q,n in [(2,4), (3,3), (5,3)]:
        check_field(q,n)
