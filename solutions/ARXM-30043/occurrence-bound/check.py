"""Recompute the pattern interval from its ordinary, uncolored endpoints."""
from collections import Counter
from functools import cache
from itertools import combinations

LOW = (6, 2, 5, 1, 3, 4)
HIGH = (14, 5, 2, 8, 11, 7, 9, 10, 3, 12, 1, 6, 13, 4)


def standardize(values):
    ranks = {x: i+1 for i, x in enumerate(sorted(values))}
    return tuple(ranks[x] for x in values)


def occurrences(small, large):
    return [idx for idx in combinations(range(len(large)), len(small))
            if standardize([large[i] for i in idx]) == small]


@cache
def children(word):
    return {standardize(word[:j]+word[j+1:]) for j in range(len(word))}


def enumerate_interval(low, high):
    # Find *all* deletions above low bottom-up, contracting identical patterns.
    # This is independent of the anchor mask recurrence in the Lean artifact.
    above = {high}
    levels = [{high}]
    for _ in range(len(high)-len(low)):
        levels.append(set.union(*(children(p) for p in levels[-1])))
    smaller = {}
    mu = {}
    for level in reversed(levels):
        for p in sorted(level):
            if p == low:
                smaller[p], mu[p] = set(), 1
                continue
            eligible = [q for q in children(p) if q in mu]
            if eligible:
                smaller[p] = set(eligible).union(*(smaller[q] for q in eligible))
                mu[p] = -sum(mu[q] for q in smaller[p])
    return mu, smaller


def main():
    matches = occurrences(LOW, HIGH)
    assert matches == [(0, 3, 4, 5, 6, 7)]
    mu, below = enumerate_interval(LOW, HIGH)
    counts = sorted(Counter(len(p)-len(LOW) for p in mu).items())
    totals = [sum(v for p, v in mu.items() if len(p) == len(LOW)+j) for j in range(9)]
    assert mu[HIGH] == 3 and sum(totals) == 0
    assert all(p[0] == len(p) for p in mu)
    # Reproduce the previously accepted nonpurity witness (PR #618).
    prior, prior_below = enumerate_interval((1,), (2,3,5,1,6,7,4))
    a = [(1,), (1,2), (1,3,2), (1,3,4,2), (2,3,1,5,6,4), (2,3,5,1,6,7,4)]
    b = [(1,), (1,2), (1,3,2), (1,3,4,2), (3,1,4,5,2), (2,4,1,5,6,3), (2,3,5,1,6,7,4)]
    for chain in [a, b]:
        for x, y in zip(chain, chain[1:]):
            assert prior[x] and prior[y] and x in prior_below[y]
            assert not any(prior[z] and x in prior_below[z] for z in prior_below[y])
    print("Occurrences:", matches, "(zero-based)")
    print("Rank sizes:", [n for j, n in counts])
    print("Rank sums of Möbius values:", totals)
    print("Interval size:", len(mu), "top Möbius value:", mu[HIGH])
    print("Earlier §5.2 nonpurity certificate reproduced independently.")


if __name__ == "__main__":
    main()
