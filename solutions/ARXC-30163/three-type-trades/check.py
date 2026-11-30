"""Check the voting game using all coalition types and exact integer trades."""
from itertools import product


def prefixes(z):
    a, b, c = z
    return a, a + b, a + b + c


def dominates(x, y):
    return all(a >= b for a, b in zip(prefixes(x), prefixes(y)))


def weak_moves(z, caps):
    for i, count in enumerate(z):
        if not count:
            continue
        smaller = list(z)
        smaller[i] -= 1
        yield tuple(smaller)
        for j in range(i + 1, len(z)):
            if z[j] < caps[j]:
                swapped = smaller.copy()
                swapped[j] += 1
                yield tuple(swapped)


def totals(rows):
    return tuple(map(sum, zip(*rows)))


def labeled_counts(rows, caps):
    counts = [[0] * n for n in caps]
    for cls, n in enumerate(caps):
        start = 0
        for row in rows:
            for i in range(start, start + row[cls]):
                counts[cls][i % n] += 1
            start += row[cls]
    return counts


def check(A, M):
    caps = (A + 1, A*M + 1, M)
    quota = (A + 1)*M

    def score(z):
        return M*z[0] + z[1] + z[2]

    def wins(z):
        return score(z) > quota or (score(z) == quota and z[0] == A and z[1] > 0)

    rows = list(product(*(range(n + 1) for n in caps)))
    basis = {z for z in rows if wins(z) and not any(map(wins, weak_moves(z, caps)))}
    w = (A, 1, M - 1)
    expected = {(a, (A-a)*M + 1, M) for a in range(A)} | {w, (A+1, 0, 1)}
    assert basis == expected and len(basis) == A + 2
    assert all(wins(z) == any(dominates(z, s) for s in basis) for z in rows)
    assert {z for z in basis if score(z) == quota} == {w}
    contact = [z for z in rows if not wins(z) and score(z) == quota]
    assert all(z[1] == 0 or z[1] >= M for z in contact)

    def verify(xs, ys, invariant):
        assert all(wins(x) for x in xs) and all(not wins(y) for y in ys)
        assert all(0 <= v <= n for z in xs + ys for v, n in zip(z, caps))
        assert len(xs) == len(ys) and totals(xs) == totals(ys)
        assert labeled_counts(xs, caps) == labeled_counts(ys, caps)
        if invariant:
            assert set(xs) <= basis

    for k in range(M, 2*M + 1):
        losses = [(A+1, 0, 0), (A-1, k, 2*M-k)] + [(A, 0, M)]*(k-2)
        verify([w]*k, losses, True)
    for k in (2, 3):
        xs = [w]*(k-1) + [(A, M-k+1, k-1)]
        ys = [(A+1, 0, 0), (A-1, M, M)] + [(A, 0, M)]*(k-2)
        verify(xs, ys, False)

    # Exhaust the losing sums on the supporting hyperplane independently
    # of the middle-coordinate lower-bound argument.
    reachable = {(0, 0, 0)}
    for k in range(1, M+1):
        reachable = {
            (a+x, b+y, c+z) for a, b, c in reachable for x, y, z in contact
            if b+y <= M and a+x <= M*A and c+z <= M*(M-1)
        }
        assert ((k*A, k, k*(M-1)) in reachable) == (k == M)
    return len(rows)


if __name__ == "__main__":
    cases = [(A, M) for A in range(2, 8) for M in range(3, 9)]
    print(f"{len(cases)} games, {sum(check(A, M) for A, M in cases)} coalition types; "
          "row sets, minimum trade lengths, and labeled witnesses verified")
