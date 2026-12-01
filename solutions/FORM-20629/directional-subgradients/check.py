"""Exact chord certificates for the ray envelope. No nonstandard dependencies."""

from fractions import Fraction


def points(depth):
    rows = []
    for j in range(1, depth + 1):
        a = Fraction(1, 2**j)
        b = a / 2
        subdivisions = 4**j + 1
        assert (subdivisions - 1) * b**2 == Fraction(1, 4)
        for k in range(subdivisions):
            q = Fraction(k, subdivisions)
            d = (1 - q) * a + q * b
            offset = (1 - q) * a**2 + q * b**2
            assert offset / d <= 2 * a
            rows.append((d, offset))
    rows.append((b, b**2))
    return rows


def active(rows, t, exceptions):
    values = [t * (d + exceptions.get(n, 0)) - b
              for n, (d, b) in enumerate(rows)]
    maximum = max(values)
    assert maximum > 0
    return {i for i, v in enumerate(values) if v == maximum}


def check():
    depth = 5
    rows = points(depth)
    assert all(x[0] > y[0] and x[1] > y[1] for x, y in zip(rows, rows[1:]))
    start = 0
    tests = 0
    for j in range(1, depth + 1):
        a = Fraction(1, 2**j)
        t = 3 * a / 2
        end = start + 4**j + 1
        expected = set(range(start, end + 1))
        assert active(rows, t, {}) == expected
        assert active(rows, t * Fraction(5, 4), {}) == {start}
        assert active(rows, t * Fraction(3, 4), {}) == {end}
        tests += 3
        if j >= 2:
            assert active(rows, t, {0: -1}) == expected
            tests += 1
        start = end
    print(f"{len(rows)} exact branches, {tests} active-set tests passed")


if __name__ == "__main__":
    check()
