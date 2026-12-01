"""Independent integer geometry checks on the radius-five lattice disk."""

from functools import lru_cache
from itertools import combinations, permutations


def squared(a, b):
    return sum((u-v)**2 for u, v in zip(a, b))


def turn(a, b, c):
    return (b[0]-a[0])*(c[1]-a[1])-(b[1]-a[1])*(c[0]-a[0])


def hull(points):
    def chain(vertices):
        out = []
        for p in vertices:
            while len(out) >= 2 and turn(*out[-2:], p) <= 0:
                out.pop()
            out.append(p)
        return out[:-1]
    vertices = sorted(points)
    return chain(vertices) + chain(reversed(vertices))


def tour(points):
    return min(sum(squared(q[i-1], p) for i, p in enumerate(q))
               for tail in permutations(points[1:]) for q in [(points[0],) + tail])


def matching(points):
    @lru_cache(None)
    def score(p):
        if not p:
            return 0
        return min(squared(p[0], p[i]) + score(p[1:i]+p[i+1:])
                   for i in range(1, len(p)))
    return score(points)


def check():
    # Coordinates are five times the actual points. All energies scale by 25.
    pts = sorted({(0, 0), (1, 0), (-1, 1), (2, 1), (1, -3)} |
                 {(x, y) for x in range(-5, 6) for y in range(-5, 6)
                  if x*x+y*y == 25})
    assert tour(((5, 0), (-3, 4), (-3, -4))) == 224
    checked = {3: 0, 4: 0, 6: 0}
    max_match = 0
    for triple in combinations(pts, 3):
        assert tour(triple) <= 225
        checked[3] += 1
    for quad in combinations(pts, 4):
        value = matching(quad)
        assert value <= 100 and tour(quad) <= 225
        max_match = max(max_match, value)
        checked[4] += 1
    assert max_match == 100
    for six in combinations(pts, 6):
        boundary = hull(six)
        if len(boundary) != 6:
            continue
        def boundary_cost(start, step):
            return sum(squared(boundary[i], boundary[(i+1) % 6])
                       for i in range(start, 6, step))
        assert boundary_cost(0, 1) <= 225
        assert min(boundary_cost(0, 2), boundary_cost(1, 2)) <= 100
        checked[6] += 1
    print(f"{checked[3]} triangles, {checked[4]} unrestricted quadruples, "
          f"{checked[6]} strictly convex sextuples")


if __name__ == "__main__":
    check()
