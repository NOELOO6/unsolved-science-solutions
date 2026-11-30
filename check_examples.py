"""Run the two worked geometry examples with exact arithmetic and no dependencies."""

from fractions import Fraction


def squared_distance(p, q):
    return sum((x - y) ** 2 for x, y in zip(p, q, strict=True))


def projection_example():
    # Walk around ABC in a tetrahedron whose fourth vertex is (0, 0, 5).
    # The three faces used are ABD (y=0), ABC (z=0), and ACD (x=0).
    a, b, c = (0, 0, 0), (2, 0, 0), (0, 3, 0)
    m = (Fraction(1, 2), 1, 1)
    x, y, z = m
    walk = [(a, b, (x, 0, z)), (b, c, (x, y, 0)), (c, a, (0, y, z))]
    differences = []
    for start, end, foot in walk:
        difference = squared_distance(foot, start) - squared_distance(foot, end)
        assert difference == squared_distance(m, start) - squared_distance(m, end)
        differences.append(difference)
    assert differences == [-2, -1, 3] and sum(differences) == 0
    print("Face projections around a tetrahedron: -2 - 1 + 3 = 0")


def forms(u):
    x, y = u
    return x*x + y*y, -2*x, 2*x*x + y*y, -3*y


def midpoint_on_line(u):
    q1, l1, q2, l2 = forms(u)
    t1, t2 = Fraction(-l1, q1), Fraction(-l2, q2)
    assert t1*t1*q1 + t1*l1 == 0 and t2*t2*q2 + t2*l2 == 0
    assert t1 and t2 and t1 != t2
    return tuple((t1 + t2) * coordinate / 2 for coordinate in u)


def check_quartic(u):
    q1, l1, q2, l2 = forms(u)
    assert 2*q1*q2 + l1*q2 + l2*q1 == 0
    return l1 != 0 and l2 != 0 and l1*q2 != l2*q1


def ellipse_example():
    x = midpoint_on_line((2, 1))
    assert x == (Fraction(17, 15), Fraction(17, 30)) and check_quartic(x)
    assert midpoint_on_line((1, -1)) == (0, 0)
    assert not check_quartic((1, 0))  # Tangency at the chosen base point.
    assert not check_quartic((1, 1))  # Coincident second endpoints.
    print("Ellipse midpoint (17/15, 17/30) and origin attained; (1,0) and (1,1) excluded")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with Python assertions enabled.")
    projection_example()
    ellipse_example()
