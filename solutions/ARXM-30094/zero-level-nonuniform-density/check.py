"""Exact arithmetic checks of the contraction margins and counting formulas."""
from fractions import Fraction as F
from itertools import product

radius, epsilon = F(1,10**6), F(1,10**12)
lipschitz = 51200*radius/(1-16*radius)
assert lipschitz < F(52,1000)
assert 8400*epsilon + lipschitz*radius < radius
assert 2*F(3,4)*F(1,3) == F(1,2)  # cosine at pi/2


def check_counts():
    cases = 0
    # In integer units of 10^-6, every center may move by one unit.
    scale = 10**6
    centers = range(-5, 6)
    for word in product((0, 1), repeat=7):
        present = {i-3 for i, bit in enumerate(word) if bit}
        points = [scale*i + (1,-1,0)[i%3] for i in centers]
        points += [scale*i + sign*3*scale//4 for i in present for sign in (-1, 1)]
        points.sort()
        assert min(b-a for a,b in zip(points, points[1:])) >= scale//4-1
        for j in range(-4, 4):
            for end in range(j+1, 5):
                observed = sum(scale*j-scale//2 <= x < scale*end-scale//2 for x in points)
                expected = end-j + sum(j-1 <= n < end-1 for n in present) + sum(j+1 <= n < end+1 for n in present)
                assert observed == expected
                cases += 1
    return cases


def symmetric_blocks():
    # Count occupied indices exactly in [-R,R); the endpoint -R lies in the next block.
    R = 2
    occupied_below = 0
    densities = []
    for k in range(8):
        end = R*R
        active = k % 2
        occupied_below += 2*(end-R)*active
        occupied_window = occupied_below + (1-active)
        density = F(2*end+2*occupied_window, 2*end)
        assert abs(density - (1+2*active)) <= F(2*R+1,end)
        densities.append(density)
        R = end
    return densities


if __name__ == '__main__':
    cases = check_counts()
    symmetric_blocks()
    print(f'{cases} exact interval counts, 128 separation tests and 8 symmetric block bounds passed')
