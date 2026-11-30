"""Exact checks for the finite certificates in the achievement-set proofs."""
from fractions import Fraction as Q
from itertools import product


def signed_difference():
    positive = {0, 3, 7, 10}
    digits = {x-y for x in positive for y in positive}
    assert min(abs(d) for d in digits if d) == 3
    assert Q(10, 8) < 3-Q(10, 8)
    residues = {0}
    for j in range(1, 5):
        residues = {(9*r+d) % 9**j for r in residues for d in digits}
        assert len(residues) == 9**j
    for c, (a, b) in zip(range(-2, 2), ((4, -4), (3, 4), (3, 3), (4, -7))):
        assert a in digits and b in digits and 9*a+b+c == 30


def blocks():
    for b in range(6, 82, 2):
        digits = {2*k+3*j for k, j in product(range(b//2+1), (0, 1))}
        assert digits == {0, *range(2, b+2), b+3}
        assert digits | {d+1 for d in digits} == set(range(b+5))
    w = Q(1, 11)
    for ratio in [Q(16), Q(312, 17), Q(619, 19), Q(804, 17)]:
        new = w/ratio
        b = 2*int(-(-(ratio+2)//2))
        assert (b-1)*new >= w and (b+3)*new <= w+7*new
        w = new
    # Sample the whole admissible error range with rational values, not
    # floating approximations of the much smaller exponential choice.
    for R in [Q(1), Q(1, 10), Q(3, 32768)]:
        for error in [R/100, R/124, R/2**80]:
            w = (R+error)/13
            tail = R-11*w
            assert 0 < tail < 2*w and 2*w-tail == error
            assert 7*tail/11 >= w and 3*(tail+tail/100)/13 < 2*w
    for n in range(1, 32):
        u = Q(1, 2**n)
        x = u-3*u*u/4
        tail = u-u*u/4
        assert tail-x == u*u/2 and x > u/2-3*(u/2)**2/4


if __name__ == "__main__":
    signed_difference()
    blocks()
    print("All 6,561 level-four residues, four carry witnesses and exact block bounds passed.")
