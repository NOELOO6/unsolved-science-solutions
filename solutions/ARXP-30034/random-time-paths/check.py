"""Exact P5 spectral calculation in Q(sqrt(3)); optional random-time sampler."""
from dataclasses import dataclass
from fractions import Fraction as F
from math import cos, pi, sqrt
import random


@dataclass(frozen=True)
class Quad:
    a: F = F(0)
    b: F = F(0)

    def __add__(self, other):
        return Quad(self.a+other.a,self.b+other.b)

    def __sub__(self, other):
        return Quad(self.a-other.a,self.b-other.b)

    def __mul__(self, other):
        return Quad(self.a*other.a+3*self.b*other.b,self.a*other.b+self.b*other.a)

    def __truediv__(self, other):
        norm = other.a**2-3*other.b**2
        return self*Quad(other.a/norm,-other.b/norm)


ZERO, ONE = Quad(), Quad(F(1))
modes = [(1,0),(0,1),(0,0),(0,-1),(-1,0)]
coeff_x = {0:F(1), 1:F(-1,5), -1:F(-1,5), 2:F(-1,5), -2:F(-1,5)}
coeff_y = {0:F(1), 2:F(-1,5), -2:F(-1,5)}


def projectors():
    out = []
    for u,v in modes:
        eigen = Quad(F(v),F(u))
        vec = [ONE,eigen]
        for _ in range(3):
            vec.append(eigen*vec[-1]-vec[-2])
        assert eigen*vec[-1] == vec[-2]
        norm = sum((x*x for x in vec),ZERO)
        out.append([[x*y/norm for x in vec] for y in vec])
    return out


def base_frequencies():
    # Keep one member of every nonzero opposite pair.
    return [(a,b) for a in range(5) for b in range(-4,5) if a>0 or b>0]


def sample_time(rng):
    """Numerical sampler for the exact mathematical law; unused in the verification."""
    while True:
        t = sum(rng.random()*2*pi/abs(a*sqrt(3)+b) for a,b in base_frequencies())
        x = sqrt(3)*t
        density = (1-2*(cos(x)+cos(2*x))/5)*(1-2*cos(2*t)/5)
        if rng.random()*63/25 <= density:
            return t


def verify():
    projections = projectors()
    for a in range(5):
        for b in range(5):
            assert sum((p[a][b] for p in projections),ZERO) == (ONE if a==b else ZERO)
            total = ZERO
            for (i,j),p in zip(modes,projections):
                for (k,l),q in zip(modes,projections):
                    moment = coeff_x.get(i-k,0)*coeff_y.get(j-l,0)
                    total += Quad(moment)*p[a][b]*q[a][b]
            assert total == Quad(F(1,5)),(a,b,total)
    harmonics = {(i-k+x,j-l+y) for i,j in modes for k,l in modes for x in coeff_x for y in coeff_y}
    cover = set(base_frequencies()) | {(-a,-b) for a,b in base_frequencies()} | {(0,0)}
    assert harmonics <= cover
    print("All 25 P5 probabilities are exactly 1/5. The compact base law kills all required nonzero harmonics.")


if __name__ == "__main__":
    verify()
