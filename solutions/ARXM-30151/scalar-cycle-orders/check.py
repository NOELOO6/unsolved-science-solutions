"""Reproduce the exact 5-cycle, all twelve linear exclusion certificates and gap checks."""
from fractions import Fraction as Q
from itertools import permutations
from math import gcd


BETA = Q(99, 100)
MU = Q(7, 2)
SMOOTH = Q(15, 4)
WEIGHTS = {
    "1234": (0,1,1,0), "1243": (0,0,0,1), "1324": (0,1,0,0),
    "1342": (0,1,0,1), "1423": (0,0,1,0), "1432": (0,0,1,0),
    "4123": (0,0,1,0), "4132": (0,0,1,1), "4213": (0,1,0,0),
    "4231": (0,1,0,0), "4312": (0,0,1,2), "4321": (0,1,0,1),
}


def forced_gradients(x):
    return [(1+BETA)*v-x[(i+1)%len(x)]-BETA*x[i-1] for i,v in enumerate(x)]


def check_cycle():
    x = (8,-8,5,0,-5)
    g = forced_gradients(x)
    order = sorted(range(5),key=x.__getitem__)
    slopes = [(g[j]-g[i])/(x[j]-x[i]) for i,j in zip(order,order[1:])]
    assert slopes == [Q(363,100), Q(18,5), Q(891,250), Q(11,3)]
    assert all(MU < t < SMOOTH for t in slopes)
    for i in range(5):
        assert x[i]-g[i]+BETA*(x[i]-x[i-1]) == x[(i+1)%5]


def check_exclusions():
    count = 0
    for order in permutations(range(5)):
        if order[0] != 0 or order[1] not in (1,4):
            continue
        key = "".join(str(i) for i in order[1:])
        weights = WEIGHTS[key]
        for gap in range(4):
            # Sorted points are the prefix sums of the four gaps. Evaluating
            # this linear homogeneous expression at a coordinate vector gives
            # the coefficient of that gap; translation cancels identically.
            x = [int(order.index(i)>gap) for i in range(5)]
            g = forced_gradients(x)
            residual = [100*(g[j]-g[i]-MU*(x[j]-x[i])) for i,j in zip(order,order[1:])]
            coefficient = sum(w*r for w,r in zip(weights,residual))
            assert coefficient.denominator==1 and coefficient<0
            count += 1
    assert count==48


def check_angular_neighbors():
    """Compare circular distances to all equality midpoints and all intervening arcs.

    Scale angular position on the K-gon by 4, so integer trough positions contain
    every change in distance ordering and representatives of all open arcs.
    """
    checks = 0
    for k in range(3,28):
        for m in range(1,(k-1)//2+1):
            if gcd(m,k)!=1:
                continue
            for trough in range(4*k):
                def distance(i):
                    d = (4*m*i-trough)%(4*k)
                    return min(d,4*k-d)
                order = sorted(range(k),key=distance)
                cutoff = distance(order[1])
                eligible = [i for i in order if distance(i)<=cutoff]
                for i,j in permutations(eligible,2):
                    if any(distance(h)<max(distance(i),distance(j))
                           for h in eligible if h not in (i,j)):
                        continue
                    assert (m*(i-j))%k in (1,k-1)
                    checks += 1
    return checks


if __name__ == "__main__":
    check_cycle()
    check_exclusions()
    print(f"5 exact updates, 4 strict slopes, 48 exclusion coefficients, "
          f"{check_angular_neighbors()} weak-order angular-neighbor checks")
