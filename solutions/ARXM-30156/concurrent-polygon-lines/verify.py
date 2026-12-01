"""Exact incidence enumeration in homogeneous integer coordinates."""
from collections import defaultdict
from itertools import combinations
from math import gcd
from random import Random


def canonical(x):
    g = gcd(*x)
    if not g:
        raise ValueError('coincident projective operands')
    if next(c for c in x if c) < 0:
        g = -g
    return tuple(c//g for c in x)


def cross(a, b):
    x,y,z = a
    u,v,w = b
    return canonical((y*w-z*v, z*u-x*w, x*v-y*u))


def lines(points):
    n = len(points)
    return {cross(points[i],points[j]) for i,j in combinations(range(n),2)
            if 1 < j-i < n-1}


def transformed(contacts):
    return [(5*x+3*z,4*y,3*x+5*z) for x,y,z in contacts]


def bounded(contacts):
    return all(x*v-y*u > 0 for (x,y,_),(u,v,_) in zip(contacts, contacts[1:]+contacts[:1]))


def extremizers(contacts):
    n = len(contacts)
    found = set()
    for omit in range(n) if n%2 else [None]:
        keep = [x for i,x in enumerate(contacts) if i != omit]
        k = len(keep)//2
        secants = [cross(keep[i],keep[i+k]) for i in range(k)]
        p = cross(*secants[:2])
        if all(sum(a*b for a,b in zip(line,p)) == 0 for line in secants):
            found.add(p)
    return found


def check_polygon(contacts):
    n = len(contacts)
    assert bounded(contacts) and n >= 4
    tangents = [(x,y,-z) for x,y,z in contacts]
    vertices = [cross(a,b) for a,b in zip(tangents,tangents[1:]+tangents[:1])]
    pencil = sorted(lines(contacts) | lines(vertices))
    points = defaultdict(set)
    for i,j in combinations(range(len(pencil)),2):
        p = cross(pencil[i],pencil[j])
        if p[2]:
            points[p].update((i,j))
    bound = n if n%2 == 0 else n-2
    assert max(map(len,points.values())) <= bound
    actual = {p for p,ls in points.items() if len(ls)==bound}
    assert actual == extremizers(contacts)
    if n == 5:
        assert len(actual) == 5
    return len(points), bool(actual)


def grid():
    result = []
    for quarter in range(4):
        for a,b in [(0,1),(1,5),(1,3),(1,2),(3,4)]:
            x,y,z = b*b-a*a, 2*a*b, b*b+a*a
            for _ in range(quarter):
                x,y = -y,x
            result.append((x,y,z))
    return result


def check_angles():
    checked = 0
    for n in (5,7,9,11):
        for sample in combinations(range(14),n):
            dirs = set(sample)
            mid = [(a+b) % 28 for a,b in zip(sample,sample[1:]+(sample[0]+14,))]
            pairs = sum((x+14) % 28 in mid for x in mid)//2
            if pairs == n//2:
                assert n%4 == 1 and not any((x+7)%14 in dirs for x in dirs)
            checked += 1
    return checked


if __name__ == '__main__':
    pool = grid()
    rng = Random(156)
    cases = 0
    vertices = 0
    extremal = 0
    for n in range(4,13):
        masks = {tuple(sorted(rng.sample(range(20),n))) for _ in range(10)}
        for _ in range(3):
            half = rng.sample(range(10),n//2)
            indices = set(half) | {x+10 for x in half}
            if n%2:
                indices.add(rng.choice(sorted(set(range(20))-indices)))
            masks.add(tuple(sorted(indices)))
        for mask in sorted(masks):
            base = [pool[i] for i in mask]
            for points in (base,transformed(base)):
                if bounded(points):
                    count, hit = check_polygon(points)
                    vertices += count
                    cases += 1
                    extremal += hit
    print(f'{cases} exact rational arrangements, {vertices} finite intersection points, '
          f'{extremal} attaining the sharp bound; {check_angles()} odd angular patterns')
