"""Exact divisor filters, halfspace vertices and simplex volumes for degrees 4 and 5."""
from fractions import Fraction
from itertools import combinations, product
from math import comb, factorial, gcd

EXTRAS = {4: [(2,2,2)], 5: [(2,2,2,2), (3,4,4,3)]}
# Last entry is the constant; the full affine form must be nonpositive.
FACETS = {
    4: [(-1,0,0,0),(0,0,1,-4),(0,2,-3,0),(1,-1,0,0),(1,0,-1,0),(3,-2,1,-4)],
    5: [(-1,0,0,0,0),(0,0,0,1,-5),(0,0,1,-2,0),(0,1,-1,0,0),
        (1,-1,0,0,0),(2,-1,0,1,-5),(2,-1,1,-2,0),(8,-5,0,2,-10)],
}


def partitions(n, cap):
    if n == 0:
        yield ()
    for first in range(1,min(cap,n)+1):
        for rest in partitions(n-first,first):
            yield (first,)+rest


def determinant(rows):
    if not rows:
        return 1
    return sum((-1)**i * a * determinant([r[:i]+r[i+1:] for r in rows[1:]])
               for i, a in enumerate(rows[0]) if a)


def score(form, point):
    return sum(x*y for x,y in zip(form,point)) + form[-1]


def filter_profiles(shape):
    divisors = list(product(*(range(a+1) for a in shape)))
    filters = {0}
    for x in divisors:
        principal = sum(1<<i for i,y in enumerate(divisors) if all(u<=v for u,v in zip(x,y)))
        filters |= {f | principal for f in filters}
    ranks = [sum(1<<i for i,y in enumerate(divisors) if sum(y)==r) for r in range(1,sum(shape))]
    return {tuple((f & mask).bit_count() for mask in ranks) for f in filters if f}, len(filters)


def facet_vertices(forms, d):
    vertices = set()
    for chosen in combinations(forms,d):
        rows = [f[:-1] for f in chosen]
        det = determinant(rows)
        if not det:
            continue
        p = tuple(Fraction(determinant([row[:j]+(-f[-1],)+row[j+1:]
                                       for row,f in zip(rows,chosen)]),det) for j in range(d))
        if all(score(f,p)<=0 for f in forms):
            vertices.add(p)
    return vertices


def hull_geometry(thresholds, extras):
    # Beneath-and-beyond triangulation: attaching a new vertex adds
    # precisely the cones over the visible triangulated boundary facets.
    vertices = thresholds[:]
    d = len(vertices[0])
    interior = [Fraction(sum(col),len(vertices)) for col in zip(*vertices)]
    def height(face,p):
        base = vertices[face[0]]
        return determinant([tuple(x-y for x,y in zip(v,base))
                            for v in [*(vertices[i] for i in face[1:]),p]])
    facets = set(combinations(range(d+1),d))
    total = abs(height(tuple(range(d)),vertices[d]))
    for p in extras:
        visible = {f for f in facets if height(f,interior)*height(f,p)<0}
        total += sum(abs(height(f,p)) for f in visible)
        rim = set()
        for f in visible:
            rim.symmetric_difference_update(combinations(f,d-1))
        facets -= visible
        facets.update(g+(len(vertices),) for g in rim)
        vertices.append(p)
    supporting = set()
    for f in facets:
        base = vertices[f[0]]
        differences = [tuple(x-y for x,y in zip(vertices[i],base)) for i in f[1:]]
        normal = tuple((-1)**i * determinant([r[:i]+r[i+1:] for r in differences]) for i in range(d))
        form = normal + (-sum(a*b for a,b in zip(normal,base)),)
        if score(form,interior) > 0:
            form = tuple(-x for x in form)
        common = gcd(*form)
        supporting.add(tuple(x//common for x in form))
    return total, supporting


def previous_quartic_example():
    # Earlier #483, Problem 4. Three variables support all quartics; add
    # their cubics times x4, and x2^2*x4^2. Then append seven disjoint pairs.
    generators = [b for b in product(range(5),repeat=5)
                  if sum(b)==4 and b[2]==0 and b[4]<=1]
    generators.append((0,0,2,0,2))
    ideal = set().union(*(set(product(*(range(a+1) for a in b))) for b in generators))
    core = [sum(sum(x)==j for x in ideal) for j in range(5)]
    assert core == [1,5,12,18,26]
    assert [core[j]+7*[0,2,3,2,1][j] for j in range(5)] == [1,19,33,32,33]


def main():
    previous_quartic_example()
    for e, expected in [(4,Fraction(56,3)),(5,Fraction(775,6))]:
        forms = FACETS[e]
        thresh = [tuple(comb(e,i) if i>=j else 0 for i in range(1,e)) for j in range(1,e+1)]
        vertices = set(thresh+EXTRAS[e])
        assert facet_vertices(forms,e-1) == vertices
        count = 0
        for shape in partitions(e,e):
            profiles, n = filter_profiles(shape)
            count += n
            assert all(score(f,p)<=0 for p in profiles for f in forms)
        norm, actual_facets = hull_geometry(thresh,EXTRAS[e])
        assert actual_facets == set(forms)
        vol = Fraction(norm,factorial(e-1))
        assert vol == expected
        print(f"Degree {e}: {count} filters including empty, {len(vertices)} vertices, exact volume {vol}.")
    assert Fraction(1,6)/Fraction(56,3) == Fraction(1,112)


if __name__ == "__main__":
    main()
