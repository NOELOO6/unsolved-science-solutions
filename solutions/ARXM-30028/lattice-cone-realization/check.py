"""Exact lattice-cone reconstruction and independent finite cross-checks."""
from collections import defaultdict, deque
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import gcd, lcm, prod


def sub(x, y):
    return tuple(a-b for a, b in zip(x, y, strict=True))


def add(x, y):
    return tuple(a+b for a, b in zip(x, y, strict=True))


def scale(a, x):
    return tuple(a*b for b in x)


def solve(columns, rhs):
    """Solve a square system exactly; return None for singular columns."""
    d = len(rhs)
    m = [list(map(Q, row)) + [Q(y)] for row, y in zip(zip(*columns), rhs, strict=True)]
    for j in range(d):
        pivot = next((i for i in range(j, d) if m[i][j]), None)
        if pivot is None:
            return None
        m[pivot], m[j] = m[j], m[pivot]
        m[j] = list(scale(1/m[j][j], m[j]))
        for i in range(d):
            if i != j:
                m[i] = list(sub(m[i], scale(m[i][j], m[j])))
    return tuple(row[-1] for row in m)


def det(rows):
    if not rows:
        return 1
    return sum((-1)**j * x * det([r[:j]+r[j+1:] for r in rows[1:]])
               for j, x in enumerate(rows[0]) if x)


def apply(columns, vector):
    return tuple(sum(x*y for x, y in zip(row, vector, strict=True)) for row in zip(*columns))


def chart_map(source, target, d):
    for indices in combinations(range(len(source)), d):
        basis = [source[i] for i in indices]
        if not det(basis):
            continue
        images = [target[i] for i in indices]
        columns = [apply(images, solve(basis, tuple(int(i==j) for i in range(d))))
                   for j in range(d)]
        if any(x.denominator != 1 for v in columns for x in v) or abs(det(columns)) != 1:
            return None
        if all(apply(columns, a) == b for a, b in zip(source, target, strict=True)):
            return columns
        return None
    return None


def sine(u, v):
    return gcd(*(u[i]*v[j]-u[j]*v[i] for i, j in combinations(range(len(u)), 2)))


def normalized_lengths(charts, triangles):
    def edge(i, j):
        return tuple(sorted((i, j)))

    graph = defaultdict(list)
    for face in triangles:
        angles = {i: sine(*(charts[i][j] for j in face if i != j)) for i in face}
        if not all(angles.values()):
            return None
        for i, j, k in permutations(face):
            graph[edge(i,j)].append((edge(i,k), Q(angles[j], angles[k])))
    first = next(iter(graph))
    lengths = {first: Q(1)}
    queue = deque([first])
    while queue:
        e = queue.popleft()
        for other, ratio in graph[e]:
            value = lengths[e]*ratio
            if other in lengths:
                if lengths[other] != value:
                    return None
            else:
                lengths[other] = value
                queue.append(other)
    if set(lengths) != {edge(i,j) for i, chart in enumerate(charts) for j in chart}:
        return None
    denom = lcm(*(x.denominator for x in lengths.values()))
    large = {ij: int(x*denom) for ij, x in lengths.items()}
    divisor = gcd(*large.values())
    return {ij: length//divisor for ij, length in large.items()}


def hull_facets(points):
    d = len(points[0])
    result = set()
    for flag in combinations(range(len(points)), d):
        base = points[flag[0]]
        diffs = [sub(points[i], base) for i in flag[1:]]
        signed = [det(diffs + [sub(x, base)]) for x in points]
        if min(signed) == max(signed) == 0:
            continue
        if min(signed) >= 0 or max(signed) <= 0:
            result.add(frozenset(i for i, side in enumerate(signed) if not side))
    return result


def reconstruct(charts, triangles, facets):
    """Return primitive integral vertices, or None for incompatible labeled input.

    charts[i][j] is the primitive ray from i toward j in i's local lattice.
    triangles lists the triangular two-faces, facets the labeled facet vertex sets.
    """
    lengths = normalized_lengths(charts, triangles)
    if lengths is None:
        return None
    def length(i, j):
        return lengths[tuple(sorted((i,j)))]

    d = len(next(iter(charts[0].values())))
    basis = [tuple(int(i==j) for i in range(d)) for j in range(d)]
    poses = {0:basis}
    vertices = {0:(0,)*d}
    queue = deque([0])
    while queue:
        i = queue.popleft()
        for j, u in charts[i].items():
            candidate = add(vertices[i], scale(length(i,j), apply(poses[i], u)))
            if vertices.setdefault(j, candidate) != candidate:
                return None
        for j in charts[i]:
            if j in poses:
                continue
            overlap = [i] + [k for face in triangles if i in face and j in face
                             for k in face if k != i and k != j]
            source = [charts[j][k] for k in overlap]
            target = [scale(Q(1,length(j,k)),sub(vertices[k],vertices[j])) for k in overlap]
            poses[j] = chart_map(source, target, d)
            if poses[j] is None:
                return None
            queue.append(j)
    if len(poses) != len(charts) or len(set(vertices.values())) != len(charts):
        return None
    points = [vertices[i] for i in range(len(charts))]
    got = hull_facets(points)
    if got != {frozenset(f) for f in facets}:
        return None
    if any(set.intersection(set(range(len(points))), *(set(f) for f in got if i in f)) != {i}
           for i in range(len(points))):
        return None
    return points


def angles_compatible(d, edges):
    """Check all triangle congruences, with edges[(i,j)] in upper triangular order."""
    def oriented(i, j):
        q, u = edges[min(i,j),max(i,j)]
        return q, (u if i<j else pow(u,-1,q))
    for i, j, k in permutations(range(d), 3):
        q, u = oriented(i, j)
        r, v = oriented(j, k)
        s, w = oriented(i, k)
        g = gcd(q, r)
        if s % g or (u*v-w) % g:
            return False
    return True


def angle_group(data):
    """Independently enumerate the minimal over-lattice modulo the ray lattice."""
    d = max(max(edge) for edge in data)+1
    D = lcm(*(q for q, u in data.values()))
    generators = []
    for (i,j),(q,u) in data.items():
        g = [0]*d
        g[i], g[j] = D//q % D, -u*(D//q) % D
        generators.append(tuple(g))
    reached = {(0,)*d}
    pending = deque(reached)
    while pending:
        t = pending.popleft()
        for g in generators:
            v = tuple((a+b)%D for a,b in zip(t,g))
            if v not in reached:
                reached.add(v)
                pending.append(v)
    for (i,j),(q,u) in data.items():
        if sum(all(x==0 for k,x in enumerate(v) if k not in (i,j)) for v in reached) != q:
            return False, len(reached)
    return True, len(reached)


def prime_powers(s):
    p = 2
    while p*p <= s:
        e = 0
        while s%p == 0:
            e += 1
            s //= p
        if e:
            yield p,e
        p += 1
    if s>1:
        yield s,1


def cosine_count(a, b, c, s):
    g = gcd(b,c)
    if a%g or s%(a//g):
        return 0
    A, B, C = a//g, b//g, c//g
    total = 1
    for p,e in prime_powers(s):
        h = 0
        while A%p == 0:
            A //= p
            h += 1
        if B*C%p == 0:
            factor = 0 if h else p**(e-1)*(p-1)
        elif not h:
            factor = p**(e-1)*(p-2)
        elif h<e:
            factor = p**(e-h-1)*(p-1)
        else:
            factor = 1
        total *= factor
    return total


def test_reconstruction(points, faces, facets):
    charts = [dict() for point in points]
    for face in faces:
        for i,j in permutations(face,2):
            diff = sub(points[j],points[i])
            u = tuple(x//gcd(*diff) for x in diff)
            # Change each input's chart independently by an integral shear and sign.
            charts[i][j] = ((-1)**i*u[0] + (i+1)*u[-1],) + u[1:]
    result = reconstruct(charts, faces, facets)
    assert result is not None
    i,j = 0,next(iter(charts[0]))
    damaged = [dict(chart) for chart in charts]
    damaged[i][j] = scale(-1,damaged[i][j])
    assert reconstruct(damaged,faces,facets) is None
    assert reconstruct(charts,faces,[]) is None


def run_tests():
    cases = 0
    for d in (2,3,4):
        origin = (0,)*d
        points = [origin] + [tuple((i+2 if i==j else (1 if j<i else 0))
                                   for j in range(d)) for i in range(d)]
        faces = list(combinations(range(d+1),3))
        facets = list(combinations(range(d+1),d))
        test_reconstruction(points,faces,facets)
        cases += 1
    points = [(2,0,0),(-2,0,0),(0,3,0),(0,-3,0),(0,0,5),(0,0,-5)]
    faces = list(product((0,1),(2,3),(4,5)))
    test_reconstruction(points,faces,faces)
    choices = [(q,u) for q in (1,2,3,4,6) for u in range(q) if gcd(u,q)==1]
    yes = 0
    for data in product(choices,repeat=3):
        edges = dict(zip(combinations(range(3),2),data))
        accepted,order = angle_group(edges)
        assert angles_compatible(3,edges)==accepted
        if accepted:
            q = [edge[0] for edge in data]
            # In dimension three the tree product prime by prime is
            # q01*q02*q12/gcd(q01,q02,q12).
            assert order == prod(q)//gcd(*q)
            yes += 1
    for q in (2,3,4):
        edges = {ij:(q,1) for ij in combinations(range(4),2)}
        assert angles_compatible(4,edges) and angle_group(edges)==(True,q**3)
    counts = 0
    for s,b,c in product(range(1,21),range(1,10),range(1,10)):
        direct = defaultdict(int)
        for t in range(s):
            if gcd(t,s)==1:
                direct[gcd(b*t-c,b*s)] += 1
        for a in range(1,gcd(b,c)*s+1):
            assert cosine_count(a,b,c,s)==direct[a]
            counts += 1
    print(f"{cases+1} reconstructed polytopes and 8 rejections; 512 angle triples, "
          f"{yes} realizable; 3 four-ray systems; {counts} exact inverse counts")


if __name__ == "__main__":
    run_tests()
