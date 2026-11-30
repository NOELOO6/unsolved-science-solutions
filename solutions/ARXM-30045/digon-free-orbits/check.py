"""Reconstruct the polyhedral flags and enumerate their full colored automorphism group."""
from collections import defaultdict, deque
from itertools import product


def belts(m, pairs, twist, caps):
    rings = 2+2*pairs
    def vertex(i, j):
        return i*m+j%m
    faces = []
    for i in range(rings-1):
        for j in range(m):
            a, b = vertex(i,j), vertex(i,j+1)
            c, d = vertex(i+1,j), vertex(i+1,j+1)
            if twist and i == pairs:
                faces.extend([(a,b,c), (b,c,d)])
            else:
                faces.append((a,b,d,c))
    for end, i in enumerate([0,rings-1]):
        if caps:
            apex = m*rings+end
            faces.extend((apex,vertex(i,j),vertex(i,j+1)) for j in range(m))
        else:
            faces.append(tuple(vertex(i,j) for j in range(m)))
    return faces


def flag_graph(faces):
    flags = []
    edges = set()
    for f, cycle in enumerate(faces):
        for i, v in enumerate(cycle):
            w = cycle[(i+1)%len(cycle)]
            e = tuple(sorted((v,w)))
            edges.add(e)
            flags.extend([(v,e,f),(w,e,f)])
    adj = [[None]*3 for _ in flags]
    for color in range(3):
        pairs = defaultdict(list)
        for i, flag in enumerate(flags):
            pairs[flag[:color]+flag[color+1:]].append(i)
        for a,b in pairs.values():
            adj[a][color] = b
            adj[b][color] = a
    return edges, adj


def group_order(adj):
    # A color-preserving map is forced after the image of flag 0 is chosen.
    count = 0
    for target in range(len(adj)):
        image = [-1]*len(adj)
        image[0] = target
        pending = deque([0])
        ok = True
        while pending and ok:
            a = pending.popleft()
            for b, c in zip(adj[a], adj[image[a]]):
                if image[b] == -1:
                    image[b] = c
                    pending.append(b)
                elif image[b] != c:
                    ok = False
                    break
        if ok:
            assert len(set(image)) == len(adj) and -1 not in image
            count += 1
    return count


def square_join():
    # Earlier Problem 15 witness of unbowedgod, PR #664.
    square = [0,1,2,4,8,3,6,12,9,15]
    faces = [a|(b<<4) for a,b in product(square,repeat=2)]
    facet = 15|(3<<4)
    interval = lambda vertex: [f for f in faces if f&vertex == vertex and f&facet == f]
    assert len(faces) == 100
    assert (len(interval(1)),len(interval(1<<4))) == (16,20)


def check():
    square_join()
    for m in [7,8]:
        for j, t, p in product(range(3),range(2),range(2)):
            faces = belts(m,j,t,p)
            edges, adj = flag_graph(faces)
            vertices = {v for f in faces for v in f}
            assert len(vertices)-len(edges)+len(faces) == 2
            assert len(edges) == m*(3+4*j+t+2*p)
            assert group_order(adj) == 4*m
    print("All 24 colored flag graphs give orbit counts 3 through 14 for m=7,8.")
    print("The 100-face square join has facet vertex-figure sizes 16 and 20.")


if __name__ == "__main__":
    check()
