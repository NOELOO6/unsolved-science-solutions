"""Verify direct sunflower certificates for every remaining order in the PBD theorem."""
from collections import Counter

def audit(n, triangles):
    stars = [[] for _ in range(n)]
    incidence = Counter()
    for i,j,w in triangles:
        edge = tuple(sorted((i,j,w)))
        assert len(set(edge)) == 3
        for center in (i,j):
            stars[center].append(edge)
            incidence[edge] += 1
    for i,edges in enumerate(stars):
        assert len(edges) == (n-1)//2
        assert sorted(v for edge in edges for v in edge if v!=i) == [v for v in range(n) if v!=i]
    assert all(v % 2 == 0 for v in incidence.values())
    return sum(map(len,stars))

witnesses = [
    ((4,5),(6,7)), ((2,5),(4,6)), ((1,7),(3,4)),
    ((2,6),(5,7)), ((0,1),(2,8)), ((0,3),(1,8)),
    ((0,8),(1,3)), ((0,2),(3,8)), ((4,7),(5,6))
]
total = audit(9, [(i,j,w) for w,row in enumerate(witnesses) for i,j in row])
matchings = {
    7: [(7,12),(10,18),(9,13),(11,17),(14,15),(16,19),(20,22)],
    14:[(14,18),(21,36),(16,24),(17,30),(19,22),(20,26),(32,43),(23,35),
        (25,27),(37,38),(28,33),(29,39),(31,40),(34,41)],
    23:[(23,40),(33,57),(25,44),(26,30),(27,42),(28,35),(29,32),(31,37),
        (34,55),(39,61),(36,56),(60,70),(54,68),(38,43),(41,49),(50,59),
        (45,58),(51,67),(62,64),(46,47),(48,66),(52,63),(53,65)]
}
for m,pairs in matchings.items():
    n = 4*m+1
    steps = set(range(1,m)) | {m+1}
    remaining = set(range(1,n)) - steps - {n-j for j in steps}
    assert sorted(x for pair in pairs for x in pair) == sorted(remaining)
    assert sorted(min(y-x,n-y+x) for x,y in pairs) == sorted(steps)
    total += audit(n, [((w+x)%n,(w+y)%n,w) for w in range(n) for x,y in pairs])
print('All four direct exceptional orders verified;', total, 'rooted triangle incidences')
