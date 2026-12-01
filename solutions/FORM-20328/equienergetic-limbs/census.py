"""Rigorous seven-vertex energy census from Brendan McKay's graph6 file."""
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
import sys
from energy import energy_certificate, graph_poly, roots_above, variations

EXPECTED = "ec46e9ec29eddb1d6e41bdea6be940c523ed6024eebe202b4bd176370c90f72e"


def edges7(line):
    if len(line) != 5 or line[0] != 70:
        raise ValueError("Expected seven-vertex graph6 records")
    bits = [((byte-63) >> i) & 1 for byte in line[1:] for i in reversed(range(6))]
    pairs = [(u,v) for v in range(7) for u in range(v)]
    return [edge for edge, bit in zip(pairs,bits) if bit]


def bounds(p, bits=18):
    """Enclose the sum of positive eigenvalues in a fixed dyadic grid."""
    scale = 1 << bits
    lower = upper = 0
    for rank in range(1,variations(p)+1):
        a,b = 0,7*scale
        while b-a > 1:
            mid = (a+b)//2
            if roots_above(p,mid,scale) >= rank:
                a = mid
            else:
                b = mid
        lower += a
        upper += b
    return lower, upper


def main(name):
    data = Path(name).read_bytes()
    if sha256(data).hexdigest() != EXPECTED:
        raise ValueError("Input must match McKay's graph7c.g6 (see README)")
    classes = defaultdict(list)
    for line in data.splitlines():
        p = graph_poly(7,edges7(line))
        classes[p].append(line.decode())
    intervals = sorted((*bounds(p),p) for p in classes)
    clusters = []
    upper = -1
    for lo,hi,p in intervals:
        if lo > upper:
            clusters.append([])
        clusters[-1].append(p)
        upper = max(upper,hi)
    matches = []
    calls = 0
    for cluster in clusters:
        groups = []
        for p in cluster:
            for group in groups:
                calls += 1
                if energy_certificate(p,group[0])['order'] == 0:
                    group.append(p)
                    break
            else:
                groups.append([p])
        matches.extend(group for group in groups if len(group) > 1)
    sizes = Counter(len(group) for group in matches)
    graphs = Counter(sum(len(classes[p]) for p in group) for group in matches)
    print(f"{sum(map(len,classes.values()))} graphs; {len(classes)} spectra; {calls} exact comparisons")
    print(f"{len(matches)} energies with distinct spectra")
    print("Histogram by number of spectra:", dict(sorted(sizes.items())))
    print("Histogram by number of graphs:", dict(sorted(graphs.items())))
    if '--members' in sys.argv:
        for group in matches:
            print(' | '.join(','.join(classes[p]) for p in group))


if __name__ == '__main__':
    main(sys.argv[1])
