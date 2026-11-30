"""Rational lower certificate for cubic-ice configurations per vertex."""
from collections import Counter, deque
from fractions import Fraction as F
from itertools import combinations
import json


DIRECTIONS = ((1,1,1), (1,-1,-1), (-1,1,-1), (-1,-1,1))
ORIGIN = (0,0,0)
# Clisby's diamond SAP counts per vertex, Guttmann and Jensen, Table 16.12.
PUBLISHED = dict(zip(range(6,36,2), (
    2,3,24,94,582,3126,19402,118110,759846,4930656,32852424,
    221672022,1519813822,10538532360,73902970188)))


def neighbors(vertex):
    sign = 1 if vertex[0]%2 == 0 else -1
    return [tuple(x+sign*y for x,y in zip(vertex,d)) for d in DIRECTIONS]


class Ball:
    def __init__(self, radius):
        nodes = {ORIGIN}
        front = {ORIGIN}
        for _ in range(radius):
            front = {w for v in front for w in neighbors(v)} - nodes
            nodes.update(front)
        self.points = sorted(nodes)
        self.index = {p:i for i,p in enumerate(self.points)}
        self.adj = [[self.index[w] for w in neighbors(v) if w in self.index]
                    for v in self.points]
        self.bits = [1 << i for i in range(len(self.points))]

    def distances_to(self, end, excluded):
        far = len(self.adj)+1
        dist = [far]*len(self.adj)
        dist[end] = 0
        queue = deque([end])
        while queue:
            v = queue.popleft()
            for w in self.adj[v]:
                if w not in excluded and dist[w] == far:
                    dist[w] = dist[v]+1
                    queue.append(w)
        return dist

    def lobes(self, start, end, limit, ordered=False):
        origin = self.index[ORIGIN]
        a,b = self.index[start], self.index[end]
        dist = self.distances_to(b,{origin})
        adj,bits = self.adj,self.bits
        families = {n:[] for n in range(6,limit+1,2)}

        path = [origin, a]
        def visit(v, length, used):
            if v == b:
                item = tuple(path) if ordered else (used ^ bits[origin])
                families[length+1].append(item)
                return
            for w in adj[v]:
                bit = bits[w]
                if not used & bit and length+2+dist[w] <= limit:
                    if ordered:
                        path.append(w)
                    visit(w,length+1,used|bit)
                    if ordered:
                        path.pop()

        visit(a,1,bits[origin]|bits[a])
        return families


def two_polygon_counts(first, second, cutoff):
    eights, theta_labels = Counter(), Counter()
    for i,left in first.items():
        for j,right in second.items():
            if i>j or i+j>cutoff:
                continue
            tally = [0, 0]
            for a in left:
                for b in right:
                    shared = a & b
                    if not shared:
                        tally[0] += 1
                    elif shared & (shared-1) == 0:
                        tally[1] += 1
            # Six unordered choices of branches for the first lobe. Equal
            # lengths double-count the two choices of first lobe.
            orientations = 3 if i==j else 6
            eights[i,j] = orientations*tally[0]
            # A theta label has two junctions at which it can be rooted.
            theta_labels[i,j] = F(orientations*tally[1], 2)
    return eights, theta_labels


def three_polygon_chains(middle_limit=12, end_limit=10, total_limit=28):
    """Count three-lobe chains per vertex, rooting at either contact."""
    ball = Ball((middle_limit+end_limit)//2)
    bits = ball.bits
    middle = ball.lobes(DIRECTIONS[0], DIRECTIONS[1], middle_limit, ordered=True)
    shapes = {}
    for a,b in combinations(range(4),2):
        families = ball.lobes(DIRECTIONS[a], DIRECTIONS[b], end_limit, ordered=True)
        shapes[a,b] = {k:[tuple(ball.points[i] for i in path[1:]) for path in paths]
                       for k,paths in families.items()}
    translations = {}

    def end_lobes(v, branches):
        key = (v,branches)
        if key not in translations:
            p = ball.points[v]
            sign = 1 if p[0]%2 == 0 else -1
            def translated_mask(path):
                return sum(bits[ball.index[tuple(x+sign*y for x,y in zip(p,q))]]
                           for q in path)
            translations[key] = {k:[translated_mask(path) for path in paths]
                                 for k,paths in shapes[branches].items()}
        return translations[key]

    origin = ball.index[ORIGIN]
    root_ends = end_lobes(origin,(2,3))
    counts = Counter()
    for n,paths in middle.items():
        for path in paths:
            central = sum(bits[i] for i in path)
            first = {k:[mask|bits[origin] for mask in group if not mask & central]
                     for k,group in root_ends.items()}
            for step,v in enumerate(path[1:], start=1):
                near = neighbors(ball.points[v])
                used = {ball.points[path[step-1]],ball.points[path[(step+1)%n]]}
                branches = tuple(i for i,p in enumerate(near) if p not in used)
                second = end_lobes(v,branches)
                for j,group in second.items():
                    right = [mask|bits[v] for mask in group if not mask & central]
                    for i,left in first.items():
                        if i+j+n <= total_limit:
                            counts[n+i+j] += sum(1 for a in left for b in right if not a&b)
    # Six central branch pairs at the root and two possible roots per chain.
    return {k:3*c for k,c in counts.items()}


def exponential_average_lower(x):
    # Integral over [0,1] of exp(-t*x), using its degree-seven Taylor minorant.
    term = total = F(1)
    for j in range(1,8):
        term *= -x/(j+1)
        total += term
    return total


def lower_bound(species):
    # (edge count, number of four-valent vertices, objects per site, activity)
    edge_load = sum(c*k*z/2 for k,h,c,z in species)
    wedge_load = sum(c*(k+4*h)*z/6 for k,h,c,z in species)
    total = F(0)
    for k,h,c,z in species:
        conflicts = k*edge_load - (k-1)*wedge_load - z
        assert conflicts >= 0
        total += c*(z*exponential_average_lower(conflicts)-z*z/2)
    assert total > 0
    term = exponent = F(1)
    for j in range(1,8):
        term *= total/j
        exponent += term
    return F(3,2)*exponent


def main():
    ball = Ball(9)
    first = ball.lobes(DIRECTIONS[0], DIRECTIONS[1],18)
    second = ball.lobes(DIRECTIONS[2], DIRECTIONS[3],18)
    enumerated = {}
    for n,lobes in first.items():
        c, remainder = divmod(6*len(lobes),n)
        assert remainder==0 and len(lobes)==len(second[n]) and c==PUBLISHED[n]
        enumerated[n] = c
    eights, thetas = two_polygon_counts(first,second,32)
    special = [(i+j,1,c,F(8,3**(i+j))) for (i,j),c in eights.items()]
    special += [(i+j,2,c,F(26,3**(i+j))) for (i,j),c in thetas.items() if c]
    chains = three_polygon_chains()
    special += [(k,2,c,F(64,3**k)) for k,c in chains.items() if c]
    def singles(counts):
        return [(k,0,c,F(1,3**k)) for k,c in counts.items()]
    def round_down(x):
        return F(x.numerator*10**9//x.denominator,10**9)
    standalone = round_down(lower_bound(singles(enumerated)+special))
    full = round_down(lower_bound(singles(PUBLISHED)+special))
    print("Enumerated-only lower endpoint:", standalone)
    print("Figure-eight and theta labels per vertex:", sum(eights.values()), sum(thetas.values()))
    print("Three-polygon chains per vertex:", sorted(chains.items()))
    # Upper endpoint from Chen and Ran, equation (4).
    print(json.dumps([str(full),"1.52769873835"]))


if __name__ == "__main__":
    main()
