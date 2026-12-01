"""Exact reliability curves. Use Fraction for a rational failure probability."""
from collections import deque
from fractions import Fraction
from itertools import combinations


def distinguishing_masks(adj):
    n = len(adj)
    distances = []
    for s in range(n):
        d = [-1]*n
        d[s] = 0
        queue = deque([s])
        while queue:
            u = queue.popleft()
            for v in adj[u]:
                if d[v] == -1:
                    d[v] = d[u]+1
                    queue.append(v)
        if -1 in d:
            raise ValueError('The graph must be connected')
        distances.append(d)
    return {sum(1<<s for s,d in enumerate(distances) if d[u] != d[v])
            for u,v in combinations(range(n),2)}


def brute_curve(n,cuts,q):
    """Independent weighted subset transform for small input graphs."""
    q = Fraction(q)
    fail, stay = q.numerator, q.denominator-q.numerator
    vals = [stay**s.bit_count() if all(c&s for c in cuts) else 0 for s in range(1<<n)]
    for i in range(n):
        step = 1<<i
        for hi in range(step,1<<n,2*step):
            for m in range(hi,hi+step):
                vals[m] += fail*vals[m-step]
    best = [0]*(n+1)
    for s,v in enumerate(vals):
        k = s.bit_count()
        best[k] = max(v,best[k])
    return [Fraction(v,q.denominator**k) for k,v in enumerate(best)]


def path_curve(n,q):
    if n <= 1:
        return [Fraction(1)]*(n+1)
    return [Fraction(0)]+[1-q**k-max(0,k-2)*(1-q)*q**(k-1) for k in range(1,n+1)]


def cycle_curve(n,q):
    out = [Fraction(0)]*2
    for k in range(2,n+1):
        bad_pairs = 0 if n%2 else max(0,k-n//2)
        out.append(1-q**k-k*(1-q)*q**(k-1)-bad_pairs*(1-q)**2*q**(k-2))
    return out


def terminal_groups(adj):
    groups = []
    for v,neighbors in enumerate(adj):
        if len(neighbors)<3:
            continue
        legs = []
        for u in neighbors:
            parent, node = v,u
            leg = [u]
            while len(adj[node])==2:
                nxt = next(w for w in adj[node] if w != parent)
                parent,node = node,nxt
                leg.append(node)
            if len(adj[node])==1:
                legs.append(leg)
        if len(legs)>=2:
            groups.append(legs)
    return groups


def local_curve(legs,q):
    counts = [0]*len(legs)
    out = [Fraction(0)]
    for _ in range(sum(map(len,legs))):
        i = min((i for i,leg in enumerate(legs) if counts[i]<len(leg)),
                key=lambda i:counts[i])
        counts[i] += 1
        zero,one = Fraction(1),Fraction(0)
        for t in counts:
            a = q**t
            zero,one = zero*(1-a), one*(1-a)+zero*a
        out.append(zero+one)
    return out


def tree_curve(adj,q):
    """Maximum success for every installed budget, in quadratic arithmetic time."""
    q = Fraction(q)
    if not 0 <= q < 1:
        raise ValueError('Use a failure probability in [0,1)')
    n = len(adj)
    groups = terminal_groups(adj)
    if not groups:
        return path_curve(n,q)
    budgets = [len(g)-1 for g in groups]
    curves = [local_curve(g,q) for g in groups]
    beta = sum(budgets)
    total = Fraction(1)
    for i,t in enumerate(budgets):
        total *= curves[i][t]
    ans = [Fraction(0)]*beta+[total]
    while len(ans)<=n:
        candidates = [i for i,t in enumerate(budgets) if t+1<len(curves[i])]
        if candidates:
            def ratio(i):
                t = budgets[i]
                return curves[i][t+1]/curves[i][t]
            i = max(candidates,key=ratio)
            total *= ratio(i)
            budgets[i] += 1
        ans.append(total)
    return ans


def grid_cuts(m,n):
    """Complements of the axis-line and opposite-quadrant bisectors."""
    pts = [(x,y) for x in range(m) for y in range(n)]
    def mask(pred):
        return sum(1<<j for j,(x,y) in enumerate(pts) if pred(x,y))
    cuts = {mask(lambda x,y: x != i) for i in range(1,m-1)}
    cuts.update(mask(lambda x,y:y != j) for j in range(1,n-1))
    full = (1<<(m*n))-1
    for i in range(m-1):
        for j in range(n-1):
            same = mask(lambda x,y:(x<=i)==(y<=j))
            cuts.update((same,full^same))
    return cuts


def installed_reliability(vertices,cuts,q):
    """Inclusion-exclusion, combining equal unions of landmark failures."""
    masks = set()
    for c in cuts:
        m = sum(1<<j for j,v in enumerate(vertices) if c>>v & 1)
        if not m:
            return Fraction(0)
        masks.add(m)
    minimal = [m for m in masks if not any(d!=m and d&m==d for d in masks)]
    coeffs = {0:1}
    for m in minimal:
        updated = coeffs.copy()
        for u,c in coeffs.items():
            v = u|m
            updated[v] = updated.get(v,0)-c
        coeffs = {u:c for u,c in updated.items() if c}
    return sum(c*q**u.bit_count() for u,c in coeffs.items())


def grid_best(m,n,k,q):
    if k>m*n:
        raise ValueError('Budget exceeds the number of grid vertices')
    if min(m,n)==1:
        return path_curve(m*n,q)[k]
    m,n = min(m,k+2),min(n,k+2)
    cuts = grid_cuts(m,n)
    return max(installed_reliability(s,cuts,q) for s in combinations(range(m*n),k))


def cube_best(d,k,q):
    """Search coordinate types up to translations and coordinate permutations."""
    if k>2**d:
        raise ValueError('Budget exceeds the number of cube vertices')
    if d==0:
        return Fraction(1)
    if k==0 or d>2**(k-1):
        return Fraction(0)
    ans = Fraction(0)
    for columns in combinations(range(1<<(k-1)),d):
        rows = [sum(((c<<1)>>i & 1)<<j for j,c in enumerate(columns)) for i in range(k)]
        if len(set(rows)) != k:
            continue
        # A nonzero ternary difference is specified by disjoint positive
        # and negative supports. Its sign can be fixed by its first entry.
        cuts = set()
        for supp in range(1,1<<d):
            first = supp & -supp
            neg = supp ^ first
            while True:
                cut = sum(1<<i for i,row in enumerate(rows)
                          if ((row ^ neg)&supp).bit_count()*2 != supp.bit_count())
                cuts.add(cut)
                if neg==0:
                    break
                neg = (neg-1)&(supp^first)
        ans = max(ans,installed_reliability(range(k),cuts,q))
    return ans
