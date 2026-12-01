"""Exact small matrices and thresholds, plus numerical checks of the proved peak law."""
from collections import Counter
from itertools import permutations, product
from math import comb, pi, sqrt


def polynomial(b):
    row = [[1]]
    for i in range(1,len(b)+1):
        p = [0]+row[-1]
        for j,c in enumerate(b[:i],1):
            if c:
                for k,v in enumerate(row[i-j]):
                    p[k] -= c*v
        row.append(p)
    return row[-1]


def determinant(b,z):
    n = len(b)
    value = 0
    for perm in permutations(range(n)):
        term = (-1)**sum(perm[i]>perm[j] for i in range(n) for j in range(i+1,n))
        for i,j in enumerate(perm):
            d = j-i
            if d >= 0:
                term *= (z if d == 0 else 0)-(-1)**d*b[d]
            else:
                term *= int(d == -1)
        value += term
    return value


def envelope(n,h):
    d = n-h+1
    assert 1 <= h <= n
    def coefficient(k):
        return sum(comb(k+ell,ell)*comb(n-k-ell*d+ell-1,ell-1)
                   for ell in range(1,(n-k)//d+1))
    return max(1,max(coefficient(k) for k in range(h)))


def peak(p):
    return max((abs(a),i) for i,a in enumerate(p))


def census(n):
    return Counter(peak(polynomial(b)) for b in product((-1,0,1), repeat=n))


def threshold(h):
    lo,hi = h,2*h-1
    while lo < hi:
        mid = (lo+hi)//2
        if envelope(mid,h) <= h:
            hi = mid
        else:
            lo = mid+1
    return lo


def pure_prefixes(table,prefix=()):
    """Shortest prefixes on which the height is constant, for a computed finite census."""
    heights = {h for h in table.values()}
    if len(heights) == 1:
        return [(prefix,heights.pop())]
    result = []
    for t in (-1,0,1):
        child = {w:h for w,h in table.items() if w[len(prefix)]==t}
        result += pure_prefixes(child,prefix+(t,))
    return result


def check():
    digits = (-1,0,1)
    dets = words = 0
    for n in range(1,9):
        bins = Counter()
        for b in product(digits,repeat=n):
            p = polynomial(b)
            bins[peak(p)[0]] += 1
            words += 1
            if n<=4:
                for z in range(-2,3):
                    assert sum(a*z**k for k,a in enumerate(p))==determinant(b,z)
                    dets += 1
            neg = tuple((-1)**i*t for i,t in enumerate(b,1))
            assert polynomial(neg) == [(-1)**(n-k)*a for k,a in enumerate(p)]
        for h in range(1,n+1):
            actual = sum(v for a,v in bins.items() if a<=h)
            assert (actual==3**h) == (envelope(n,h)<=h)
            assert envelope(n,h)==peak(polynomial((0,)*(n-h)+(-1,)*h))[0]
    table = {w:peak(polynomial(w))[0] for w in product(digits,repeat=4)}
    print('order four (height,peak degree):',sorted(census(4).items()))
    print('order four shortest pure prefix counts:',sorted(Counter(h for _,h in pure_prefixes(table)).items()))
    for h in range(1,71):
        n = threshold(h)
        assert envelope(n,h) <= h and (n == h or envelope(n-1,h)>h)
    alpha = .5-sqrt(5)/10
    v = 3*sqrt(5)/25
    c = 1/sqrt(2*pi*v)
    shift = -17/30 + sqrt(5)/5
    correction = -2/3 + 487*sqrt(5)/3240
    prev,row = [1],[1,1]
    for n in range(2,501):
        following = [0]+row
        for i,x in enumerate(row):
            following[i] += 2*x
        for i,x in enumerate(prev,1):
            following[i] -= x
        prev,row=row,following
        if n>=30:
            height,degree = peak(row)
            target = n*alpha+shift
            assert abs(degree-target)<0.6
            fitted = 1+(correction-(target-round(target))**2/(2*v))/n
            observed = (height/sum(row))*sqrt(n)/c
            assert abs(observed-fitted)*n**2 < 2
    print(f'{words} matrix words, {dets} independent determinant evaluations, 70 exact cutoffs, '
          '471 peak-location and oscillation checks')


if __name__ == '__main__':
    check()
