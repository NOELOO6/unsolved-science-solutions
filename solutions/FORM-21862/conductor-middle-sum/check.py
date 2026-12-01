"""Enumerate oriented binary forms and check the counted middle operator exactly."""
from collections import Counter
from math import gcd, isqrt


def reduced(a, b, c):
    while True:
        t = (a-b)//(2*a)
        c, b = c + b*t + a*t*t, b + 2*a*t
        if a <= c:
            return a, abs(b) if a == c else b, c
        a, b, c = c, -b, a


def classes(D):
    out = []
    for a in range(1, isqrt(abs(D)//3)+1):
        for b in range(-a, a+1):
            c, rem = divmod(b*b-D, 4*a)
            if rem == 0 and a <= c and gcd(a, gcd(b,c)) == 1:
                if b >= 0 or (-a < b and a < c):
                    out.append((a,b,c))
    return out


def neighbours(form, p, m):
    a, b, c = form
    # Lines y=r*x, with bases (1,r),(0,p), and the vertical line.
    rows = [(a+b*r+c*r*r,p*(b+2*c*r),p*p*c) for r in range(p)]
    rows.append((p*p*a,p*b,c))
    out = []
    for i, j, k in rows:
        h = gcd(i,gcd(j,k))
        if m*h % p == 0:
            out.append((m*h//p, reduced(i//h,j//h,k//h)))
    return out


def symbol(D,p):
    if p == 2:
        return 0 if D%2 == 0 else (1 if D%8 == 1 else -1)
    if D%p == 0:
        return 0
    return 1 if pow(D%p,(p-1)//2,p) == 1 else -1


def det(matrix):
    """Bareiss determinant, including zero pivots."""
    a = [row[:] for row in matrix]
    sign, last = 1, 1
    for j in range(len(a)-1):
        if not a[j][j]:
            k = next((k for k in range(j+1,len(a)) if a[k][j]),None)
            if k is None:
                return 0
            a[j],a[k] = a[k],a[j]
            sign = -sign
        pivot = a[j][j]
        for k in range(j+1,len(a)):
            for h in range(j+1,len(a)):
                v = a[k][h]*pivot-a[k][j]*a[j][h]
                assert v%last == 0
                a[k][h] = v//last
        last = pivot
    return sign*a[-1][-1]


def verify(D, f0, p, s):
    G = [classes(D*(f0*p**j)**2) for j in range(s+1)]
    verts = [(p**(s-j),q) for j,level in enumerate(G) for q in level]
    pos = {v:i for i,v in enumerate(verts)}
    sets = {v:Counter(neighbours(v[1],p,v[0])) for v in verts}
    kappa = symbol(D,p)
    for j,level in enumerate(G):
        m = p**(s-j)
        down = p if j else p-kappa
        for q in level:
            edges = sets[m,q]
            assert all(v in pos for v in edges)
            assert sum(n for (k,_),n in edges.items() if k==m) == (0 if j else 1+kappa)
            assert sum(n for (k,_),n in edges.items() if k==p*m) == (1 if j else 0)
            if j < s:
                kids = [(v,n) for v,n in edges.items() if v[0]==m//p]
                assert sum(n for _,n in kids) == down
                eps = (3 if D == -3 else 2 if D == -4 else 1) if f0*p**j == 1 else 1
                assert all(n == eps and sets[v][m,q] == 1 for v,n in kids)
    tests = 0
    if len(verts)<=20:
        # n+1 distinct integer evaluations determine the entire monic polynomial.
        for x in range(-len(verts)//2, -len(verts)//2+len(verts)+1):
            a = [[x*int(i==b) - sets[v][u] for b,u in enumerate(verts)]
                 for i,v in enumerate(verts)]
            P = [1,x]
            while len(P)<=s+1:
                P.append(x*P[-1]-p*P[-2])
            b0 = p-kappa
            factor = x*P[s]-(b0*P[s-1] if s else 0)
            H = [[factor*int(q==r)-P[s]*sets[p**s,q][p**s,r]
                  for r in G[0]] for q in G[0]]
            prediction = det(H)
            for r in range(1,s+1):
                prediction *= P[s-r+1]**(len(G[r])-len(G[r-1]))
            assert det(a) == prediction, (D,f0,p,s,x)
            tests += 1
    return len(verts), tests


if __name__ == '__main__':
    tables = forms = evals = 0
    for D in (-3,-4,-7,-8,-11,-15,-19,-20,-23,-24,-31):
        for f0 in (1,2,3):
            for p in (2,3,5):
                if f0%p == 0:
                    continue
                for s in range(4):
                    if -D*(f0*p**s)**2>7000:
                        continue
                    v,e = verify(D,f0,p,s)
                    tables += 1
                    forms += v
                    evals += e
    print(f'{tables} complete level tables; {forms} form rows; {evals} exact determinant identities')
    # Two distinct ring classes with the same upward target at p=3.
    assert neighbours((1,0,45),3,1) == [(3,(1,0,5))]
    assert neighbours((5,0,9),3,1) == [(3,(1,0,5))]
    print('The discriminant-changing scale maps keep the two primitive forms distinct.')
    assert neighbours((3,2,8),2,1) == [(2,(2,-1,3))]
    assert neighbours((3,-2,8),2,1) == [(2,(2,1,3))]
    print('The conjugate primitive forms at discriminant -92 give distinct oriented dyadic targets.')
