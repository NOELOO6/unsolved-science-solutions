"""Small exact checks for local weights, binomial fits, and full Dirichlet two-grid matrices."""
from fractions import Fraction as F
from itertools import combinations, product
from math import comb
from random import Random


def transform(a):
    return list(map(list, zip(*a)))


def matmul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def eliminate(matrix, rhs=None):
    n=len(matrix)
    a=[[F(x) for x in row]+([] if rhs is None else list(rhs[i])) for i,row in enumerate(matrix)]
    det=F(1)
    for j in range(n):
        pivot=next((i for i in range(j,n) if a[i][j]),None)
        if pivot is None:
            assert rhs is None
            return 0
        if pivot!=j:
            a[j],a[pivot]=a[pivot],a[j]
            det=-det
        p=a[j][j]
        det*=p
        a[j]=[x/p for x in a[j]]
        for i in range(n):
            if i!=j:
                t=a[i][j]
                a[i]=[x-t*y for x,y in zip(a[i],a[j])]
    return det if rhs is None else [row[n:] for row in a]


def verify_mesh(M,a):
    n=2*M-1
    A=[[2*(i==j)-(abs(i-j)==1) for j in range(n)] for i in range(n)]
    S=[[(i==j)-F(A[i][j],4) for j in range(n)] for i in range(n)]
    P=[[int(i==2*j+1)+a*(abs(i-2*j-1)==1) for j in range(M-1)] for i in range(n)]
    PtA=matmul(transform(P),A)
    projection=matmul(P,eliminate(matmul(PtA,P),PtA))
    correction=[[(i==j)-projection[i][j] for j in range(n)] for i in range(n)]
    E=matmul(matmul(S,correction),S)
    k=2*a
    zs={2:[F(1,2)],3:[F(1,4),F(3,4)]}[M]
    rates=[(1+(3-6*k+k*k)*z+(3*k*k-2*k)*z*z)/(4*(1+(k*k-2*k)*z)) for z in zs]
    for x in (F(-1),F(0),F(1,4),F(1,2),F(1),F(3)):
        expected=(x-F(1,4))*x**(M-1)
        for r in rates:
            expected*=x-r
        assert eliminate([[x*(i==j)-E[i][j] for j in range(n)] for i in range(n)])==expected


def possible(scores,K):
    for i,j in combinations(range(len(scores)),2):
        a,b=scores[i]
        c,d=scores[j]
        det=a*d-b*c
        if not det:
            continue
        rest=[x for k,x in enumerate(scores) if k not in (i,j)]
        for weights in product((1,K),repeat=len(rest)):
            rx=-sum(w*g[0] for w,g in zip(weights,rest))
            ry=-sum(w*g[1] for w,g in zip(weights,rest))
            wi=(d*rx-c*ry)/F(det)
            wj=(a*ry-b*rx)/F(det)
            if 1<=wi<=K and 1<=wj<=K:
                return True
    return False


def weight_test(scores):
    ratios=[F(1)]
    for a,b in scores:
        for x,y in ((a,b),(-a,-b),(b,-a),(-b,a)):
            dots=[x*i+y*j for i,j in scores]
            pos=sum(max(0,z) for z in dots)
            neg=sum(max(0,-z) for z in dots)
            if pos and not neg:
                assert not possible(scores,F(100))
                return
            if neg:
                ratios.append(F(pos,neg))
    ratio=max(ratios)
    assert possible(scores,ratio)
    if ratio>1:
        assert not possible(scores,(1+ratio)/2)


if __name__=='__main__':
    rng=Random(7180)
    for _ in range(60):
        scores=[(1,0),(0,1)]+[(rng.randrange(-5,6),rng.randrange(-5,6)) for j in range(3)]
        weight_test(scores)
    for eta in range(1,33):
        t=2*eta
        C=[F(comb(2*t,t+j),4**t) for j in range(3)]
        assert 2*C[1]/(C[0]+C[2])-1==F(t-1,t*t+t+1)
        for tau in (F(0),F(1,8),F(2),F(15)):
            a=(C[1]+tau)/(C[0]+C[2]+2*tau)
            assert 2*a-1==(2*C[1]-C[0]-C[2])/(C[0]+C[2]+2*tau)
    for M,a in product((2,3),(F(-1),F(0),F(1,3),F(1,2),F(4,7),F(3,2))):
        verify_mesh(M,a)
    print('60 directional threshold/LP comparisons, 160 binomial and soft-weight equalities, 72 exact characteristic determinants passed')
