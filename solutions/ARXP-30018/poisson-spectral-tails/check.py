"""Small exact checks of the common-neighbor bound and packet modes."""
from fractions import Fraction as F
from itertools import combinations, product
from random import Random


def psd(matrix):
    # Exact symmetric elimination; a zero diagonal must have zero row.
    a=[row[:] for row in matrix]
    while a:
        pivot=a[0][0]
        if pivot<0 or (not pivot and any(a[0])):
            return False
        a=[[a[i][j]-(a[i][0]*a[0][j]/pivot if pivot else 0)
            for j in range(1,len(a))] for i in range(1,len(a))]
    return True


rng=Random(311)
bounds=0
for n in range(2,9):
    for _ in range(20):
        w=[[F(0) for _ in range(n)] for _ in range(n)]
        for i,j in combinations(range(n),2):
            w[i][j]=w[j][i]=F(rng.randrange(5),rng.randrange(1,5))
        cap=max((sum(max(w[i][k],w[j][k]) for k in range(n))
                 for i,j in combinations(range(n),2) if w[i][j]),default=0)
        shifted=[[cap-sum(w[i]) if j==i else w[i][j] for j in range(n)] for i in range(n)]
        assert psd(shifted)
        bounds+=1

packets=0
for m,diag,cross in product(range(1,7),(-1,0,2),(-3,1,4)):
    # Matrix-valued within-cloud and cross-cloud bonds use different eigenbases.
    a=[[diag,2],[2,-diag]]
    b=[[cross+1,1],[1,cross+1]]
    for v,lam in [([1,-1],cross),([1,1],cross+2)]:
        u=[v if i<m else [-x for x in v] for i in range(2*m)]
        for i in range(2*m):
            result=[0,0]
            for j in range(2*m):
                mat=a if (i<m)==(j<m) else b
                for l in range(2):
                    result[l]+=sum(mat[l][h]*(u[i][h]-u[j][h]) for h in range(2))
            assert result==[2*m*lam*x for x in u[i]]
        packets+=1

# Test the finite-rank cut used in the eigenvalue counting estimate.
thresholds=0
for n in range(4,16):
    x=sorted(rng.sample(range(48),n)); r=6
    edges=[(i,j) for i,j in combinations(range(n),2) if x[j]-x[i]<=r]
    for threshold in range(2,7):
        bad={i for i in range(n) if sum(abs(z-x[i])<=2*r for z in x)>=threshold}
        touched={i for e in edges if bad.intersection(e) for i in e}
        assert all(sum(abs(z-x[i])<=3*r for z in x)>=threshold for i in touched)
        thresholds+=1
print(f'{bounds} exact weighted spectral bounds, {packets} tensor packet modes, {thresholds} deletion estimates')
