"""Cross-check arrowhead elimination, covariance matching and information gains with fractions."""
from fractions import Fraction as F
from itertools import product


def covariance(rows, dimension):
    return [[sum(weight*x[i]*x[j] for weight,x in rows) for j in range(dimension)] for i in range(dimension)]


def solve(matrix, rhs):
    a=[[F(x) for x in row]+[F(y)] for row,y in zip(matrix,rhs)]
    for j in range(len(a)):
        pivot=a[j][j]
        assert pivot
        a[j]=[x/pivot for x in a[j]]
        for i in range(len(a)):
            if i!=j:
                factor=a[i][j]
                a[i]=[x-factor*y for x,y in zip(a[i],a[j])]
    return [row[-1] for row in a]


def certify(weights, pilots, fresh):
    d=len(weights)
    dim=d+1
    e0=[1]+[0]*d
    hard=[]
    easy=[]
    design=[]
    noise=[F(0)]*dim
    residual=F(0)
    precision=F(1)
    for j,(z,P,Q) in enumerate(zip(weights,pilots,fresh),1):
        ej=[int(i==j) for i in range(dim)]
        plus=[a+b for a,b in zip(ej,e0)]
        minus=[a-b for a,b in zip(ej,e0)]
        sign=1 if P>=0 else -1
        mixed=plus if sign==1 else minus
        hard.extend([(z,ej),(z,plus),(z,minus)])
        easy.extend([(z,ej),(2*z,ej),(2*z,e0)])
        design.extend([(z,ej),(z,mixed)])
        for i in range(dim):
            noise[i]+=P*ej[i]+Q*mixed[i]
        c=z/(1+2*z)
        residual+=-c*abs(P)+sign*(1-c)*Q
        precision+=z*(1-c)
    assert covariance(hard,dim)==covariance(easy,dim)
    matrix=covariance(design,dim)
    for i in range(dim):
        matrix[i][i]+=1
    assert solve(matrix,noise)[0]==residual/precision
    assert solve(matrix,e0)[0]==1/precision


if __name__=='__main__':
    count=0
    for d in (1,2,3,4):
        for pilots in product((-2,0,3),repeat=d):
            for seed in range(3):
                weights=[F(3+((seed+j)%4),3) for j in range(d)]
                fresh=[F(2*j-seed,3) for j in range(d)]
                certify(weights,pilots,fresh)
                count+=1
    print(f'{count} exact tests of matched covariances, direct ridge solves and posterior variances passed')
