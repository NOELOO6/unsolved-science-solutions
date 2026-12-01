"""Exact geometric checks on rational time rectangles and incidence patterns."""
from fractions import Fraction as F
from itertools import combinations, product


def rectangles(k):
    grid=[F(i,3) for i in range(3,7)]
    intervals=[(F(0),v) for v in grid] if k==1 else [(u,v+2) for u in grid for v in grid]
    items=list(product(grid,intervals))
    count=0
    for (s,(u,v)),(t,(w,y)) in product(items,repeat=2):
        overlap=min(s,t)*(min(v,y)-max(u,w))
        A=s*(v-u)
        B=t*(y-w)
        diff=A+B-2*overlap
        separation=abs(s-t)+abs(u-w)+abs(v-y)
        assert overlap>=1 and diff>=separation
        assert A*B-overlap**2==overlap*diff+(A-overlap)*(B-overlap)
        assert A*B-overlap**2>=separation
        count+=1
    return count


def determinant(mat):
    a=[[F(x) for x in row] for row in mat]
    d=F(1)
    for k in range(len(a)):
        i=next((i for i in range(k,len(a)) if a[i][k]),None)
        if i is None:
            return 0
        if i!=k:
            a[k],a[i]=a[i],a[k]
            d=-d
        d*=a[k][k]
        for j in range(k+1,len(a)):
            factor=a[j][k]/a[k][k]
            a[j]=[x-factor*y for x,y in zip(a[j],a[k])]
    return d


def patterns():
    n=6
    edges=list(combinations(range(n),2))
    count=0
    for selected in combinations(edges,3):
        # Covariance of fixed-s increments, from their overlap lengths.
        G=[[max(0,min(v,y)-max(u,w)) for w,y in selected] for u,v in selected]
        roots=list(range(n))
        def root(i):
            while roots[i]!=i:
                i=roots[i]
            return i
        independent=True
        for i,j in selected:
            x,y=root(i),root(j)
            if x==y:
                independent=False
            roots[x]=y
        assert (determinant(G)>0)==independent
        count+=1
    return count


if __name__=='__main__':
    print(rectangles(1)+rectangles(2),'covariance/separation checks;',patterns(),'time-incidence determinant checks')
