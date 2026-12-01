"""Finite-volume checks of the walk's fiber Green function and energy bounds."""
from fractions import Fraction as Q
from itertools import product
from math import comb, pi, sqrt

def fiber(q):
    """Reciprocal effective conductance on a finite strip grounded just outside."""
    mid = len(q)//2
    sides = []
    for side in (q[:mid], q[:mid:-1]):
        k = Q(1)
        for potential in side:
            k = (k + potential)/(1 + k + potential)
        sides.append(k)
    return 1/(q[mid]+sum(sides))

def dense_fiber(q):
    n = len(q)
    matrix = [[Q(2)+q[i] if i==j else Q(-int(abs(i-j)==1)) for j in range(n)]
              +[Q(i==n//2)] for i in range(n)]
    for i in range(n):
        pivot = matrix[i][i]
        matrix[i] = [v/pivot for v in matrix[i]]
        for j in range(n):
            if i != j and matrix[j][i]:
                w = matrix[j][i]
                matrix[j] = [v-w*u for v,u in zip(matrix[j],matrix[i])]
    return matrix[n//2][-1]

def threshold(q):
    mid = len(q)//2
    for r in range(1,mid+1):
        if r*sum(q[mid-r:mid+r+1]) >= 1:
            return r
    return mid+1

def constant_half(q):
    # Avoid cancellation at small q.
    return 2*sqrt(q)/(sqrt(q+4)+sqrt(q))

def two_media(s, lam, left, center, right):
    def load(h): return lam*h + s*(2+2*h)
    return 1/(load(center)+constant_half(load(left))+constant_half(load(right)))

def walk_returns(h, steps):
    """Direct discrete walk with dyadic transition probabilities."""
    current={(0,0):Q(1)}
    origin=[current[0,0]]
    for _ in range(steps):
        new={}
        for (x,y),value in current.items():
            p=1/(2+2*h(y))
            for loc,w in (((x,y+1),p),((x,y-1),p),((x+1,y),Q(1,2)-p),((x-1,y),Q(1,2)-p)):
                if w:
                    new[loc]=new.get(loc,0)+w*value
        current=new;origin.append(current.get((0,0),0))
    return origin

def main():
    checks=0
    for profile in product((0,1,7),repeat=5):
        h=list(map(Q,profile))
        for t in (Q(0),Q(1,9),Q(1),Q(4)):
            q=[t*v for v in h]
            g=fiber(q)
            assert g == dense_fiber(q)
            r=threshold(q)
            assert g <= 4*r
            if r>=2:
                assert g >= Q(r,4)
            checks+=1
    returns=walk_returns(lambda _:Q(1),18)
    for n in range(10):
        assert returns[2*n] == Q(comb(2*n,n)**2,16**n)
    assert not any(returns[1::2])
    s=1e-10
    for left,right in ((1,1),(0,1),(2,5),(0,0)):
        for u in (0,1,2,7):
            lam=s*u*u
            predicted=1/(sqrt(2+2*left+left*u*u)+sqrt(2+2*right+right*u*u))
            assert abs(sqrt(s)*two_media(s,lam,left,1,right)-predicted)<0.0001
    for h in (0.25,1,3):
        for u in (0,1,2,7):
            lam=sqrt(s)*u*u
            predicted=1/(2*sqrt(2)+h*u*u)
            assert abs(sqrt(s)*two_media(s,lam,0,h,0)-predicted)<0.0001
    print(f'{checks} exact strip inverses and threshold comparisons; 10 exact grid returns; '
          '28 scaled resolvent checks in two-media and single-comb environments.')

if __name__=='__main__':
    main()
