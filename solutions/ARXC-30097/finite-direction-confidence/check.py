"""Exact ridge/padding checks and an independent path comparison for signed noise."""
from fractions import Fraction as F
from itertools import product


def dot(u,v):
    return sum(a*b for a,b in zip(u,v))


def inverse(u,m,v,t,lam):
    a=lam**2+m*u[0]**2+t*v[0]**2
    b=m*u[0]*u[1]+t*v[0]*v[1]
    d=lam**2+m*u[1]**2+t*v[1]**2
    det=a*d-b*b
    return ((d/det,-b/det),(-b/det,a/det))


def bilinear(x,V,y):
    return dot(x,[dot(row,y) for row in V])


def survival(n,c,b,T):
    def inside(i,s):
        return (s-b)**2 <= T*T*(i+c)
    mass={0:1} if inside(0,0) else {}
    for i in range(1,n+1):
        next_mass={}
        for s,count in mass.items():
            for new in (s-1,s+1):
                if inside(i,new):
                    next_mass[new]=next_mass.get(new,0)+count
        mass=next_mass
    rec=sum(mass.values())
    paths=0
    for increments in product((-1,1), repeat=n):
        s=0
        if not inside(0,s):
            continue
        for i,z in enumerate(increments,1):
            s+=z
            if not inside(i,s):
                break
        else:
            paths+=1
    assert paths==rec


if __name__=='__main__':
    ridge=boundary=0
    for m,t in product((1,2,7,30),(0,1,6,25)):
        for u,v,lam in product(((1,0),(2,-1)),((0,0),(0,1),(3,-1),(F(1,8),0)),(F(1),F(2,3))):
            A=inverse(u,0,v,t,lam)
            V=inverse(u,m,v,t,lam)
            h=bilinear(u,A,u)
            g=bilinear(u,A,v)
            d=bilinear(u,V,u)
            assert d==h/(1+m*h)
            assert bilinear(u,V,v)==g/(1+m*h)
            assert m*d==m*h/(1+m*h)
            variance=t*bilinear(u,V,v)**2/d
            assert variance==t*g*g/(h*(1+m*h)) and variance<=1/(1+m*h)
            ridge+=1
    for n,c,b,T in product((1,4,7),(F(1,2),F(2)),(F(0),F(2,3),F(2)),(F(2,3),F(1),F(3,2))):
        survival(n,c,b,T)
        boundary+=1
    print(f'{ridge} exact ridge/switch examples and {boundary} independently enumerated crossing laws passed')
