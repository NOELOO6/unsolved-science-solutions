"""Reconstruct endpoint joint states and measure spins in the computational basis."""
from math import sqrt
from random import Random

rng=Random(43)
def dot(a,b): return sum(x*y for x,y in zip(a,b))
def norm(x): return sqrt(dot(x,x))
def cross(a,b): return [a[1]*b[2]-a[2]*b[1],a[2]*b[0]-a[0]*b[2],a[0]*b[1]-a[1]*b[0]]
def scale(c,x): return [c*y for y in x]
def add(x,y): return [a+b for a,b in zip(x,y)]
def outer(x): return [[a*b.conjugate() for b in x] for a in x]
def vec(): return [rng.uniform(-1,1) for _ in range(3)]

bell=([0,1,-1,0],[-1,0,0,1],[1j,0,0,1j],[0,1,1,0])
def from_bell(z):
    return [sum(c*v[i] for c,v in zip(z,bell))/sqrt(2) for i in range(4)]

def check(d,l,p,t):
    D=norm(d)
    dl=dot(d,l)/(D*D)
    perp=add(l,scale(-dl,d))
    L=norm(perp)
    v=scale(t/L,perp) if L>1e-14 else [0]*3
    e=scale(-2*p/(D*D),cross(d,v))
    z=[(x+1j*y)/2 for x,y in zip(d,e)]
    terms=[(1,from_bell([sqrt(p)]+scale(1/sqrt(p),z)))]
    q=add(l,scale(-1,v))
    mass=norm(q)
    if mass>1e-12:
        direction=scale(1/mass,q)
        axis=[int(i==min(range(3),key=lambda j: abs(direction[j]))) for i in range(3)]
        a=cross(direction,axis)
        a=scale(1/norm(a),a)
        b=cross(direction,a)
        terms.append((mass,from_bell([0]+[(x+1j*y)/sqrt(2) for x,y in zip(a,b)])))
    rho=[[0j]*4 for _ in range(4)]
    for weight,ket in terms:
        mat=outer(ket)
        for i in range(4):
            for j in range(4):
                rho[i][j]+=weight*mat[i][j]
    assert abs(sum(rho[i][i] for i in range(4))-1)<1e-8
    for site,sign in [(0,1),(1,-1)]:
        def entry(i,j):
            return sum(rho[2*i+k][2*j+k] if site==0 else rho[2*k+i][2*k+j] for k in range(2))
        mean=[entry(0,1).real,-entry(0,1).imag,(entry(0,0)-entry(1,1)).real/2]
        assert norm(add(mean,scale(-0.5,add(l,scale(sign,d)))))<1e-8
    assert abs((rho[1][1]+rho[2][2]-rho[1][2]-rho[2][1])/2-p)<1e-8

def trace(p,D,L,h):
    low,high=0.,L
    for _ in range(50):
        t=(low+high)/2
        if 2*p*t/(D*D) < (L-t)/sqrt(h*h+(L-t)**2): low=t
        else: high=t
    t=(low+high)/2
    return p+D*D/(4*p)+p*t*t/(D*D)+sqrt(h*h+(L-t)**2),t

count=0
for _ in range(32):
    m1,m2=vec(),vec()
    m1,m2=(scale(rng.uniform(0.06,0.46)/norm(x),x) for x in (m1,m2))
    l,d=add(m1,m2),add(m1,scale(-1,m2))
    D=norm(d)
    h=abs(dot(l,d))/D
    L=sqrt(dot(l,l)-h*h)
    center=0.25-dot(m1,m2) # singlet probability of the positive product
    assert trace(center,D,L,h)[0]<1
    for outside in (1e-12,1.):
        inside=center
        for _ in range(57):
            p=(inside+outside)/2
            if trace(p,D,L,h)[0]<=1: inside=p
            else: outside=p
        p=inside
        _,t=trace(p,D,L,h)
        u=L-t
        left=2*u*t*sqrt(h*h+u*u)
        right=D*D*u*u+t*t*u*u+(L*L-u*u)*(h*h+u*u)
        assert abs(left-right)<1e-10
        check(d,l,p,t)
        count+=1
print(f'{count} extremal joint states reconstructed and independently measured')
