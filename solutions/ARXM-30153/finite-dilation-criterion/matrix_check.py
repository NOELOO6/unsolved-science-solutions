"""Independently form A*G+GA and compare the optimal metric to perturbed radii."""
from fractions import Fraction as F
from itertools import product
from math import cos, sin, sqrt, pi
from random import Random

def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]

def adjoint(a):
    return [[x.conjugate() for x in col] for col in zip(*a)]

def det(a,b,m,delta,x,z):
    A = [[a,m],[0,b+1j*delta]]
    G = [[1+x,z],[z.conjugate(),1-x]]
    u,v = multiply(adjoint(A),G), multiply(G,A)
    h = [[i+j for i,j in zip(s,t)] for s,t in zip(u,v)]
    return (h[0][0]*h[1][1]-h[0][1]*h[1][0]).real

checked = tight = nearby = 0
rng = Random(14071142)
for a,b,m,delta in product(range(4), range(4), range(1,9), (0,1,3)):
    d = sqrt(m*m+(b-a)**2+delta*delta)
    q = a*b
    r = ((m*m-4*q)/(m*d + 2*sqrt(q)*sqrt((a+b)**2+delta**2))) if m*m>4*q else 0
    direction = (-(m/d), -(b-a-1j*delta)/d)
    x,z = direction
    if r < 1:
        assert det(a,b,m,delta,r*x,r*z) >= -1e-8
        checked += 1
    if r > 0:
        assert abs(det(a,b,m,delta,r*x,r*z)) < 1e-8
        tight += 1
        for frac in (.2,.7,.98):
            rr = frac*r
            optimum = det(a,b,m,delta,rr*x,rr*z)
            assert optimum < 0
            for _ in range(3):
                u = rng.uniform(-1,1)
                angle = rng.uniform(0,2*pi)
                v = sqrt(1-u*u)*complex(cos(angle),sin(angle))
                assert det(a,b,m,delta,rr*u,rr*v) <= optimum+1e-8
                nearby += 1
for a in range(1,5):
    for m in range(2*a+1, 21):
        r = F(m*m-4*a*a,m*m+4*a*a)
        assert (1+r)/(1-r) == F(m*m,4*a*a)
print(checked, 'finite generator metrics,', tight, 'tight determinants,', nearby, 'smaller-radius comparisons')
