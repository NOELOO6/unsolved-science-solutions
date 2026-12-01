"""Independent exact matrices for inverse dimer fields and slot sectors."""
from fractions import Fraction as F
from itertools import product, combinations


def circle(q):
    return (1-q*q)/(1+q*q), 2*q/(1+q*q)


def apply(a,x):
    return [sum(t*u for t,u in zip(row,x)) for row in a]


def dot(x,y):
    return sum(a*b for a,b in zip(x,y))


def det(a):
    if len(a)==1:
        return a[0][0]
    return sum((-1)**j*x*det([row[:j]+row[j+1:] for row in a[1:]])
               for j,x in enumerate(a[0]))


fibers = 0
for ratio, slope, coupling, offset in product((F(1,8), F(1,5), F(2,7)),
        (F(1,5), F(3,5), F(1), F(4)), (F(-2),F(1),F(3)), (0,F(1,2),F(7))):
    s,t = circle(ratio)
    t *= 1 if coupling>0 else -1
    c,y = circle(slope)
    m,a = s*s-t*t,2*s*t
    gap = coupling*(1-c)/(2*a)
    x = coupling*y*(s+t)/(2*(s-t))
    z1,z2 = m*gap/2+offset,m*gap/2-offset
    # Build the physical matrix independently from the local Pauli matrices.
    signs = [1,-1]
    states = list(product(range(2),repeat=2))
    h = []
    for i,j in states:
        row=[]
        for k,l in states:
            xx,zz = (i!=k), (j!=l)
            sz1,sz2 = (i==k)*signs[i],(j==l)*signs[j]
            yy = -signs[i]*signs[j]*xx*zz
            exch = coupling*(c*(xx*zz+sz1*sz2)+yy+y*(xx*sz2-sz1*zz))/4
            row.append(exch-((x*xx+z1*sz1)*(j==l)+(-x*zz+z2*sz2)*(i==k))/2)
        h.append(row)
    psi = [s,0,0,t]
    energy = coupling*c/4-gap/2
    assert apply(h,psi)==[energy*b for b in psi]
    basis=[[t,0,0,-s],[0,1,0,0],[0,0,1,0]]
    mat=[[dot(v,apply(h,w))-energy*dot(v,w) for w in basis] for v in basis]
    u=coupling*(1-c)*(1+a)/(4*a)
    v=coupling*(1+a)*(1-3*a-(1+a)*c)/(4*a*(1-a))
    assert det(mat)==gap*(u*v-offset*offset)
    pos = all(det([row[:d] for row in mat[:d]])>0 for d in (1,2,3))
    assert pos==(v>0 and offset*offset<u*v)
    fibers+=1

transfers=0
for capacities in [(1,1,1,1),(2,1,2),(3,2,1),(2,2,2,1)]:
    configurations=list(product(*(range(c+1) for c in capacities)))
    for n in range(1,sum(capacities)):
        sector={c for c in configurations if sum(c)==n}
        for i,j in combinations(range(len(capacities)),2):
            assert any(c[i]<capacities[i] and c[j]>0 and
                       tuple(k+(h==i)-(h==j) for h,k in enumerate(c)) in sector
                       for c in sector)
            transfers+=1
print(f'{fibers} exact dimer Hamiltonians, {transfers} full-sector pair transfers')
