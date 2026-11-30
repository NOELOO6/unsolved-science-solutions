"""Exact polynomial residuals for the unit-disk construction."""
from fractions import Fraction as Q


def trim(c):
    c=list(c)
    while c and c[-1]==0:
        c.pop()
    return tuple(c)


def add(*ps):
    n=max((len(p) for p in ps),default=0)
    return trim(sum(p[i] for p in ps if i<len(p)) for i in range(n))


def scale(p,c):
    return trim(c*x for x in p)


def multiply(a,b):
    v=[0]*(len(a)+len(b))
    for i,c in enumerate(a):
        for j,d in enumerate(b):
            v[i+j]+=c*d
    return trim(v)


def deriv(p):
    return trim(i*v for i,v in enumerate(p) if i)


def value(p,x):
    out=0
    for c in reversed(p):
        out=out*x+c
    return out


def primitive_zero_at_one(p):
    q=(0,)+tuple(Q(v,i+1) for i,v in enumerate(p))
    return add(q,(-value(q,1),))


def radial(a,p):
    return scale(deriv((0,)+multiply(a,deriv(p))),4)


def schedule(nodes):
    # Hermite cardinal polynomials impose P(s)=0 and P'(s)=1 at each node.
    p=()
    for j,t in enumerate(nodes):
        term=scale(multiply((0,0,1),(-t,1)),1/t**2)
        for i,s in enumerate(nodes):
            if i!=j:
                factor=scale((-s,1),1/(t-s))
                term=multiply(term,multiply(factor,factor))
        p=add(p,term)
    return p


def outer(t,s):
    return {(i,j):a*b for i,a in enumerate(t) for j,b in enumerate(s) if a*b}


def merge(*terms):
    out={}
    for p in terms:
        for k,v in p.items():
            out[k]=out.get(k,0)+v
    return {k:v for k,v in out.items() if v}


def residual(a,terms):
    pieces=[]
    for t,s in terms:
        pieces.extend([outer(deriv(t),s),outer(scale(t,-1),radial(a,s))])
    return merge(*pieces)


def verify(nodes):
    t=schedule(nodes)
    tp=deriv(t)
    assert value(t,0)==value(tp,0)==0
    assert all(value(t,q)==0 and value(tp,q)==1 for q in nodes)
    b=(1,)
    d=(1,-2,1)
    a=add(b,d)
    phi=multiply(d,d)
    psi=radial(d,phi)
    chis=multiply(a,multiply((160,-160),(1,-3)))
    chi=primitive_zero_at_one(chis)
    assert multiply(d,deriv(chi))==multiply(a,deriv(psi))
    assert psi and all(value(p,1)==0 for p in (phi,psi,chi))
    ub=[(tp,phi),(scale(t,-1),chi)]
    ua=ub+[(t,psi)]
    f=residual(b,ub)
    assert f and residual(a,ua)==f
    delta=outer(t,psi)
    assert delta
    print(f"{len(nodes)} snapshots, time degree {len(t)-1}, both full PDE residuals match exactly")

if __name__=='__main__':
    verify([Q(1)])
    verify([Q(1,5),Q(3,7),Q(1),Q(9,8),Q(11,4)])
