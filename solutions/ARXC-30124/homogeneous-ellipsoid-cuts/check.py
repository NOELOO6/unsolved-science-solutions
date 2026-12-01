"""Small independent checks. Run with the Python standard library."""
from fractions import Fraction as F
from math import acos, ceil, cos, exp, log, pi, sin, sqrt
from random import Random


def dot(a, b):
    return sum(x*y for x,y in zip(a,b))


def inner(a, b):
    return sum(x.conjugate()*y for x,y in zip(a,b))


def unit(a):
    size = sqrt(inner(a, a).real)
    return [x/size for x in a]


def sphere_example(d, radius, angle, tol):
    """Run actual cuts on -a.x with an analytic test-only stopping condition."""
    m = d+1
    o = [1.] + [0.]*d
    a = [cos(angle), sin(angle)] + [0.]*(d-1)
    z = o[:]
    q = [[(2*radius)**2*(i==j) for j in range(m)] for i in range(m)]
    optimum = -cos(max(0.,angle-radius))
    calls = feas = 0
    for _ in range(1+ceil(2*m*(m+1)*log(32/tol))):
        x = unit(z)
        if dot(o,x) < cos(radius)-1e-14:
            cut = [cos(radius)*v-u for u,v in zip(o,x)]
            feas += 1
        else:
            calls += 1
            value = -dot(a,x)
            if value <= optimum+tol*radius:
                return calls, feas
            cut = [-u-value*v for u,v in zip(a,x)]
        v = [dot(row,cut) for row in q]
        denom = sqrt(dot(cut,v))
        b = [v_i/denom for v_i in v]
        z = [u-w/(m+1) for u,w in zip(z,b)]
        q = [[m*m/(m*m-1)*(q[i][j]-2*b[i]*b[j]/(m+1))
              for j in range(m)] for i in range(m)]
    raise AssertionError("ellipsoid budget exhausted")


rng = Random(1608)
halfballs = 0
for m in range(2, 15):
    for j in range(33):
        t = -F(j,32)
        q = 1-t*t
        assert ((m+1)*t+1)**2 + (m*m-1)*q <= m*m
        halfballs += 1
    ratio = (m/(m+1))*(m*m/(m*m-1))**((m-1)/2)
    assert ratio < exp(-1/(2*(m+1)))

calls = feas = runs = 0
for d in (1,2,4,7):
    for r, eta in [(0.01,0.06), (0.25,0.5), (0.62,0.75),
                   (1.1,0.4), (pi/2-1e-8,5e-9)]:
        n, k = sphere_example(d,r,eta,1e-4)
        calls += n
        feas += k
        runs += 1

# Test the Hermitian objective halfspace against physical great-circle derivatives.
# Complex coordinate changes and arbitrary tangents exercise relative phase.
projective = eigen = 0
for m in (2,3,5):
    for _ in range(60):
        randvec = lambda: [complex(rng.uniform(-1,1),rng.uniform(-1,1)) for _ in range(m)]
        u, y = unit(randvec()), unit(randvec())
        g = randvec()
        overlap = inner(u,g)
        g = [a-b*overlap for a,b in zip(g,u)]
        uv = inner(u,y)
        theta = acos(min(1.,abs(uv)))
        phase = uv.conjugate()/abs(uv)
        logvec = [theta/sin(theta)*(b*phase-cos(theta)*a) for a,b in zip(u,y)]
        # Construct the matrix H and contract it against the projector explicitly.
        h = [[(u[i]*g[j].conjugate()+g[i]*u[j].conjugate())/2
              for j in range(m)] for i in range(m)]
        trace = inner(y,[dot(row,y) for row in h]).real
        assert abs(inner(g,logvec).real - trace*theta/(sin(theta)*abs(uv))) < 1e-10
        projective += 1
        for lam in (0.5,2.0):
            # Z = I + (lambda-1) P_u, with u an eigenvector.
            z = [[(i==j)+(lam-1)*u[i]*u[j].conjugate() for j in range(m)]
                 for i in range(m)]
            assert abs(sum(h[i][j]*z[j][i] for i in range(m) for j in range(m))) < 1e-11
            eigen += 1
print(f'{halfballs} exact half-ball inclusions; {runs} full spherical optimizations '
      f'({calls} objective, {feas} feasibility iterations); {projective} complex logarithms, '
      f'{eigen} Hermitian center cuts')
