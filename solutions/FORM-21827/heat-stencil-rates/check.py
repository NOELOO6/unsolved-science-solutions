"""Independent exact stencil checks and finite-window heat-error measurements."""
from fractions import Fraction as Q
import math


def coefficients(w, d):
    a, b, c = -w*d, w*d*d/12, -w*d**3/360
    return a, b-a*a/2, c-a*b+a**3/3


def walk(n, w):
    mass = [1]
    for _ in range(n):
        nxt = [0]*(len(mass)+2)
        for j, p in enumerate(mass):
            nxt[j] += w*p
            nxt[j+1] += (1-2*w)*p
            nxt[j+2] += w*p
        mass = nxt
    return mass


def heat_sample(x, f):
    # At t=1/2 the heat kernel is the standard normal density.
    return sum(math.exp(-(x-y)**2/2)*fy for y,fy in f)/(32*math.sqrt(2*math.pi))


def slope(xs, ys):
    xs = [math.log(x) for x in xs]
    ys = [math.log(y) for y in ys]
    xm, ym = sum(xs)/len(xs), sum(ys)/len(ys)
    return sum((x-xm)*(y-ym) for x,y in zip(xs,ys))/sum((x-xm)**2 for x in xs)


def smooth_example(w, d):
    f = lambda x: math.exp(-x**4)
    f_grid = [(j/32, f(j/32)) for j in range(-96,97)]
    xs = [i/64 for i in range(193)]
    target = [heat_sample(x, f_grid) for x in xs]
    orders = [*range(4,12), 32,64,128,256]
    errors = []
    for n in orders:
        h = math.sqrt(d/(2*n))
        shifts = [(h*(j-n), p) for j,p in enumerate(walk(n,w)) if p>1e-18]
        errors.append(max(abs(sum(p*f(x+y) for y,p in shifts)-u) for x,u in zip(xs,target)))
    return slope(orders[:8],errors[:8]), slope(orders[-3:], errors[-3:]), errors[-3:]


def main():
    for w,d,r,expected in [(Q(1,4),4,1,(-1,-Q(1,6),-Q(2,45))),
                           (Q(1,6),6,2,(-1,0,Q(1,15)))]:
        assert coefficients(w,d)==expected
        for n in range(1,12):
            mass = walk(n,w)
            assert sum(mass)==1 and mass==mass[::-1]
            assert d*sum(p*(j-n)**2 for j,p in enumerate(mass))==2*n
            if r==2:
                assert d*d*sum(p*(j-n)**4 for j,p in enumerate(mass))==12*n*n
        # A lattice Fourier mode within one unit of the first replica peak
        # retains a positive multiplier at every tested order.
        for n in range(16, 1000):
            h = math.sqrt(d/(2*n))
            m = 2*round(math.pi/h)
            multiplier = (1-2*float(w)*(1-math.cos(m*h)))**n
            assert multiplier > 0.57 and math.exp(-m*m/2)<1e-12
        early, late, errors = smooth_example(float(w), d)
        assert abs(late+r)<0.06
        print(f'r={r}: exp(-x^4) slopes 4..11 = {early:.5f}; 64,128,256 = {late:.5f}')
        print('  fine-grid errors:', *(f'{x:.9g}' for x in errors))
    print('Exact stencil cumulants and moments, 1,968 replica estimates and smooth-profile regressions passed.')


if __name__ == '__main__':
    main()
