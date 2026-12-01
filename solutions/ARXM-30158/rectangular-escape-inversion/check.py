"""Exact collision unfolding and interpolation checks using rational arithmetic."""
from fractions import Fraction as F
from collections import Counter

def pos(x):
    return max(0, x)

def direct_width(A, intervals, d, z, phase):
    # Horizontal distance per collision is d, time is in inter-collision units.
    # Enumerate initial positions only between consecutive changes of hit outcome.
    n = 1 + (z - phase).__floor__()
    offsets = [(phase+j)*d for j in range(n)]
    cuts = {F(0), A-z*d}
    for lo, hi in intervals:
        for x in offsets:
            cuts.update((lo-x, hi-x))
    cuts = sorted(x for x in cuts if 0 <= x <= A-z*d)
    result = F(0)
    for lo,hi in zip(cuts,cuts[1:]):
        x0 = (lo+hi)/2
        if all(any(a <= x0+y <= b for a,b in intervals) for y in offsets):
            result += hi-lo
    return result

def width_formula(lengths,d,n):
    return sum(pos(L-(n-1)*d) for L in lengths)

def check():
    A = F(12)
    cases = pulses = spectra = 0
    layouts = [[(1,3),(5,8),(10,11)],[(2,3),(4,7),(8,10)],[(1,5),(6,11)]]
    for layout in layouts:
        lengths = [b-a for a,b in layout]
        for d in (F(1,4), F(2,5), F(3,5)):
            for n in range(3,12):
                for r in (F(0), F(1,4), F(2,3)):
                    z = n+r
                    # The count is n+1 on [0,r] and n elsewhere.
                    offsets = [(1-r,(1+r)/2)]
                    if r:
                        offsets.append((r,r/2))
                    result = sum(p*direct_width(A,layout,d,z,phase) for p,phase in offsets)
                    expected = (1-r)*width_formula(lengths,d,n)+r*width_formula(lengths,d,n+1)
                    assert result == expected, (layout,d,z,result,expected)
                    cases += 1
    for n in range(4,21):
        for L in range(1,7):
            for j in range(1,31):
                d = F(j,37)
                def f(k):
                    return pos(L-(k-1)*d)
                bump = pos(d-abs(L-(n-1)*d))
                assert f(n-1)-2*f(n)+f(n+1) == bump
                assert (bump > 0) == ((n-2)*d < L < n*d)
                pulses += 1
    for h in (F(1),F(3,2),F(7,3)):
        for lengths in [[1,2,2,4],[1,1,1,3],[2,5,7]]:
            n=40
            recovered={}
            points=sorted(set(lengths))
            for i,L in enumerate(points):
                lower=(n*h)**2+L**2
                peak=(n*h)**2+(F(n*L,n-1))**2
                upper=(n*h)**2+(F(n*L,n-2))**2
                assert lower < peak < upper < ((n+1)*h)**2
                if i+1<len(points):
                    assert upper < (n*h)**2+points[i+1]**2
                # Normalize the peak height by the single-pulse height at its corner.
                d=F(L,n-1)
                recovered[lower-(n*h)**2]=sum(pos(d-abs(M-(n-1)*d)) for M in lengths)/d
            assert recovered == Counter(x*x for x in lengths)
            spectra += 1
    print(f'{cases} unfolded layouts/angles/phases, {pulses} finite differences, {spectra} inverse spectra passed')

if __name__ == '__main__':
    check()
