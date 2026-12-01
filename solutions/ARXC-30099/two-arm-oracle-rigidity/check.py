"""Exact algebraic checks plus a numerical minimization independent of the closed gamma formula."""
from fractions import Fraction as F
from math import log

def gamma_cost(x,y):
    r=x/y
    return r-1-log(r)

def enumerate_checks():
    costs = intervals = 0
    for s in (F(1,2),F(1),F(3,2),F(2)):
        for t in (F(2,3),F(1),F(2),F(3)):
            for i in range(1,17):
                w=F(i,17); v=1-w; opt=s/(s+t)
                defect=s*s/w+t*t/v-(s+t)**2
                assert defect==(s+t)**2*(w-opt)**2/(w*v)
                # The least-cost challenger with signed gap 1, plus offsets.
                den=s*s/w+t*t/v
                x=s*s/w/den
                for shift in (-1,F(-1,4),0,F(1,3),1):
                    a=x+shift; b=a-1
                    excess=w*a*a/(s*s)+v*b*b/(t*t)-1/den
                    assert excess==(w/(s*s)+v/(t*t))*shift**2
                    costs+=1
                for c in (F(1,2),F(3,4),F(15,16),F(1)):
                    assert (c*(s*s/w+t*t/v)<=(s+t)**2)==((w-opt)**2<=(1/c-1)*w*v)
                    intervals+=1
    return costs,intervals

def static_gamma(w,x,y,boundary):
    lo,hi=0.,boundary
    for _ in range(75):
        z=(lo+hi)/2
        derivative=w*(1/x-1/z)-(1-w)*(1/y-1/(boundary-z))
        if derivative > 0: hi=z
        else: lo=z
    a=(lo+hi)/2
    return w*gamma_cost(a,x)+(1-w)*gamma_cost(boundary-a,y)

def verify_inverses():
    tests=0
    for x in (.7,1.3,1.8):
        for y in (.5,.9,1.6):
            b=2.
            if abs(x+y-b)<1e-10: continue
            w=x/(x+y)
            oracle=gamma_cost(b,x+y)
            assert abs(static_gamma(w,x,y,b)-oracle)<2e-12
            for j in range(1,40):
                assert static_gamma(j/40,x,y,b)<=oracle+1e-12
                tests+=1
    return tests

if __name__=='__main__':
    cost,interval=enumerate_checks()
    print(f'{cost} exact local challengers, {interval} exact robustness intervals, {verify_inverses()} gamma allocation comparisons passed')
