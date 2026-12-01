"""Numerically cross-check the third-order expansion against the exact angular formula.
Use a composite Simpson rule separately at every analytic breakpoint.
"""
from math import asin, acos, atan, cos, floor, pi, sin, tan

def tail(t, A, h, gaps):
    hi = asin(A/t)
    n0,n1 = floor(t*cos(hi)/h),floor(t/h)
    cuts = {0.,hi}
    for n in range(n0,n1+2):
        if 0 < n*h/t < 1:
            theta = acos(n*h/t)
            if theta < hi:
                cuts.add(theta)
        for L in gaps:
            for k in (n-1,n):
                if k > 0:
                    theta=atan(L/(k*h))
                    if theta < hi:
                        cuts.add(theta)
    cuts=sorted(cuts)
    total=0.
    for a,b in zip(cuts,cuts[1:]):
        if b<=a: continue
        def value(theta):
            z=t*cos(theta)/h; n=floor(z); r=z-n
            d=h*tan(theta)
            return sum((1-r)*max(0,L-(n-1)*d)+r*max(0,L-n*d) for L in gaps)
        # 16-panel Simpson on each analytic piece
        step=(b-a)/16
        total+=step/3*(value(a)+value(b)+sum((4 if j%2 else 2)*value(a+j*step) for j in range(1,16)))
    return 2*total/(pi*A)

def expansion(t,A,h,gaps):
    r=t/h-floor(t/h)
    S2=sum(x*x for x in gaps); S4=sum(x**4 for x in gaps)
    return (S2/t + h*S2/t**2 + (h*h*(1+r*(1-r))*S2+S4/12)/t**3)/(pi*A)

if __name__=='__main__':
    A,h,gaps=12.,1.5,[1.,2.,3.]
    checks=0
    for n in [30,100,300,1000]:
        for phase in [0.,1/(2*n),.25,.5,.75,1-1/(2*n)]:
            t=h*(n+phase)
            scaled=abs(tail(t,A,h,gaps)-expansion(t,A,h,gaps))*t**4
            assert scaled<30, (t,scaled)
            checks+=1
    print(f'{checks} exact-formula quadratures confirmed the expansion within 30 / t^4')
