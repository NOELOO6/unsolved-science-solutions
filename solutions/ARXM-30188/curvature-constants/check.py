"""Sharp polynomial constants by exact moment matrices and rational bisection."""
from fractions import Fraction as Q
from math import factorial,prod
import argparse


def moment(power, weight):
    return Q(factorial(weight), prod(range(power+1,power+weight+2)))


def pencils(degree):
    if degree<2:
        raise ValueError("the coefficient is undetermined on affine functions")
    k=(degree-2)//2
    q=k//2
    branches=([([1],q),([0,1,-1],q-1)] if k%2==0 else [([0,1],q),([1,-1],q)])
    for polynomial,limit in branches:
        if limit<0:
            continue
        def matrix(exponent):
            return [[sum(coef*moment(2*(i+j+r),exponent) for r,coef in enumerate(polynomial))
                     for j in range(limit+1)] for i in range(limit+1)]
        yield matrix(2),matrix(1)


def positive_definite(matrix):
    # The Schur complement criterion is exact, with no numerical tolerances.
    while matrix:
        pivot=matrix[0][0]
        if pivot<=0:
            return False
        matrix=[[matrix[i][j]-matrix[i][0]*matrix[0][j]/pivot
                 for j in range(1,len(matrix))] for i in range(1,len(matrix))]
    return True


def upper_test(mats,alpha):
    return all(positive_definite([[4*alpha*b-a for a,b in zip(row_a,row_b)]
                                  for row_a,row_b in zip(A,B)]) for A,B in mats)


def bracket(degree,steps=35):
    mats=list(pencils(degree))
    lo,hi=Q(0),Q(1,4)
    for _ in range(steps):
        mid=(lo+hi)/2
        if upper_test(mats,mid): hi=mid
        else: lo=mid
    return lo,hi


def area(power,left,right,slope,intercept):
    def integral(k): return (right**(k+1)-left**(k+1))/(k+1)
    return slope*integral(power+1)+intercept*integral(power)


def profile_checks():
    count=0
    for M in (Q(2),Q(3),Q(7,3),Q(10)):
        for t in (Q(1,9),Q(2,7),Q(1,2),Q(4,5),Q(8,9),Q(1)):
            for concave in (True,False):
                a=(M-1)/t if concave else (1-M)/t
                b=Q(1) if concave else M
                end=M if concave else Q(1)
                integ=lambda k: area(k,Q(0),t,a,b)+area(k,t,Q(1),Q(0),end)
                q=1-1/M if concave else 1-M
                assert integ(2)/integ(1)==(4-q*t**3)/(6-2*q*t**2)
                count+=1
    for n in range(1,31):
        for j in range(n+1):
            t=Q(j,n)
            u=min(t,1-t)
            plus=lambda x:max(Q(0),x-t)
            E=(plus(1)**3+4*plus(Q(1,2))**3)/36-(1-t)**4/24
            assert E==u**3*(2-3*u)/72
            assert Q(4,2187)*u-E==u*(u-Q(4,9))**2*(3*u+Q(2,3))/72
            count+=1
    return count


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--degree",type=int)
    args=parser.parse_args()
    if args.degree is not None:
        low,high=bracket(args.degree)
        print(f"{low} <= alpha_{args.degree} <= {high}")
    else:
        for n,value in [(2,Q(1,6)),(3,Q(1,6)),(4,Q(9,50)),(5,Q(9,50))]:
            assert bracket(n)[0]<=value<=bracket(n)[1]
        previous=Q(0)
        for n in range(2,17,2):
            low,high=bracket(n,16)
            assert previous<low<=high<Q(1,4)
            previous=low
        print(f"{profile_checks()} exact kernel/profile checks; polynomial degree pairs and eight spectral brackets passed")
