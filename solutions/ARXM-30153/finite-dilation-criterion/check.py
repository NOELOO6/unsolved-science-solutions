"""Finite samples of triangular factorizations and semigroup winding."""
from fractions import Fraction as F
from itertools import product


def multiply(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*b)] for row in a]


def matrix(t):
    # A nonorthogonal projection P plus t times its complement.
    return [[F(1),2*(1-t)],[F(0),F(t)]]


def mean(mats):
    return [[sum(m[i][j] for m in mats)/len(mats) for j in range(2)] for i in range(2)]


tri=wraps=windows=0
for n in (3,5,8,11):
    for base in (F(1,2),F(-1),F(2,3)):
        for i in range(n):
            for j in range(i,n):
                assert multiply(matrix(base**j),matrix(base**(-i)))==matrix(base**(j-i))
                tri+=1
        for k in range(n):
            actual=mean([multiply(matrix(base**j),matrix(base**(-((j-k)%n)))) for j in range(n)])
            target=matrix(base**k)
            wrapped=matrix(base**(k-n))
            assert all(actual[i][j]-target[i][j]==F(k,n)*(wrapped[i][j]-target[i][j])
                       for i,j in product(range(2),repeat=2))
            wraps+=1
for length in (4,8,16,32):
    for shift in range(-length,length+1):
        a,b=set(range(length)),set(range(shift,shift+length))
        assert F(len(a^b),length)==2*F(abs(shift),length)
        windows+=1

# Test the constructive rational Gram certificate for an oblique involution.
metrics=0
for a in (F(1,9),F(1,3),F(1),F(5),F(15)):
    r=[[F(1),2*a],[F(0),F(-1)]]
    transpose=[list(row) for row in zip(*r)]
    unit=[[F(1),F(0)],[F(0),F(1)]]
    g=mean([unit,multiply(transpose,r)])
    assert multiply(multiply(transpose,g),r)==g
    assert multiply(r,r)==unit
    metrics+=1
print(f'{tri} triangular products, {wraps} cyclic error identities, {windows} smoothing shifts, {metrics} invariant metrics')
