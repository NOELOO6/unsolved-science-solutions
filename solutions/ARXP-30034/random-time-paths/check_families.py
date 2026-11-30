"""Exact spectral checks using integer polynomials in a primitive 2(n+1)-th root."""
from fractions import Fraction as F
from functools import cache
from itertools import permutations


def divide(f,g):
    f = list(f)
    quotient = [0]*max(0,len(f)-len(g)+1)
    for pos in reversed(range(len(quotient))):
        q = quotient[pos] = f[pos+len(g)-1]
        for j,x in enumerate(g):
            f[pos+j] -= q*x
    return quotient, f[:len(g)-1]


@cache
def cyclotomic(n):
    poly = [-1]+[0]*(n-1)+[1]
    for d in range(1,n):
        if n%d==0:
            poly,rem = divide(poly,cyclotomic(d))
            assert not any(rem)
    return poly


def moment(n,j,k):
    if j==k:
        return F(1)
    if j%2!=k%2:
        return F(0)
    if n%2==0:
        m = n//2
        return F(m-1,n)*F(-1,m-1)
    singleton=(n+1)//2
    contains_zero=(j%2==singleton%2)
    s=sum(t%2==j%2 for t in range(1,n+1))
    h=s//2
    sum_cos = F(-1,2) if contains_zero else F(0)
    sum_sq = F(s-2,4) if contains_zero else F(h*(s-2),2*(s-1))
    if singleton in (j,k):
        raw=sum_cos/h
    elif j+k==n+1:
        raw=2*sum_sq/h-1
    else:
        raw=(sum_cos**2-sum_sq)/(h*(h-1))
    return F(s-1,n)*raw


def check_eight_site_law():
    # All phases in the dependent construction are twelfth roots of unity.
    outcomes = []
    for base in permutations((0, 3, 6, 9)):
        for rotation in range(12):
            odd = tuple((v + rotation) % 12 for v in base)
            if (odd[0] + odd[2] + odd[3]) % 12:
                continue
            exponents = [0] * 8
            for slot, value in enumerate(odd):
                exponents[2 * slot] = value
                exponents[7 - 2 * slot] = (-value) % 12
            outcomes.append(exponents)
    assert len(outcomes) == 72
    for j in range(8):
        for k in range(8):
            poly = [0] * 12
            for outcome in outcomes:
                poly[(outcome[j] - outcome[k]) % 12] += 1
            expected = 72 if j == k else (-24 if (j-k) % 2 == 0 else 0)
            poly[0] -= expected
            _, remainder = divide(poly, cyclotomic(12))
            assert not any(remainder), (j, k)


def check_path(n):
    size=2*(n+1)
    weights=[]
    for j in range(1,n+1):
        for k in range(1,n+1):
            w=n*moment(n,j,k)
            assert w.denominator==1
            if w:
                weights.append((j-1,k-1,w.numerator))
    phi=cyclotomic(size)
    for a in range(1,n+1):
        for b in range(1,n+1):
            p=[[(sign, (delta*j)%size) for sign,delta in
                ((1,a-b),(1,b-a),(-1,a+b),(-1,-a-b))] for j in range(1,n+1)]
            out=[0]*size
            for j,k,m in weights:
                for c,u in p[j]:
                    for d,v in p[k]:
                        out[(u+v)%size] += m*c*d
            out[0]-=size**2
            _,rem=divide(out,phi)
            assert not any(rem),(n,a,b)
    return n*n


if __name__=="__main__":
    check_eight_site_law()
    sizes=(5,6,7,8,9,10,12,13,15)
    total=sum(check_path(n) for n in sizes)
    print(f"{total} exact transition probabilities checked on nine paths from P5 to P15.")
