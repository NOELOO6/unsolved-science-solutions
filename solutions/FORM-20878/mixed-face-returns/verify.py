"""Reconstruct the matrices from vertices; classify all 28 alternating words exactly."""
from fractions import Fraction as Q
from itertools import combinations, product


def faces(ratio):
    vertices = ((0,0,0),(1,0,0),(0,1,0),(0,0,1))

    def point(i,j):
        return tuple((1-ratio)*a+ratio*b for a,b in zip(vertices[i],vertices[j]))

    pairs = ((point(0,1),point(2,3)),(point(0,2),point(1,3)),(point(0,3),point(1,2)))
    total = tuple(map(sum,zip(*(vertex for pair in pairs for vertex in pair))))
    result = []
    for bits in product(range(2),repeat=3):
        q = [pair[bit] for pair,bit in zip(pairs,bits)]
        columns = [tuple(3*(a+b)-c for a,b,c in zip(q[i],q[(i+1)%3],total)) for i in range(3)]
        result.append(tuple(zip(*columns)))
    return result


def multiply(a,b):
    return tuple(tuple(sum(x*y for x,y in zip(row,col)) for col in zip(*b)) for row in a)


def matrix(word, generators):
    a = ((1,0,0),(0,1,0),(0,0,1))
    for letter in word:
        a = multiply(generators[letter],a)
    return a


def invariants(mat):
    (a,b,c),(d,e,f),(g,h,i) = mat
    return a+e+i, a*e-b*d+a*i-c*g+e*i-f*h, a*(e*i-f*h)-b*(d*i-f*g)+c*(d*h-e*g)


def scalar(mat):
    return all(mat[i][j] == (mat[0][0] if i==j else 0) for i in range(3) for j in range(3))


def bounded(mat):
    t,s,d = invariants(mat)
    if s**3 != d*t**3:
        return False
    if not t:
        return True
    if s < 0:
        return t*t < -s or (t*t == -s and scalar(multiply(mat,mat)))
    return t*t < 3*s or (t*t == 3*s and scalar(mat))


# Polynomials in ascending powers, with exact rational coefficients.
def trim(poly):
    while poly and not poly[-1]:
        poly.pop()
    return poly


def add(p,q):
    return trim([(p[i] if i<len(p) else 0)+(q[i] if i<len(q) else 0)
                 for i in range(max(len(p),len(q)))])


def product_poly(p,q):
    result = [0]*(len(p)+len(q))
    for i,x in enumerate(p):
        for j,y in enumerate(q):
            result[i+j] += x*y
    return trim(result)


def divide(p,q):
    remainder = list(map(Q,p))
    quotient = [0]*max(0,len(p)-len(q)+1)
    while len(remainder)>=len(q):
        shift = len(remainder)-len(q)
        c = remainder[-1]/q[-1]
        quotient[shift] = c
        for i,v in enumerate(q):
            remainder[i+shift] -= c*v
        trim(remainder)
    return trim(quotient),remainder


def at(p,x):
    val = 0
    for coeff in reversed(p):
        val = val*x+coeff
    return val


def interpolate(values):
    poly, basis = [],[Q(1)]
    for k in range(len(values)):
        poly = add(poly,[c*values[0] for c in basis])
        basis = product_poly(basis,[Q(-k,k+1),Q(1,k+1)])
        values = [b-a for a,b in zip(values,values[1:])]
    return poly


def count_roots(p,left,right):
    assert p and at(p,left) and at(p,right)
    if len(p)==1:
        return 0
    chain = [p,[i*v for i,v in enumerate(p) if i]]
    while True:
        rem = divide(chain[-2],chain[-1])[1]
        if not rem:
            break
        chain.append([-c for c in rem])

    def variations(x):
        signs = [at(poly,x) for poly in chain]
        nonzero = [v>0 for v in signs if v]
        return sum(a!=b for a,b in zip(nonzero,nonzero[1:]))
    return variations(left)-variations(right)


def classify():
    # Open isolating intervals (j/1000,(j+1)/1000). Each contains one
    # balanced characteristic polynomial with unequal eigenvalue moduli.
    isolates = {(0,1):85,(1,3):116,(1,4):122,(1,7):183,(3,7):715,(5,6):24,(6,7):985}
    special = (Q(0),Q(1),Q(1,2),Q(1,4),Q(1,11),Q(3,4))
    exceptional = []
    sample_faces = [faces(x) for x in range(7)]
    for pair in combinations(range(8),2):
        data = [invariants(matrix(pair,fs)) for fs in sample_faces]
        t,s,d = (interpolate(list(v)) for v in zip(*data))
        assert len(t)<=3 and len(s)<=5 and len(d)<=7
        cubic = lambda a: product_poly(a,product_poly(a,a))
        balance = add(cubic(s),[-c for c in product_poly(d,cubic(t))])
        assert balance
        for x in special:
            if x not in (0,1,Q(1,2)) and bounded(matrix(pair,faces(x))):
                exceptional.append((pair,x))
            while len(balance)>1 and at(balance,x)==0:
                balance,rem = divide(balance,[-x,1])
                assert not rem
        assert count_roots(balance,0,1) == int(pair in isolates)
        if pair not in isolates:
            continue
        j = isolates[pair]
        l,r = Q(j,1000),Q(j+1,1000)
        assert count_roots(balance,l,r)==1 and count_roots(s,l,r)==0
        coefficient = -3 if at(s,l)>0 else 1
        outside = add(product_poly(t,t),[coefficient*v for v in s])
        assert at(outside,l)>0 and count_roots(outside,l,r)==0
    assert exceptional == [((1,6),Q(1,11)),((4,5),Q(1,4))]


def main():
    classify()
    fs = faces(Q(1,3))
    shortest = []
    for length in (2,3):
        for word in product(range(8),repeat=length):
            if len(set(word))==1 or word!=min(word[i:]+word[:i] for i in range(length)):
                continue
            if bounded(matrix(word,fs)):
                shortest.append(word)
    assert shortest == [(2,2,3)]
    for x in (Q(1,11),Q(1,4),Q(1,3),Q(1,2),Q(7,8)):
        fs = faces(x)
        delta = 9*x*(1-x*x)
        for word in ((2,)*6,(3,2,2)*2):
            mat = matrix(word,fs)
            assert scalar(mat) and mat[0][0]==delta**2
    print("All 28 alternating pairs classified exactly; 196 primitive mixed necklaces of lengths 2 and 3 checked at 1/3.")


if __name__=="__main__":
    main()
