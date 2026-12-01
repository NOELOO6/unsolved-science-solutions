"""Small, independent integer checks. Run with the Python standard library."""
from math import gcd, isqrt

def rep(base, length):
    return (base**length - 1) // (base - 1)

def prime(n):
    return n >= 2 and all(n % d for d in range(2, isqrt(n) + 1))

def divisors(n):
    return sorted({v for d in range(1, isqrt(n) + 1) if n % d == 0
                   for v in (d, n // d)})

def strong(a, n):
    assert n > 2 and n % 2
    d = n - 1
    while d % 2 == 0:
        d //= 2
    x = pow(a, d, n)
    if x == 1:
        return True
    while d < n - 1:
        if x == n - 1:
            return True
        x = x*x % n
        d *= 2
    return False

def fast_test(a, width, m):
    b = a**width
    modulus = width*m*(b-1)
    return (pow(b, m, modulus) - b) % modulus == 0

def factor_on_base(n, a):
    """Split n into the part supported on a and the coprime part."""
    other = n
    while (common := gcd(other, a)) > 1:
        other //= common
    return n // other, other

def width_two_test(a, m):
    primary, v = factor_on_base(m, a)
    if gcd(m, a*a-1) != 1 or a*a % (primary*(2 if a % 2 == 0 else 1)):
        return False
    return pow(a*a, m-1, v) == 1 % v

def main():
    count = 0
    for a in range(2, 11):
        for width in range(1, 7):
            for m in range(2, 22):
                b, length = a**width, width*m
                n = rep(b, m)
                order = next(j for j in divisors(length) if pow(a,j,n) == 1)
                assert order == length
                fermat = pow(a, n-1, n) == 1
                assert fermat == fast_test(a,width,m) == ((n-1) % length == 0)
                if width == 2:
                    assert fermat == width_two_test(a,m)
                if n % 2 and m >= 3:
                    assert strong(a,n) == (fermat and length % 2 == 1)
                    if length % 2 == 0:
                        root = pow(a,length//2,n)
                        assert 1 < gcd(root-1,n) < n
                        assert gcd(root-1,n)*gcd(root+1,n) == n
                count += 1
    seeds = {8:4369,9:1387,12:1105}
    for m, witness in seeds.items():
        assert rep(4,m) % witness == 0
        assert not prime(witness) and pow(2,witness-1,witness) == 1
    for m in (1,2,3,4,6):
        assert not any(d>1 and not prime(d) and pow(2,d-1,d)==1
                       for d in divisors(rep(4,m)))
    for m in range(1, 201):
        p = next((p for p in range(5,m+1) if m%p==0 and prime(p)), None)
        witness = rep(4,p) if p else next((d for j,d in seeds.items() if m%j==0),None)
        if witness:
            assert rep(4,m)%witness==0 and pow(2,witness-1,witness)==1
        else:
            assert m in (1,2,3,4,6)
    first = next(m for m in range(3,86) if not prime(m) and fast_test(2,2,m))
    even = next(m for m in range(4,947,2) if fast_test(2,2,m))
    assert (first,even) == (85,946)
    for a in range(2,20):
        h = (a+1)//gcd(2,a+1)
        p = next(t for t in range(3,2000,2) if prime(t) and
                 (t+1)%h==0 and (a*a-1)%t!=0)
        n = rep(a*a,p)
        assert pow(a,n-1,n)==1 and (n+1)%h==0
        assert fast_test(a,2,n)
    print(f'{count} exact orders and Fermat tests. Strong tests on all odd values of length at least three. '
          'Divisor certificates for lengths 1 through 200. First composite index 85, first even index above two 946.')

if __name__ == '__main__':
    main()
