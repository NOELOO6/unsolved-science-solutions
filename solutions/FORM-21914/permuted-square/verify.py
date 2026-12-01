"""Independent integer subtraction, borrow counts, inverse seeds and cycle census."""
from itertools import combinations_with_replacement


def digits(value, base):
    result = []
    while value:
        value, digit = divmod(value, base)
        result.append(digit)
    return result or [0]


def value_of(digits_most_significant_first, base):
    result = 0
    for digit in digits_most_significant_first:
        result = result * base + digit
    return result


def direct(ds, base):
    ds = sorted(ds)
    diff = value_of(reversed(ds), base) - value_of(ds, base)
    return sum(digits(diff, base))


def borrows(ds, base):
    ds = sorted(ds)
    if ds[0] == ds[-1]:
        return 0
    mismatches = sum(x < y for x, y in zip(ds, reversed(ds)))
    return (base - 1) * (len(ds) - mismatches)


def step(n, base=10, exponent=2):
    return direct(digits(n**exponent, base), base)


def cycles(base, exponent):
    # For every digit length d>=first, b^(d-1)>(b-1)*exponent*d;
    # the inequality propagates by multiplication by b.
    first = 2
    while base**(first-1) <= (base-1)*exponent*first:
        first += 1
    end = base**(first-1)
    done, found = set(), set()
    for seed in range(end):
        n = seed
        walk = []
        while n not in done and n not in walk:
            assert n < end
            walk.append(n)
            n = step(n,base,exponent)
        if n in walk:
            orbit = walk[walk.index(n):]
            i = orbit.index(min(orbit))
            found.add(tuple(orbit[i:]+orbit[:i]))
        done.update(walk)
    return sorted(found)


def main():
    tested = 0
    for b in range(2,11):
        for size in range(1,7):
            for ds in combinations_with_replacement(range(b),size):
                assert direct(ds,b) == borrows(ds,b)
                tested += 1
    for b in range(2,18):
        expected = [0,b-1,2*(b-1)] if b>=4 else ([0,2,4] if b==2 else [0,4])
        if b in (4,6):
            expected.append(3*(b-1))
        assert cycles(b,2)==[(n,) for n in expected]
    decimal = {2:[(9,),(18,)],3:[(18,),(27,)],4:[(27,),(36,45)],5:[(45,)],
               6:[(54,)],7:[(63,)],8:[(72,81)],9:[(81,),(90,)],10:[(90,99)]}
    for exponent, nonzero in decimal.items():
        assert cycles(10,exponent)==[(0,)]+nonzero
    for k in range(2,81):
        # Exponents are unrestricted mathematical integers.
        seed = 10**(k//2) if k%2==0 else 32*10**(k//2)
        assert step(seed) == 9*k
    for b in (18,19,22,32,100,1000):
        assert step(2*(b-1),b)==step(3*(b-1),b)==2*(b-1)
    x,u=3,1
    for _ in range(12):
        x,u=7*x+24*u,2*x+7*u
        b=(x-1)//2
        assert 3*(b*b+b+1)==(3*u)**2 and 3*u>=b and step(3*u,b)==0
    for n in range(1000):
        v=n
        for _ in range(8):
            v=step(v)
        assert v==(0 if n<4 else 9 if n<10 else 18)
    print(f"{tested} digit multisets, square cycles in 16 bases, nine decimal exponent censuses, 79 inverse seeds and 12 repdigit-square bases passed.")


if __name__=="__main__":
    main()
