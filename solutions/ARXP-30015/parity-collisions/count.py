"""Exact integer counts for the parity-indicator collision problem of Aksoy et al."""
import argparse
from fractions import Fraction
from itertools import combinations_with_replacement, product
from math import comb, factorial, prod
from collections import Counter


def stirling(n, k):
    row = [1] + [0] * k
    for _ in range(n):
        row = [0] + [j * row[j] + row[j-1] for j in range(1, k+1)]
    return row[k]


def abelian(n, t):
    """Squared multinomial sum, grouped by ordered sizes of occupied cells."""
    previous = [1] + [0] * t
    answer = 0
    for occupied in range(1, min(t, 2**n)+1):
        current = [sum(comb(i,j)**2 * previous[i-j] for j in range(1,i+1))
                   for i in range(t+1)]
        answer += comb(2**n, occupied) * current[t]
        previous = current
    return answer


def first_excess(n, k):
    r, t = k+1, 2**k
    if r > n:
        return 0
    return 2**(n-r+1) * stirling(n+1,r+1) * factorial(t)**2


def row_support(n, k, t):
    """Count admissible sets of row types, with simultaneous complements identified."""
    mask = (1 << t)-1
    words = [a << t | b for a in range(1 << (t-1)) for b in range(1 << t)
             if a.bit_count() == b.bit_count() and (a or b)]
    counts = Counter()

    def balanced(value):
        return (value >> t).bit_count() == (value & mask).bit_count()

    def visit(start, size, sums):
        counts[size] += 1
        if size == n:
            return
        for i in range(start, len(words)):
            word = words[i]
            if not all(balanced(word ^ z) for z in sums[k-1]):
                continue
            updated = [sums[0]] + [sums[j] | {word ^ z for z in sums[j-1]}
                                    for j in range(1,k)]
            visit(i+1, size+1, updated)

    visit(0, 0, [{0} for _ in range(k)])
    return 2**n * sum(h * sum((-1)**(s-j)*comb(s,j)*(j+1)**n for j in range(s+1))
                      for s,h in counts.items())


def signed_margins(n, k, t):
    cells = 1 << n
    omitted = [a for a in range(cells) if a.bit_count() > k]
    answer = 0
    for margins in product(range(-t, t+1), repeat=len(omitted)):
        delta = [0]*cells
        for a, m in zip(omitted, margins):
            delta[a] = m
        for i in range(n):
            for a in range(cells):
                if not a & (1 << i):
                    delta[a] -= delta[a | (1 << i)]
        volume = sum(max(v, 0) for v in delta)
        if volume > t:
            continue
        # Choose positions for each cell in both ordered samples. The two
        # partial lengths differ by the signed imbalance accumulated so far.
        left = right = 0
        ways = [1] + [0]*(t-volume)
        for v in delta:
            p, q = max(v, 0), max(-v, 0)
            new = [0]*len(ways)
            for old, mult in enumerate(ways):
                for a in range(len(ways)-old):
                    new[old+a] += mult * comb(left+old+p+a, p+a) * comb(right+old+q+a, q+a)
            left += p
            right += q
            ways = new
        answer += ways[-1]
    return answer


def count(n, k, t):
    if min(n,k,t) < 1 or k > n:
        raise ValueError('Require n,t positive and 1 <= k <= n')
    if k == 1:
        return comb(2*t,t)**n
    if k == n or t < 2**k:
        return abelian(n,t)
    if t == 2**k:
        return abelian(n,t) + first_excess(n,k)
    missing = sum(comb(n,i) for i in range(k+1,n+1))
    if missing == 1:
        return signed_margins(n,k,t)
    return row_support(n,k,t)


def histogram_oracle(n, k, t):
    parity_masks = [a for a in range(1, 1 << n) if a.bit_count() <= k]
    indicator = [tuple((a & x).bit_count() % 2 for a in parity_masks) for x in range(1 << n)]
    totals = Counter()
    for sample in combinations_with_replacement(range(1 << n),t):
        key = tuple(map(sum,zip(*(indicator[x] for x in sample))))
        totals[key] += factorial(t) // prod(factorial(c) for c in Counter(sample).values())
    return sum(v*v for v in totals.values())


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('dimensions', nargs='*', type=int, metavar='N_K_T')
    args = parser.parse_args()
    if args.dimensions:
        n,k,t = args.dimensions
        print(Fraction(count(n,k,t), 2**(2*n*t)))
    else:
        checks = 0
        for n in range(1,5):
            for k in range(1,n+1):
                for t in range(1,6):
                    expected = histogram_oracle(n,k,t)
                    assert count(n,k,t) == expected, (n,k,t)
                    if t <= 3 or (t == 4 and k == 2):
                        assert row_support(n,k,t) == expected
                    if n-k <= 1:
                        assert signed_margins(n,k,t) == expected
                    checks += 1
        for n,k in ((2,1),(3,1),(4,1),(3,2),(4,2),(5,2)):
            t = 2**k
            assert abelian(n,t)+first_excess(n,k) == histogram_oracle(n,k,t)
        print(f'{checks} parameter triples and six first-excess identities passed.')
