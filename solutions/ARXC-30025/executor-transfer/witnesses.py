"""Build and check exact transfer witnesses using only Python's standard library."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product


def output(word):
    return 1 if sum(word) >= 0 else -1


def paired_tables(law):
    tables = [defaultdict(F) for _ in law[0][1]]
    discrepancy = F(0)
    assert sum(w for w, _, _ in law) == 1
    for weight, left, right in law:
        assert weight >= 0
        discrepancy += weight*(output(left) != output(right))
        for j, pair in enumerate(zip(left,right)):
            tables[j][pair] += weight
    return [{k:v for k,v in table.items() if v} for table in tables], discrepancy


def assign(flipped, opposite):
    """Choose a binary ballot with the desired output relation for this flip set."""
    k, n = sum(flipped), len(flipped)
    for u in range(k+1):
        for v in range(n-k+1):
            f, g = 2*u-k, 2*v-(n-k)
            if ((g+f > 0) != (g-f > 0)) != opposite:
                continue
            flips = iter([1]*u+[-1]*(k-u))
            same = iter([1]*v+[-1]*(n-k-v))
            left = tuple(next(flips) if b else next(same) for b in flipped)
            return left, tuple(-a if b else a for a,b in zip(left,flipped))
    raise ValueError("Impossible output relation")


def odd_witness(errors, maximize):
    lengths = errors if maximize else [1-e for e in errors]
    ends = [F(0)]
    for length in lengths:
        ends.append(ends[-1]+length)
    cuts = sorted({F(1)} | {e % 1 for e in ends})
    law = []
    for lo, hi in zip(cuts, cuts[1:]):
        mid = (lo+hi)/2
        covered = [(mid-start) % 1 < length for start,length in zip(ends,lengths)]
        flips = covered if maximize else [not b for b in covered]
        a,b = assign(flips, any(flips) if maximize else all(flips))
        for sign in (-1,1):
            law.append(((hi-lo)/2, tuple(sign*v for v in a), tuple(sign*v for v in b)))
    return law


def strict_binary(n, different, high):
    """Four strict-majority witness types, valid for both parities."""
    k = 2 if n%2 == 0 else 1
    if different and high:
        return [1]*n, [-1]*n
    if not different and not high:
        return [1]*n, [1]*n
    balanced = [1,-1]*((n-k)//2)
    if different:
        return [1]*k+balanced, [-1]*k+balanced
    return [1]*k+balanced, [1]*k+[-x for x in balanced]


def table_witness(n, coverage_agreement, vote_agreement, different):
    # Symmetrize by cyclic rotations and common sign. This preserves every strict output relation.
    c, q = coverage_agreement, 1-vote_agreement
    k = 2 if n%2 == 0 else 1
    low, high = (F(k,n),F(1)) if different else (F(0),1-F(k,n))
    assert low <= q <= high
    mix = (q-low)/(high-low)
    law = []
    def add(weight, left, right):
        for j in range(n):
            for sign in (-1,1):
                law.append((weight/(2*n),tuple(sign*left[(i+j)%n] for i in range(n)),
                            tuple(sign*right[(i+j)%n] for i in range(n))))
    for is_high, weight in [(False,1-mix),(True,mix)]:
        add(c*weight, *strict_binary(n,different,is_high))
    a = [1]*(n//2)+[0]*(n-n//2)
    b = [0]*(n//2)+[(-1 if different else 1)]*(n-n//2)
    add((1-c)/2, a,b)
    add((1-c)/2, b,a)
    return law


if __name__ == "__main__":
    count = 0
    for errors in list(product((F(0),F(1,3),F(2,3),F(1)), repeat=3)) + [
        (F(1,7),F(1,4),F(2,5),F(1,3),F(5,8))]:
        for maximize in (False,True):
            tables, disagreement = paired_tables(odd_witness(errors, maximize))
            for e, table in zip(errors,tables):
                assert all(table.get((a,b),0) == (e if a!=b else 1-e)/2 for a,b in product((-1,1),repeat=2))
            assert disagreement == (min(1,sum(errors)) if maximize else max(0,sum(errors)-len(errors)+1))
            count += 1
    # Percentages, in tenths, from Clifford et al., Tables 6 and 7.
    coverage = [[851,860,845,848,848,873,809,776,843,817,813,828,819,829,765],
                [827,849,844,818,826,845,818,795,844,803,764,783,785,788,752]]
    agreement = [[776,799,784,726,724,739,759,749,760,692,671,660,671,654,658],
                 [795,800,814,765,772,785,727,746,739,709,669,665,666,653,651]]
    cases = [(30,c,h) for cs,hs in zip(coverage,agreement) for c,h in zip(cs,hs)]
    cases += [(10,828,722),(10,809,730)]
    for n, cov, vote in cases:
        c,h = F(cov,1000), F(vote,1000)
        left, lo = paired_tables(table_witness(n,c,h,False))
        right, hi = paired_tables(table_witness(n,c,h,True))
        assert (lo, hi) == (0,1) and left == right
        for table in left:
            assert sum(p for (a,b),p in table.items() if bool(a)==bool(b)) == c
            jointly = sum(p for (a,b),p in table.items() if a and b)
            assert sum(p for (a,b),p in table.items() if a==b and a)/jointly == h
    print(f"{count} exact heterogeneous odd-majority endpoints and {len(cases)} matched transfer-summary pairs passed.")
