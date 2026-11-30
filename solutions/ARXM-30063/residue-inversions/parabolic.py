"""Check the parabolic polynomial at enough integers to prove coefficient equality in each case."""
from itertools import permutations


def ordinary_length(perm):
    return sum(x > y for i, x in enumerate(perm) for y in perm[i+1:])


def factor_lengths(perm):
    n = len(perm)
    full = ordinary_length(perm)
    for subset in range(1 << (n-1)):
        quotient = []
        start = 0
        for j in range(1, n+1):
            if j == n or not (subset & (1 << (j-1))):
                quotient.extend(sorted(perm[start:j]))
                start = j
        yield subset.bit_count(), full - ordinary_length(quotient)


def check():
    tested = 0
    for n in range(1, 7):
        for perm in permutations(range(n)):
            lengths = list(factor_lengths(perm))
            gaps = [j-i for j in range(n) for i in range(j) if perm[i] > perm[j]]
            for x in range(n):
                value = sum(x**s * (1-x)**(n-1-s) * length for s, length in lengths)
                assert value == sum(x**gap for gap in gaps)
            tested += 1
    print(f'Parabolic polynomial checks passed on {tested} permutations through S6.')


if __name__ == '__main__':
    check()
