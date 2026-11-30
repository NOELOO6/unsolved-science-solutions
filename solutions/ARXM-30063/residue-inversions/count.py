"""Exact odd-inversion counts. Large runs are opt-in and single-threaded."""
import json
from argparse import ArgumentParser
from functools import cache
from itertools import combinations, permutations
from math import factorial
from pathlib import Path


def coefficients(packed, width):
    mask = (1 << width) - 1
    result = []
    while packed:
        result.append(packed & mask)
        packed >>= width
    return result


def parity_words(size):
    """Place the largest value, and retain the colours of surviving positions."""
    width = factorial(size).bit_length()

    @cache
    def count(word):
        if not word:
            return 1
        total = 0
        # Equal positions in a monochromatic run have identical successors.
        end = len(word)
        while end:
            bit = word[end - 1]
            start = end - 1
            while start and word[start - 1] == bit:
                start -= 1
            gain = word.count(1 - bit, end)
            child = word[:start] + word[start + 1:]
            # Swapping both colours preserves every eligible pair.
            if child and child[0]:
                child = bytes(1 - b for b in child)
            total += (end - start) * (count(child) << (width * gain))
            end = start
        return total

    result = coefficients(count(bytes(i % 2 for i in range(size))), width)
    count.cache_clear()
    return result


def split_values(size):
    """Independently place the largest half, using labelled position subsets."""
    full = (1 << size) - 1
    width = factorial(size).bit_length()
    opposite_left = [sum(1 << j for j in range(i) if (i-j) % 2) for i in range(size)]

    @cache
    def restricted(mask):
        if not mask:
            return 1
        total = 0
        pieces = mask
        while pieces:
            chosen = pieces & -pieces
            i = chosen.bit_length() - 1
            # Place the SMALLEST value at i. Larger positions to its left win.
            shift = (mask & opposite_left[i]).bit_count()
            total += restricted(mask ^ chosen) << (width * shift)
            pieces ^= chosen
        return total

    result = 0
    for chosen in combinations(range(size), size // 2):
        low = sum(1 << i for i in chosen)
        high = full ^ low
        cross = sum((high & opposite_left[i]).bit_count() for i in chosen)
        result += (restricted(low) * restricted(high)) << (width * cross)
    counts = coefficients(result, width)
    restricted.cache_clear()
    return counts


def direct(size, modulus):
    edges = [(i, j) for j in range(size) for i in range(j) if (j-i) % modulus == 1 % modulus]
    counts = [0] * (len(edges) + 1)
    for perm in permutations(range(size)):
        counts[sum(perm[i] > perm[j] for i, j in edges)] += 1
    return counts


def eulerian(n):
    row = [1]
    for size in range(2, n + 1):
        padded = [0] + row + [0]
        row = [(i + 1)*padded[i + 1] + (size-i)*padded[i] for i in range(size)]
    return row


def boundary(n):
    out = [0] * (n+1)
    for c, count in enumerate(eulerian(n-1), 1):
        out[c-1] += c * count
        out[c+1] += (n-c) * count
    return out


def report(n, row):
    assert row == row[::-1] and sum(row) == factorial(n)
    assert len(row) == (n//2) * ((n+1)//2) + 1
    center = len(row) // 2
    drops = [i for i in range(1, (len(row)-1)//2+1) if row[i] < row[i-1]]
    print(f'S_{n}, type A_{n-1}, central coefficients {row[center-1:center+2]}, left drops {drops}', flush=True)


if __name__ == '__main__':
    parser = ArgumentParser(description=__doc__)
    parser.add_argument('--large', action='store_true', help='extended hosted counts and independent S20 computation')
    parser.add_argument('--output', type=Path, help='write complete extended coefficient vectors as JSON')
    args = parser.parse_args()
    if args.output and not args.large:
        parser.error('--output requires --large')
    for n in range(3, 9):
        assert direct(n, 2) == parity_words(n) == split_values(n)
        if n >= 4:
            assert direct(n, n-2) == boundary(n)
    for n in range(5, 101):
        row = boundary(n)
        assert row == row[::-1] and sum(row) == factorial(n)
        assert all(row[i] >= row[i-1] for i in range(1, n//2+1))
    known = parity_words(12)
    assert known[17:20] == [46229504, 45695886, 46229504]
    report(12, known)
    if args.large:
        tables = {}
        for n in range(12, 29):
            counts = parity_words(n)
            tables[str(n)] = counts
            report(n, counts)
            if n == 20:
                assert counts == split_values(n)
                print('Independent labelled-position decomposition agrees at all S20 degrees.', flush=True)
        if args.output:
            args.output.write_text(json.dumps(tables, separators=(',', ':')) + '\n')
