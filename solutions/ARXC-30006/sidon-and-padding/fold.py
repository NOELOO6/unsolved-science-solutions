"""Compute every permitted column height from the adjacent-lag correlations."""
from itertools import combinations


def allowed(points, height, width):
    if height < 1 or width < 1 or len(set(points)) != len(points):
        raise ValueError("invalid dimensions or repeated marks")
    if any(not (0 <= x < width and 0 <= y < height) for x, y in points):
        raise ValueError("mark outside the specified rectangle")
    slopes = [set() for _ in range(width)]
    for (x, y), (xx, yy) in combinations(sorted(points), 2):
        lag, vertical = xx-x, yy-y
        if vertical in slopes[lag]:
            raise ValueError("repeated planar displacement")
        slopes[lag].add(vertical)
    # No coefficient may carry to the next base-256^size digit.
    size = max(1, ((width*(2*height-1)).bit_length()+7)//8)
    slots = 2*height-1

    def pack(values, reverse):
        buf = bytearray(size*slots)
        for value in values:
            index = height-1-value if reverse else height-1+value
            buf[index*size] = 1
        return int.from_bytes(buf, 'little')

    total = sum(pack(a, False)*pack(b, True) for a, b in zip(slopes, slopes[1:]))
    coefficients = total.to_bytes(size*(2*slots), 'little')
    possible = []
    for h in range(height, 2*height):
        i = size*(2*(height-1)+h)
        if not any(coefficients[i:i+size]):
            possible.append(h)
    return possible


def direct(points, h):
    marks = sorted(x*h+y for x, y in points)
    distances = [b-a for a, b in combinations(marks, 2)]
    return len(set(distances)) == len(distances)


def powers(q, g):
    def times(x, y):
        if q not in (4, 8):
            return x*y % q
        value = 0
        modulus = {4: 0b111, 8: 0b1011}[q]
        while y:
            if y & 1:
                value ^= x
            y >>= 1
            x <<= 1
            if x >= q:
                x ^= modulus
        return value
    values = [1]
    for _ in range(q-2):
        values.append(times(values[-1], g))
    return values if len(set(values)) == q-1 else []


def verify_small():
    for q in (5, 7, 8):
        sequences = [s for g in range(2, q) if (s := powers(q, g))]
        arrays = set()
        if q in (5, 7):
            for sequence in sequences:
                for i in range(q-1):
                    perm = sequence[i:]+sequence[:i]
                    arrays.add(tuple(perm))
                    arrays.add(tuple(perm.index(y)+1 for y in range(1, q)))
        for a in sequences:
            for b in sequences:
                arrays.add(tuple(b.index((1 ^ v) if q == 8 else (1-v) % q) for v in a[1:]))
        for perm in arrays:
            n = len(perm)
            points = [(i, y-1) for i, y in enumerate(perm)]
            good = allowed(points, n, n)
            assert good == [h for h in range(n, 2*n) if direct(points, h)]
            assert good[0] < 2*n-2
            if n >= 5:
                assert set(good).intersection(2*n-k for k in (3, 4, 5))
        print(f"field order {q}, all {len(arrays)} distinct small arrays passed")
    # General rectangles can have vertical pairs and repeated rows.
    count = 0
    for points in combinations([(x, y) for x in range(4) for y in range(3)], 4):
        try:
            good = allowed(points, 3, 4)
        except ValueError:
            assert not direct(points, 5)
            continue
        assert good == [h for h in range(3, 6) if direct(points, h)]
        count += 1
    print(f"{count} four-mark Golomb rectangles checked against direct differences")


if __name__ == '__main__':
    verify_small()
