"""Enumerate the order complex itself and reduce its boundary over F_2."""
from check import enumerate_interval, occurrences, standardize

LOW = (1, 3, 4, 5, 2)
HIGH = (7, 10, 1, 3, 4, 5, 2, 9, 12, 6, 11, 8)
FLAG = [1, 7, 7, 7, 7, 1, 6]  # one-based positions in the current permutation


def main():
    assert occurrences(LOW, HIGH) == [(2, 3, 4, 5, 6)]
    mu, below = enumerate_interval(LOW, HIGH)
    assert mu[HIGH] == 1 and len(mu) == 76
    p = HIGH
    for pos in FLAG:
        possible = [standardize(p[:i] + p[i+1:]) for i in range(len(p))]
        p = possible[pos-1]
        assert possible.count(p) == 1
    assert p == LOW

    vertices = sorted(set(mu)-{LOW, HIGH}, key=lambda z: (len(z), z))
    above = [[j for j, q in enumerate(vertices) if p in below[q]] for p in vertices]
    chains = [()]  # the augmentation in degree -1
    sizes, ranks = [1], [0]
    while chains:
        previous = {s: i for i, s in enumerate(chains)}
        new = [s+(j,) for s in chains for j in (above[s[-1]] if s else range(len(vertices)))]
        pivots = {}
        for s in new:
            column = sum(1 << previous[s[:j]+s[j+1:]] for j in range(len(s)))
            while column:
                row = column.bit_length()-1
                if row not in pivots:
                    pivots[row] = column
                    break
                column ^= pivots[row]
        sizes.append(len(new))
        ranks.append(len(pivots))
        chains = new
    betti = [sizes[i]-ranks[i]-ranks[i+1] for i in range(1,len(sizes)-1)]
    assert betti == [0,0,0,0,2,1]
    print("Simplices by dimension:", sizes[1:-1])
    print("Boundary ranks, starting with augmentation:", ranks[1:-1])
    print("Reduced Betti numbers over F_2:", betti)


if __name__ == "__main__":
    main()
