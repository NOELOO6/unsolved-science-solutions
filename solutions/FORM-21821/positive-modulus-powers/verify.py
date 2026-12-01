"""Exact arithmetic for the positive witness and the two-dimensional formula."""
from fractions import Fraction
from itertools import permutations, product


def diag(entries):
    return [[x if i == j else 0 for j in range(len(entries))]
            for i, x in enumerate(entries)]


def mul(left, right):
    cols = list(zip(*right))
    return [[sum(x*y for x, y in zip(row, col)) for col in cols] for row in left]


def add(left, right):
    return [[a+b for a, b in zip(row, other)] for row, other in zip(left, right)]


def power(matrix, exponent):
    result = diag([1] * len(matrix))
    for _ in range(exponent):
        result = mul(result, matrix)
    return result


def det(matrix):
    size = len(matrix)
    result = 0
    for perm in permutations(range(size)):
        term = (-1)**sum(perm[i] > perm[j] for i in range(size) for j in range(i+1, size))
        for i, j in enumerate(perm):
            term *= matrix[i][j]
        result += term
    return result


def arguments(a, b, k, half_p):
    ab, ba = mul(a, b), mul(b, a)
    return [det(add(power(a, k), power(mul(x,y), half_p))) for x,y in ((ba,ab),(ab,ba))]


def main():
    m = [[14,6,-1],[6,14,5],[-1,5,4]]
    assert [det([row[:j] for row in m[:j]]) for j in (1,2,3)] == [14,160,216]
    b = [[Fraction(x,32) for x in row] for row in m]
    left, right = arguments(diag([1,2,8]), b, 7, 3)
    assert [left*32**18, right*32**18] == [
        436967830149803052126429758472847360,
        445336695317366136430718538628464640]
    assert left < right
    cases = 0
    for a1,a2,x,y,z,k,r in product((1,2),(2,3),(-1,2),(0,1,2),(-2,1),(1,3,7),(1,2,3)):
        a, b = diag((a1,a2)), [[x,y],[y,z]]
        left, right = arguments(a,b,k,r)
        p = mul(mul(b, power(a,2)), b)
        # Cayley-Hamilton slope for f(t)=t^r, including double eigenvalues.
        trace, determinant = p[0][0]+p[1][1], det(p)
        slope = (1, trace, trace**2-determinant)[r-1]
        assert left-right == slope*(a2**k-a1**k)*(a2**2-a1**2)*y**2 >= 0
        cases += 1
    print(f"Positive-definite 3x3 witness and {cases} two-dimensional identities verified.")


if __name__ == "__main__":
    main()
