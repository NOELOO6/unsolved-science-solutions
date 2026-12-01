"""Exact limiting phase for a finite bistochastic quadratic operator.

P[i][j][k] uses source/source/target order. Inputs are exact rational numbers;
the caller supplies a symmetric stochastic tensor satisfying majorization.
"""
from collections import deque
from fractions import Fraction as F
from math import gcd


def apply_tensor(P, x):
    n = len(x)
    return [sum(P[i][j][k]*x[i]*x[j] for i in range(n) for j in range(n))
            for k in range(n)]


def face_matrix(P, source, target):
    q = len(source)
    return [[F(2, q)*sum(P[i][j][k] for j in source)-F(1, q)
             for i in source] for k in target]


def multiply(A, B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]


def act(A, x):
    return [sum(a*b for a,b in zip(row,x)) for row in A]


def cyclic_classes(M):
    q = len(M)
    successors = [[j for j in range(q) if M[j][i] > 0] for i in range(q)]
    unseen, classes = set(range(q)), []
    # For a doubly stochastic matrix all communicating components are closed.
    while unseen:
        start = min(unseen)
        depth, queue = {start: 0}, deque([start])
        period = 0
        while queue:
            i = queue.popleft()
            for j in successors[i]:
                if j not in depth:
                    depth[j] = depth[i]+1
                    queue.append(j)
                period = gcd(period, depth[i]+1-depth[j])
        unseen.difference_update(depth)
        classes.append([[i for i in depth if depth[i] % period == k]
                        for k in range(period)])
    return classes


def limiting_phase(P, x, n):
    """Return the cycle point at absolute time n, or the actual prefix if n is earlier."""
    if n < 0:
        raise ValueError('time must be nonnegative')
    x = list(map(F, x))
    if min(x) < 0 or sum(x) != 1:
        raise ValueError('initial vector must be a probability vector')
    m = len(x)
    support = tuple(i for i,v in enumerate(x) if v)
    path, seen = [], {}
    while support not in seen:
        seen[support] = len(path)
        path.append(support)
        support = tuple(k for k in range(m) if any(P[i][j][k] > 0
                        for i in support for j in support))
    prefix = seen[support]
    for _ in range(min(n,prefix)):
        x = apply_tensor(P,x)
    if n < prefix:
        return x
    faces = path[prefix:]
    matrices = [face_matrix(P,S,faces[(i+1)%len(faces)]) for i,S in enumerate(faces)]
    q = len(faces[0])
    C = [[F(int(i==j)) for j in range(q)] for i in range(q)]
    for M in matrices:
        C = multiply(M,C)
    circuits,rem = divmod(n-prefix,len(faces))
    projected = [F(0)]*q
    for component in cyclic_classes(C):
        for k, block in enumerate(component):
            level = sum(x[faces[0][i]] for i in block)/len(block)
            for j in component[(k+circuits)%len(component)]:
                projected[j] = level
    for M in matrices[:rem]:
        projected = act(M, projected)
    result = [F(0)]*m
    for i,k in enumerate(faces[rem]):
        result[k] = projected[i]
    return result
