"""Finite-volume checks with rational flows and certified rational log bounds."""
from fractions import Fraction as F
from itertools import product


def log_bounds(x, terms=12):
    if x < 1:
        low, high = log_bounds(1/x, terms)
        return -high, -low
    u = (x-1)/(x+1)
    low = 2*sum(u**(2*k+1)/(2*k+1) for k in range(terms))
    tail = 2*u**(2*terms+1)/((2*terms+1)*(1-u*u))
    return low, low+tail


def check_flows():
    total = 0
    for u, v in product(range(1, 8), repeat=2):
        low, high = log_bounds(F(u,v))
        magnitude = max(abs(low),abs(high))
        assert min(u,v)*magnitude**2 <= max(u,v)
        for A, B in product(range(u+1), range(v+1)):
            if (B-A)*(u-v) <= 0:
                continue
            assert A+B <= 2*min(u,v)
            assert abs(A-B)*magnitude <= max(u,v)
            if A and B:
                l, h = log_bounds(F(A,B),24)
                # The series lower estimate can miss the exact lower bound at equality only.
                assert min((A-B)*l,(A-B)*h) >= F(2*(A-B)**2,A+B)
            total += 1
    return total


def check_box(columns, rows, q):
    size = columns*rows
    vertices = range(size)
    neighbors = {}
    for site in vertices:
        i,j = divmod(site,columns)
        neighbors[site] = tuple(u*columns+v for u,v in ((i-1,j),(i+1,j),(i,j-1),(i,j+1))
                                if 0 <= u < rows and 0 <= v < columns)
    path = [i*columns+j for i in range(rows) for j in (range(columns) if i%2==0 else reversed(range(columns)))]
    assert all(v in neighbors[u] for u,v in zip(path,path[1:]))
    weights = [(q/(1-q))**s.bit_count() for s in range(1<<size)]
    arcs = {s:set() for s in range(1<<size)}
    transitions = 0
    for s in arcs:
        for i in vertices:
            if not any((s>>j)&1 for j in neighbors[i]):
                continue
            t = s ^ (1<<i)
            flip = 1-q if s & (1<<i) else q
            assert weights[s]*flip == weights[t]*(1-flip)
            arcs[s].add(t)
            transitions += 1
    reached, stack = {1}, [1]
    while stack:
        fresh = arcs[stack.pop()]-reached
        reached.update(fresh)
        stack.extend(fresh)
    assert reached == set(arcs)-{0} and not arcs[0]
    assert sum(weights[1:]) == (1/(1-q))**size-1
    return transitions


if __name__ == '__main__':
    flows = check_flows()
    moves = sum(check_box(3,2,q) for q in (F(1,5),F(1,2),F(5,6)))
    shells = 0
    for s in range(1,20):
        for a in range(1,s+1):
            for extra in (F(0),F(1,3),F(5)):
                b = a+F(a*a,s)+extra
                assert F(1,2*s) <= F(1,a)-1/b
                shells += 1
    print(f'{flows} favorable boundary flows; {moves} box transitions; {shells} exact shell bounds passed')
