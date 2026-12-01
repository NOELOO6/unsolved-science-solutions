"""Reconstruct the two explicitly rooted subcubic trees and their polynomials."""
from functools import cache
import json
from pathlib import Path
import sys
from energy import add, mul, product, quotient, poly_gcd, energy_certificate, graph_poly

X = (0, 1)
ONE = (1,)
def f(k):
    return (-k, 0, 1)
GOLD = (1, 0, -3, 0, 1)
SWITCH_RATIOS = {
    'U': (f(1), X),
    'V': (mul((0,0,1), f(4)), ONE),
    'C': (mul(X, f(3)), ONE),
    'W': (mul((0,0,0,1), f(4)), GOLD),
}
NUM = product((f(5), f(1), f(1)))
DEN = mul(GOLD, f(4))


def parse(text):
    stack = []
    for c in text:
        if c == '(':
            stack.append([])
        elif c == ')':
            out = tuple(stack.pop())
            if stack:
                stack[-1].append(out)
        else:
            raise ValueError(c)
    assert not stack
    return out


@cache
def rooted(t):
    children = [rooted(s) for s in t]
    polys = [p for p,_ in children]
    minor = product(polys)
    det = mul(X, minor)
    for i, (_, subminor) in enumerate(children):
        det = add(det, mul(subminor, product(polys[:i]+polys[i+1:])), -1)
    return det, minor


def size(t):
    return 1+sum(size(s) for s in t)


def graph(t):
    edges = []
    n = 0
    def visit(s, parent):
        nonlocal n
        i = n
        n += 1
        if parent is not None:
            edges.append((i,parent))
        for child in s:
            visit(child,i)
    visit(t,None)
    return {'n':n, 'edges':edges}


def transform(t):
    # The root reserves one external edge. Every old vertex has two child
    # positions: subdivide the occupied ones and fill the rest with leaves.
    return tuple((transform(c),) for c in t) + ((),)*(2-len(t))


def branch_pair():
    data = json.loads(Path(__file__).with_name('switches.json').read_text())
    pairs = {k:tuple(map(parse,v)) for k,v in data.items()}
    for k,(a,b) in pairs.items():
        p,r = rooted(a)
        q,s = rooted(b)
        num,den = SWITCH_RATIOS[k]
        assert mul(r,q) == mul(s,p) and mul(p,den) == mul(q,num)
        for t in (a,b):
            g = graph(t)
            assert graph_poly(g['n'],g['edges']) == rooted(t)[0]
    pairs['D'] = tuple(transform(t) for t in pairs['V'])
    def path(branches):
        head = (branches[-1],)
        for b in reversed(branches[:-1]):
            head = (b,head)
        return head
    arrangement = [('D',0),('W',0),('U',0),('C',1),('C',1),('V',1),('V',1)]
    return tuple(path([pairs[k][side ^ sign] for k,sign in arrangement]) for side in (0,1))


def check_pair(t,u):
    p,r = rooted(t)
    q,s = rooted(u)
    assert mul(r,q) == mul(s,p)
    assert mul(p,DEN) == mul(q,NUM)
    common = poly_gcd(p,q)
    assert quotient(p,common) == NUM and quotient(q,common) == DEN
    cert = energy_certificate(p,q)
    assert cert['order'] == 0
    return cert


def main():
    a,b = branch_pair()
    if '--graphs' in sys.argv:
        print(json.dumps([graph(a), graph(b)]))
        return
    assert size(a) == size(b) == 107
    for t in (a,b):
        g = graph(t)
        degree = [0]*g['n']
        for u,v in g['edges']:
            degree[u] += 1
            degree[v] += 1
        assert degree[0] == 2 and max(degree) == 3
    cert = check_pair(a,b)
    # Independent host tests. Joining through a root may increase the
    # host's degree, so include paths, stars and asymmetric branching.
    hosts = [(), ((),), ((),()), (((),),((),())), ((),(),(),())]
    for h in hosts:
        check_pair((a,)+h,(b,)+h)
    print("Subcubic limbs: 107 vertices each; 8 seed determinants independently verified.")
    print("Exact rational spectral ratio verified for both limbs and five hosts.")
    print("Positive subset sums above the common cut", cert['cut'], cert['roots_above'])


if __name__ == '__main__':
    main()
