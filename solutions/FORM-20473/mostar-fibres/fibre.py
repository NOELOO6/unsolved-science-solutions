"""Compile one fixed-rank, fixed-Mostar core fibre to SMT-LIB linear integer arithmetic.
Usage: python fibre.py 3 '0-1,0-1,0-1' > theta.smt2
A model gives the subdivision lengths L0,L1,... . The core may contain loops.
"""
import argparse
from itertools import product

PRELUDE = """(set-logic LIA)
(define-fun mn ((x Int)(y Int)) Int (ite (< x y) x y))
(define-fun mx ((x Int)(y Int)) Int (ite (> x y) x y))
(define-fun size ((lo Int)(hi Int)) Int (mx 0 (+ (- hi lo) 1)))
(define-fun cnt ((lo Int)(hi Int)(a Int)(b Int)(c Int)(d Int)) Int
 (+ (ite (< a c)
     (size lo (mn hi (mn (div (- b a) 2) (div (- d a 1) 2)))) 0)
    (ite (< b d)
     (size (mx lo (+ 1 (mx (div (- b a) 2) (div (- b c) 2)))) hi) 0)))"""


def fold(op, terms):
    terms = list(terms)
    acc = terms[0]
    for term in terms[1:]:
        acc = f"({op} {acc} {term})"
    return acc


def emit(edges, target):
    if not edges or target < 0 or any(min(e) < 0 for e in edges):
        raise ValueError("supply nonnegative endpoints and a nonnegative index")
    nodes = sorted(set(v for e in edges for v in e))
    reached = {nodes[0]}
    for _ in nodes:
        for i,j in edges:
            if i in reached or j in reached:
                reached.update((i,j))
    if reached != set(nodes):
        raise ValueError("the core must be connected")
    rows = [PRELUDE]
    def define(name, expr, params=()):
        args = ''.join(f'({a} Int)' for a in params)
        rows.append(f'(define-fun {name} ({args}) Int {expr})')
        return name
    def declare(name):
        rows.append(f'(declare-const {name} Int)')
    for k,(i,j) in enumerate(edges):
        declare(f'L{k}')
        rows.append(f'(assert (>= L{k} {3 if i==j else 1}))')
        for h in range(k):
            if i!=j and set(edges[h])=={i,j}:
                rows.append(f'(assert (or (> L{h} 1) (> L{k} 1)))')
    infinity = define('INF', '(+ 1 '+ ' '.join(f'L{k}' for k in range(len(edges)))+')')
    dist = {}
    for i,j in product(nodes,repeat=2):
        lens=[f'L{k}' for k,e in enumerate(edges) if set(e)=={i,j}]
        dist[i,j] = '0' if i==j else fold('mn',lens) if lens else infinity
    for stage,v in enumerate(nodes):
        dist = {(i,j): define(f'D{stage}_{i}_{j}',f'(mn {dist[i,j]} (+ {dist[i,v]} {dist[v,j]}))')
                for i,j in product(nodes,repeat=2)}
    for k,(u,v) in enumerate(edges):
        for j in nodes:
            define(f'P{k}_{j}',f'(mn (+ x {dist[u,j]}) (+ (- L{k} x) {dist[v,j]}))',['x'])
        terms=[f'(ite (< (P{k}_{j} x) (P{k}_{j} y)) 1 0)' for j in nodes]
        for h,(i,j) in enumerate(edges):
            def sides(s):
                a=f'(P{k}_{i} {s})'
                b=f'(+ (P{k}_{j} {s}) L{h})'
                lo, hi='1',f'(- L{h} 1)'
                if k!=h:
                    return [(lo,hi,a,b)]
                return [(lo,f'(mn {hi} (- {s} 1))',a,f'(mn {b} {s})'),
                        (f'(mx {lo} {s})',hi,f'(mn {a} (- {s}))',b)]
            for (lo,hi,a,b),(lo2,hi2,c,d) in product(sides('x'),sides('y')):
                terms.append(f'(cnt (mx {lo} {lo2}) (mn {hi} {hi2}) {a} {b} {c} {d})')
        define(f'N{k}',fold('+',terms),['x','y'])
        define(f'B{k}',f'(- (N{k} x (+ x 1)) (N{k} (+ x 1) x))',['x'])
    # Index the unit edges by a single integer in contiguous blocks.
    offsets=['0']
    for k in range(len(edges)):
        offsets.append(define(f'end{k}',f'(+ {offsets[-1]} L{k})'))
    expr='0'
    for k in reversed(range(len(edges))):
        val=f'(B{k} (- v {offsets[k]}))'
        expr=f'(ite (< v end{k}) (mx {val} (- {val})) {expr})'
    define('weight',expr,['v'])
    # List positive unit edges in strictly increasing order. Unused slots
    # are filled by the end sentinel, where the defined weight is zero.
    last=offsets[-1]
    slots=[f't{k}' for k in range(target)]
    for k,t in enumerate(slots):
        declare(t)
        rows.append(f'(assert (and (<= 0 {t}) (<= {t} {last})))')
        if k:
            rows.append(f'(assert (or (< {slots[k-1]} {t}) (and (= {slots[k-1]} {last}) (= {t} {last}))))')
    allowed='false' if not slots else fold('or',[f'(= v {t})' for t in slots])
    rows.append(f'(assert (forall ((v Int)) (=> (and (<= 0 v) (< v {last}) (> (weight v) 0)) {allowed})))')
    total=fold('+',[f'(weight {t})' for t in slots]) if slots else '0'
    rows.extend([f'(assert (= {target} {total}))','(check-sat)'])
    return '\n'.join(rows)+'\n'


if __name__ == '__main__':
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument('target',type=int)
    p.add_argument('edges',help='ordered pairs of nonnegative core labels, e.g. 0-1,0-1,0-1')
    args=p.parse_args()
    print(emit([tuple(map(int,e.split('-'))) for e in args.edges.split(',')],args.target),end='')
