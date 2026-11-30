"""Exact transfer interval from paired per-principle vote tables; pip install z3-solver."""
from collections import defaultdict
from fractions import Fraction as F
from itertools import product
import json
import sys
import z3


def rat(value):
    value = F(value)
    return z3.Q(value.numerator, value.denominator)


def exact(value):
    if z3.is_int_value(value):
        return F(value.as_long())
    return F(value.numerator_as_long(), value.denominator_as_long())


def step(state, vote, rule):
    if rule == "majority":
        return state+vote
    if rule == "priority":
        return state or vote
    raise ValueError("Rule must be majority or priority in input order")


def advance(state, pair, rules):
    return tuple(step(s, v, rule) for s, v, rule in zip(state, pair, rules))


def disagree(state):
    # Both algorithms default to +1 (response A) when the score is zero.
    return (state[0] >= 0) != (state[1] >= 0)


def transfer(tables, rules=("majority", "majority"), maximize=True):
    """Return exact optimum and a realizing list of (mass, sequence of paired votes)."""
    if len(rules) != 2:
        raise ValueError("Choose one rule for each annotator")
    solver = z3.Optimize()
    layers = []
    incoming = {(0, 0): [rat(1)]}
    for j, table in enumerate(tables):
        if any(len(pair) != 2 or any(v not in (-1, 0, 1) for v in pair) for pair in table):
            raise ValueError("Votes must be ordered pairs over {-1,0,+1}")
        if sum(table.values()) != 1 or any(prob < 0 for prob in table.values()):
            raise ValueError("Each table must be a probability distribution")
        following, by_pair, edges = defaultdict(list), defaultdict(list), {}
        for state, inflow in incoming.items():
            outgoing = []
            for pair, prob in table.items():
                if prob == 0:
                    continue
                target = advance(state, pair, rules)
                var = z3.Real(f"flow_{j}_{len(edges)}")
                solver.add(var >= 0)
                edges[state, pair] = target, var
                outgoing.append(var)
                following[target].append(var)
                by_pair[pair].append(var)
            solver.add(z3.Sum(outgoing) == z3.Sum(inflow))
        for pair, variables in by_pair.items():
            solver.add(z3.Sum(variables) == rat(table[pair]))
        layers.append(edges)
        incoming = following
    objective = z3.Sum([var for state, items in incoming.items() if disagree(state) for var in items]+[rat(0)])
    handle = (solver.maximize if maximize else solver.minimize)(objective)
    assert solver.check() == z3.sat
    optimum = exact(handle.value())
    model = solver.model()
    residual = [{key: [target, exact(model.eval(var))] for key, (target, var) in layer.items()} for layer in layers]
    witness = []
    remaining = F(1)
    while remaining:
        state, word, used, mass = (0, 0), [], [], remaining
        for layer in residual:
            pair, entry = next((p, edge) for (s, p), edge in layer.items() if s == state and edge[1] > 0)
            state = entry[0]
            mass = min(mass, entry[1])
            word.append(pair)
            used.append(entry)
        for entry in used:
            entry[1] -= mass
        witness.append((mass, tuple(word)))
        remaining -= mass
    realized = [defaultdict(F) for _ in tables]
    loss = F(0)
    for mass, word in witness:
        state = (0, 0)
        for j, pair in enumerate(word):
            realized[j][pair] += mass
            state = advance(state, pair, rules)
        loss += mass*disagree(state)
    assert loss == optimum
    assert all({k:v for k,v in got.items() if v} == {k:v for k,v in wanted.items() if v}
               for got, wanted in zip(realized, tables))
    return optimum, witness


def brute(tables, rules, maximize):
    """Separate full-word formulation used only for the small regression tests."""
    solver = z3.Optimize()
    words = list(product(*(table.keys() for table in tables)))
    weights = [z3.Real(f"atom_{i}") for i in range(len(words))]
    solver.add(*(weight >= 0 for weight in weights))
    for j, table in enumerate(tables):
        for pair, prob in table.items():
            solver.add(z3.Sum([w for w, word in zip(weights, words) if word[j]==pair]) == rat(prob))
    terms = [rat(0)]
    for weight, word in zip(weights, words):
        state = (0, 0)
        for pair in word:
            state = advance(state, pair, rules)
        if disagree(state):
            terms.append(weight)
    handle = (solver.maximize if maximize else solver.minimize)(z3.Sum(terms))
    assert solver.check() == z3.sat
    return exact(handle.value())


def self_test():
    first = {(-1, 1):F(1,4), (0, -1):F(1,2), (1, 0):F(1,4)}
    second = {(1, 1):F(1,2), (-1, 0):F(1,4), (0, -1):F(1,4)}
    third = {(1, -1):F(1,3), (-1, 1):F(1,3), (0,0):F(1,3)}
    checks = 0
    for tables in ([first,second], [first,second,third]):
        for rules in product(("majority","priority"), repeat=2):
            for maximize in (False, True):
                optimum, _ = transfer(tables, rules, maximize)
                assert optimum == brute(tables, rules, maximize)
                checks += 1
    print(f"{checks} exact compact/full-word optima and their realizing distributions matched.")


if __name__ == "__main__":
    if sys.argv[1:] == ["--self-test"]:
        self_test()
    else:
        with open(sys.argv[1]) as source:
            data = json.load(source)
        tables = [{tuple(map(int,k.split(","))):F(v) for k,v in row.items()} for row in data["tables"]]
        for maximize in (False, True):
            optimum, witness = transfer(tables, data.get("rules", ["majority","majority"]), maximize)
            print(json.dumps({"endpoint":"upper" if maximize else "lower", "disagreement":str(optimum),
                              "witness":[[str(mass),word] for mass,word in witness]}))
