"""Rational checks of the polling fluid map, fixed orbit and deterministic-renewal example."""
from fractions import Fraction as F
from itertools import product


def multiplier(load, gates):
    if gates is None:
        return 1/(1-load)
    return sum((load**j for j in range(gates)), F(0))


def cycle(initial, loads, gates, setups):
    work = list(initial)
    visits, gates_seen = [], []
    for i, (rho, generations, setup) in enumerate(zip(loads, gates, setups)):
        gates_seen.append(work[i])
        v = multiplier(rho, generations) * work[i]
        work[i] -= v
        work = [x + r*(v+setup) for x, r in zip(work, loads)]
        visits.append(v)
    return work, visits, gates_seen


def fixed(loads, gates, setups):
    # Reconstruct each station's stage-1 workload from its own preceding visit.
    period = sum(setups)/(1-sum(loads))
    visits = [r*period for r in loads]
    work = []
    for i, r in enumerate(loads):
        gate = visits[i]/multiplier(r, gates[i])
        elapsed = sum(visits[:i]) + sum(setups[:i])
        work.append(gate-r*elapsed)
    new, calculated, starts = cycle(work, loads, gates, setups)
    assert new == work and calculated == visits
    assert all(x>=0 for x in work)
    for i, r in enumerate(loads):
        phi = 1 if gates[i] is None else 1-r**gates[i]
        assert starts[i]/r == (1-r)*period/phi
    return work, starts


def deterministic_renewals():
    gaps, service, phases = [7, 11, 13], [1, 2, 3], [3, 5, 7]
    loads = [F(b, a) for a, b in zip(gaps, service)]
    gates, fractions = [1, 2, None], [F(1, 4), F(1, 2), F(1, 4)]
    _, target = fixed(loads, gates, fractions)
    def arrivals(i, t):
        return max(0, (t-phases[i])//gaps[i]+1)
    for scale in (100, 1000, 10000):
        served = [0]*3
        time = 0
        for _ in range(25):
            observations = []
            for i, g in enumerate(gates):
                observations.append((arrivals(i,time)-served[i])*service[i])
                generation = 0
                while g is None or generation < g:
                    pending = arrivals(i, time)-served[i]
                    if pending == 0:
                        break
                    served[i] += pending
                    time += pending*service[i]
                    generation += 1
                time += int(scale*fractions[i])
        assert all(abs(w-scale*x)<=10 for w,x in zip(observations,target))
        print(f'S={scale}, exact periodic-arrival gate workloads {observations}')


if __name__ == '__main__':
    loads = [F(1,7), F(2,9), F(1,5)]
    setups = [F(1,7), F(2,7), F(4,7)]
    for gates in product((1,2,3,None),repeat=3):
        fixed(loads,gates,setups)
        for j in range(3):
            basis = [F(int(i==j)) for i in range(3)]
            out, _, _ = cycle(basis,loads,gates,[0]*3)
            assert min(out)>=0 and sum(out)<=sum(loads)
    _, starts = fixed([F(1,4)]*3,[None]*3,[F(1,3)]*3)
    assert starts == [F(3,4)]*3
    print('Checked the fixed point and contraction on 64 discipline mixtures.')
    deterministic_renewals()
