"""Reproducible hidden-instrument training and frozen, budgeted test evaluation."""
from fractions import Fraction as F
from math import exp
from random import Random


class Instrument:
    def __init__(self, seed):
        rng = Random(seed)
        specifications = [(1 << j, 2) for j in range(3)]
        specifications += [(0, 50)] * 4
        specifications += [(rng.randrange(1, 4), 35) for _ in range(25)]
        rng.shuffle(specifications)
        self.settings = [(mask, noise, rng.randrange(8), rng.randrange(2))
                         for mask, noise in specifications]

    def specimen(self, z, rng, budget, shifted=False):
        log = []
        def read(j):
            if len(log) >= budget:
                raise ValueError('specimen acquisition budget exceeded')
            log.append(j)
            if j < 3:
                return ((z >> j) & 1) ^ (rng.randrange(100) < 20)
            mask, noise, pos, flip = self.settings[j-3]
            raw = rng.randrange(256)
            if not mask:
                return raw
            if shifted:
                raw = 255 * rng.randrange(2)
            signal = ((mask & z).bit_count() & 1) ^ flip ^ (rng.randrange(100) < noise)
            return (raw & ~(1 << pos)) | (signal << pos)
        return read, log


def train(fresh):
    best = [(-1, None) for _ in range(3)]
    for j in range(3, 35):
        scores = [[0] * 8 for _ in range(3)]
        for _ in range(1024):
            read = fresh()
            reference = [read(i) for i in range(3)]
            y = read(j)
            for s in range(8):
                bit = (y >> s) & 1
                for i, ref in enumerate(reference):
                    scores[i][s] += 1 if ref == bit else -1
        for i, row in enumerate(scores):
            for pos, correlation in enumerate(row):
                if abs(correlation) > best[i][0]:
                    best[i] = abs(correlation), (j, pos, int(correlation < 0))
    return tuple(entry for _, entry in best)


def encode(read, frozen):
    zhat = 0
    for i, (j, pos, offset) in enumerate(frozen):
        def scan():
            return ((read(j) >> pos) & 1) ^ offset
        a, b = scan(), scan()
        bit = a if a == b else scan()
        zhat |= bit << i
    return zhat


def evaluate(instrument, frozen):
    for i, (j, pos, offset) in enumerate(frozen):
        assert instrument.settings[j-3] == (1 << i, 2, pos, offset)
    p = F(2, 100)
    r = 3*p*p-2*p**3
    costs = []
    simulation_errors = 0
    rng = Random(1073)
    for _ in range(2048):
        z = rng.randrange(8)
        read, actions = instrument.specimen(z, rng, 9, shifted=True)
        simulation_errors += encode(read, frozen) != z
        assert all(instrument.settings[j-3][0] != 0 for j in actions)
        assert 6 <= len(actions) <= 9
        costs.append(len(actions))

    # These downstream tasks are supplied to the scorer after training.
    tasks = (lambda z: z.bit_count() & 1, lambda z: (z & 3)==3,
             lambda z: ((z * 5 + 3) % 8))
    reports = []
    for weights in ([1]*8, [16,8,4,2,1,1,1,1]):
        risks = []
        for task in tasks:
            risk = F(0)
            for z, weight in enumerate(weights):
                for error in range(8):
                    h = error.bit_count()
                    if task(z ^ error) != task(z):
                        risk += F(weight, sum(weights)) * r**h * (1-r)**(3-h)
            risks.append(risk)
        assert max(risks) == 1-(1-r)**3 < F(355,100000)
        reports.append([round(float(x),7) for x in risks])
    return reports, simulation_errors, sum(costs)


def main():
    for seed in (983, 7403):
        instrument = Instrument(seed)
        rng = Random(seed+2026)
        def fresh():
            return instrument.specimen(rng.randrange(8), rng, 4)[0]
        frozen = train(fresh)
        risks, errors, reads = evaluate(instrument, frozen)
        print(f'seed {seed}: exact risks {risks}; shifted test {errors}/2048 errors, {reads} acquisitions')
    failure = 2*32*24*exp(-1024*.19**2/2)
    assert failure + 1-(1-F(3,2500)+F(2,125000))**3 < .00357
    print(f'calibration failure bound {failure:.8g}, distractors 4096/32768 candidate scans, '
          '4096/131072 total calibration reads, 0 deployment reads')
    print(f'passive nine-read lower bound {float(F(1,2)*F(33,35)**9):.6f}, low-SNR-only error 0.5')


if __name__ == '__main__':
    main()
