"""Exact bounded synthesis for caller-local, private, perfect-recall gossip controllers."""
import argparse
from functools import cache
from itertools import permutations


class Search:
    def __init__(self, size, budget):
        self.size = size
        self.budget = budget
        self.full = (1 << size) - 1
        self.initial = (tuple(1 << i for i in range(size)), tuple(range(size)), budget)
        self.arcs = tuple(permutations(range(size), 2))
        self.observations = {}
        self.owners = list(range(size))
        self.mentioned = [1 << i for i in range(size)]
        self.nodes = 0

    def observe(self, previous, caller, callee, result):
        key = previous, caller, callee, result
        if key not in self.observations:
            self.observations[key] = self.size + len(self.observations)
            self.owners.append(self.owners[previous])
            self.mentioned.append(self.mentioned[previous] | (1 << caller) | (1 << callee) | result)
        return self.observations[key]

    @cache
    def opportunity(self, state, remaining):
        """Two necessary capacity conditions; permitting extra states only weakens the lower bound."""
        if sum(mask != self.full for mask in state) > 2 * remaining:
            return False
        return all(sum(not (mask & (1 << i)) for mask in state) <= remaining
                   for i in range(self.size))

    @cache
    def transitions(self, state, views, remaining):
        possible, impossible = {}, set()
        for i, j in self.arcs:
            action = views[i], j
            union = state[i] | state[j]
            changes = list(state)
            changes[i] = changes[j] = union
            new_state = tuple(changes)
            if not self.opportunity(new_state, remaining - 1):
                impossible.add(action)
                continue
            observed = list(views)
            for participant in (i, j):
                observed[participant] = self.observe(views[participant], i, j, union)
            possible[action] = new_state, tuple(observed), remaining - 1
        return possible, impossible

    def solve(self, decisions):
        self.nodes += 1
        states, seen = [self.initial], {self.initial}
        forbidden = set()
        deadlocks = []
        for state, views, remaining in states:
            if all(mask == self.full for mask in state):
                continue
            table, impossible = self.transitions(state, views, remaining)
            if decisions & impossible:
                return None
            forbidden.update(impossible)
            enabled = decisions & table.keys()
            if not enabled:
                deadlocks.append(table.keys())
            for action in sorted(enabled):
                successor = table[action]
                if successor not in seen:
                    states.append(successor)
                    seen.add(successor)
        if not deadlocks:
            return decisions
        options = min((actions - forbidden for actions in deadlocks), key=len)
        # Agents absent from every selected rule can be permuted freely.
        # They have participated in no reachable call under this partial policy.
        used = 0
        for observation, target in decisions:
            used |= self.mentioned[observation] | (1 << target)
        orbits = set()
        for action in sorted(options):
            observation, target = action
            caller = self.owners[observation]
            orbit = (observation if used & (1 << caller) else -1,
                     target if used & (1 << target) else -1)
            if orbit in orbits:
                continue
            orbits.add(orbit)
            result = self.solve(decisions | {action})
            if result is not None:
                return result
        return None

    def lower_bound(self):
        # Any successful initial configuration has some permitted first call.
        # Relabel its caller and callee. Allow arbitrary sets of local decisions thereafter.
        result = self.solve({(0, 1)})
        if result is not None:
            raise ValueError('Found a candidate controller', result)
        print(f'n={self.size}, bound={self.budget}: no private-history controller; '
              f'{self.nodes} policy branches, {len(self.observations)} noninitial views.', flush=True)

    def positive_control(self):
        # Only agent 0 calls. Its private history distinguishes all steps.
        state, views, remaining = self.initial
        decisions = set()
        for target in [*range(1, self.size), *range(1, self.size - 1)]:
            action = views[0], target
            decisions.add(action)
            table, _ = self.transitions(state, views, remaining)
            state, views, remaining = table[action]
        assert all(x == self.full for x in state)
        assert self.solve(decisions) == decisions
        print(f'n={self.size}: verified a {self.budget}-call private-history controller.', flush=True)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('size', type=int, choices=range(4, 11))
    args = parser.parse_args()
    Search(args.size, 2 * args.size - 3).positive_control()
    Search(args.size, 2 * args.size - 4).lower_bound()
