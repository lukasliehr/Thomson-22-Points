"""Numerical proposal on a prescribed set of weak-edge orbits."""
import os
from itertools import combinations

import cases
import state
from full import Full, E0, ORD, pair_mult


def retained(t):
    return sum(e in E0 for e in combinations(t, 2)) >= 2


if os.getenv('SPARSE') == '1' and os.getenv('SCRIPT') != 'export':
    state.triples = [t for t in state.triples if retained(t)]

prior = sorted(map(int, os.environ['PRIOR'].split(','))) if os.getenv('PRIOR') else []
target = sorted(map(int, os.environ['GE'].removeprefix('1:').split(',')))
assert os.environ['GE'].startswith('1:') and target
assert not set(prior).intersection(target)
assert len(set(target)) == len(target)
assert all(i in range(len(ORD)) for i in prior + target)
cases.ACTIVE.difference_update(ORD[i] for i in prior)


class Branch(Full):
    def simple(self):
        super().simple()
        # A tiny inward change to the threshold avoids requiring a
        # numerically tight solution on the boundary of the positive cone.
        row = {self.O[ORD[i]]: pair_mult[ORD[i]] for i in target}
        row[-1] = -1 + 1e-5
        self.block(1, ('condition',))
        self.row(0, 0, row)
