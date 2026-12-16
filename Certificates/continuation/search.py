"""Numerical proposals for the reduced spoke calculation. See replay.py for acceptance."""
import lzma
import os
from pathlib import Path
import runpy
import sys

import numpy as np
from core import mat
from transport import encode
import cases
import state
from condition import Split, HSET
import full

ROOT = Path(__file__).resolve().parents[1]
ROW = int(os.environ['ROW'])
TAG = os.environ['TAG']
D = int(os.environ['D'])
BITS = int(os.getenv('BITS', '28'))
prior = sorted(int(i) for i in os.getenv('PRIOR','').split(',') if i)
cases.ACTIVE.difference_update(cases.ORD[i] for i in prior)
all_triples = state.triples
state.triples = [t for t in all_triples if sum(e in cases.E0 for e in cases.choose(t, 2)) >= 2]
assert state.PROFILE == 'spokes'


class Search(Split):
    def simple(self):
        super().simple()
        if os.getenv('GE') or os.getenv('LE'):
            sign = 1 if os.getenv('GE') else -1
            n, indices = (os.getenv('GE') or os.environ['LE']).split(':')
            overlap = [cases.ORD[int(i)] for i in indices.split(',')]
            row = {self.O[e]: sign*cases.pair_mult[e] for e in overlap}
            # Slight relaxation for numerical interior. Use the actual integer at replay.
            row[-1] = -sign*int(n) + .00001
            self.block(1, ('count_cut',))
            self.row(0, 0, row)


def factor(z, n):
    w, v = np.linalg.eigh(mat(z, n))
    keep = w > 0
    Y = v[:, keep]*np.sqrt(w[keep])
    if not Y.size:
        return []
    a = np.rint(np.linalg.qr(Y.T, mode='r').T * 2**BITS)
    assert np.max(abs(a)) < 2**62
    return a[:, np.any(a, axis=0)].astype(np.int64).tolist()


def export():
    M = Search(D, 10)
    M.build()
    Z = np.load(TAG + '.pol.npy')
    assert len(Z) == len(M.entry)
    # Omitted triples have fewer than two mesh edges. None is facial.
    # Eight blocks per omitted triple in third/verify4.py's inherited intervals().
    factors = []
    terms = {}
    cut = None
    joined = False
    for n, i, tag, loc in M.blocks:
        F = factor(Z[i:i+n*(n+1)//2], n)
        if tag[0] == 'count_cut':
            sign = 1 if os.getenv('GE') else -1
            k, indices = (os.getenv('GE') or os.environ['LE']).split(':')
            cut = dict(sign=sign, min=int(k), indices=sorted(map(int, indices.split(','))),
                       price=sum(v*v for v in F[0]) if F else 0)
        elif loc and loc[0] == 'local':
            assert not joined
            terms.setdefault(loc[1], []).append(F)
        else:
            if loc and loc[0] == 'hinge' and not joined:
                assert list(terms) == state.triples
                for t in all_triples:
                    factors.extend(terms.get(t, [[]]*8))
                joined = True
            factors.append(F)
    assert joined
    options = dict(level=2,rich='A',local=True,patches=HSET,join=2,
                   compounds='2',endpoints=True,sign=True,rank=True)
    data = dict(row=ROW,strong=False,gates=1,rims=1,profile='spokes',D=D,bits=BITS,
                factors=factors,angles=None,four=options,prior=prior,cut=cut)
    target = Path(TAG+'.qx')
    target.write_bytes(lzma.compress(encode(data),preset=2))
    print('Packed', target, 'prior', prior, 'cut', cut)


if os.getenv('REUSE') != '1':
    full.Full = Search
    try:
        runpy.run_path(str(ROOT/'third/fhl.py'))
    except SystemExit as exc:
        if exc.code != 3 or os.getenv('FLOOR') != '1':
            raise
        # The driver skips refinement when the target is missed.
        from core import NT
        import polish
        model = Search(D,10)
        model.build()
        problem = model.numerical()
        z = polish.improve(problem, NT(problem), np.load(TAG+'.npy'),2,1.e-14)
        np.save(TAG+'.pol.npy',z)
export()
