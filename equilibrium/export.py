"""Round as in third/pack4.py and store the additional scalar separately."""
import lzma
import os
import sys
from pathlib import Path

import numpy as np
from branch import Branch, prior, retained, target
from core import mat
from full import HSET
from transport import encode


def round_factor(z, n, bits):
    w, v = np.linalg.eigh(mat(z, n))
    keep = w > 0
    y = v[:, keep] * np.sqrt(w[keep])
    y = np.linalg.qr(y.T, mode='r').T
    if not y.size:
        return []
    rounded = np.rint(y * 2**bits)
    assert np.max(abs(rounded), initial=0) < 2**62
    a = rounded.astype(np.int64)
    return a[:, np.any(a, axis=0)].tolist()


M = Branch(int(os.environ['D']), 10)
M.build()
z = np.load(os.environ['TAG'] + '.pol.npy')
if os.getenv('SPARSE') == '1':
    # Restore omitted triple blocks in the original order at zero price.
    mask = np.ones(len(M.entry), dtype=bool)
    for n, i, tag, loc in M.blocks:
        if loc and loc[0] == 'local' and not retained(loc[1]):
            mask[i:i+n*(n+1)//2] = False
    expanded = np.zeros(len(M.entry))
    expanded[mask] = z
    z = expanded
assert len(z) == len(M.entry)
bits = int(sys.argv[1])
out = Path(sys.argv[2])
factors, condition = [], None
for n, i, tag, loc in M.blocks:
    factor = round_factor(z[i:i+n*(n+1)//2], n, bits)
    if tag[0] == 'condition':
        assert n == 1 and condition is None
        price = sum(x*x for x in factor[0]) if factor else 0
        condition = dict(prior=prior, set=target, min=1, divisor=1, price=price)
    else:
        factors.append(factor)
assert condition is not None
opts = dict(level=2, rich='A', local=True, patches=HSET, join=2,
            compounds='2', endpoints=True, sign=True, rank=True)
proof = dict(row=int(os.environ['ROW']), strong=False, gates=1, rims=1,
             profile='spokes', D=M.D, bits=bits, factors=factors, angles=None,
             four=opts, condition=condition)
print('Export', condition)
out.write_bytes(lzma.compress(encode(proof), preset=2))
