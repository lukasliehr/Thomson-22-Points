"""Audit format and nested stream identity only. This does not recheck energy bounds."""
from pathlib import Path
import hashlib,sys
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parents[1]
def read(name,n,prev=None):
    raw=(root/name).read_bytes()
    assert len(raw)==41*n
    rows=raw.splitlines(keepends=True)
    assert len(rows)==len(set(rows))==n
    assert all(len(s)==41 and s[0]==85 and s[-1]==10 and 63<=min(s[1:-1]) and max(s[1:-1])<=126 and (s[39]-63)%8==0 for s in rows)
    if prev is not None:
        source=iter(prev)
        assert all(row in source for row in rows)
    print(name,n,hashlib.sha256(raw).hexdigest())
    return rows
first=read('maps/residual.g6',114763)
remaining=read('finish/remaining.g6',98282,first)
full=read('finish/full-left.g6',21575,remaining)
full=read('sieve/allstrong.g6',833,full)
full=read('sieve/strong-open.g6',99,full)
full=read('sieve/strong.g6',63,full)
strong=read('endgame/strong.g6',62,full)
assert strong==full[:47]+full[48:]
wa=read('families/weak.g6',20539,remaining)
weak=read('families/weak-open.g6',16060,wa)
assert remaining[63626]==weak[10157] and full[47]==weak[11323]
assert set(strong)<=set(weak)
print('PASS ordered residual streams. Branches share',len(set(weak)&set(strong)),'mesh labels.')
