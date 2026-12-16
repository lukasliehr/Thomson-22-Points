"""Pack a full all-products calculation after the numerical solve."""
from pathlib import Path
import os,lzma
import json
import numpy as np
from core import NT
import polish
from export import factor
from transport import encode
from globalmom import *
from merges import Merge
import state,cases

ROOT=Path(__file__).resolve().parents[1]
known=json.loads((ROOT/'continuation/restrictions.json').read_text())[str(ROW)]
cases.ACTIVE.difference_update(rep(tuple(e)) for e in known['strong'])
Global.hinge=Merge.hinge
if os.getenv("SPINS"):
    from spins import Spins
    assert ROW==12279 and os.environ["SPINS"]=="123"
    cases.ACTIVE.difference_update({(0,2),(0,3)})
    Global=Spins
bits=int(os.getenv('BITS','27'))
M=Global(int(os.environ['D']),10)
M.build()
tag=os.environ['TAG']
if os.getenv('REUSE')!='1':
    f=M.numerical()
    raw=np.load(tag+'.npy')
    Z=polish.improve(f,NT(f),raw.copy(),2,1.e-14)
    print('polished estimate',f.f0-Z@f.b-np.sum(abs(f.c-f.A.T@Z)),flush=True)
    np.save(tag+'.pol.npy',Z)
else:
    Z=np.load(tag+'.pol.npy')
assert len(Z)==len(M.entry)
factors=[]
lift=[]
for n,i,name,loc in M.blocks:
    F=factor(Z[i:i+n*(n+1)//2],n,bits)
    if name[0] in ('all','spin3'):
        lift.append(F)
    else:
        factors.append(F)
        if name==('zonal',10):
            assert len(lift)==(6 if os.getenv('SPINS') else 3)*len(group)
            factors.extend(lift)
opts=dict(level=2,rich='A',local=True,patches=HSET,join=2,
          compounds='2',endpoints=True,sign=True,rank=True)
data=dict(row=ROW,strong=False,gates=1,rims=1,profile='spokes',D=M.D,bits=bits,
          factors=factors,angles=None,four=opts,global_moments=True)
dst=Path(tag+'.qx')
dst.write_bytes(lzma.compress(encode(data),preset=2))
print('Packed',dst)
