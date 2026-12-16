"""Export dyadic factors, including the selected four-point blocks."""
import os,sys,json,lzma
from pathlib import Path
if os.getenv('SOLID')=='1':
    from strong import Strong as Hinge,HSET
else:
    from full import Full as Hinge,HSET
from core import mat
import numpy as np
B=Hinge(int(os.getenv('D','4')),10)
B.build()
Z=np.load(os.environ['TAG']+'.pol.npy')
assert len(Z)==len(B.entry)
bits=int(sys.argv[1])
out=sys.argv[2]
factors=[]
for n,i,tag,k in B.blocks:
    z=mat(Z[i:i+n*(n+1)//2],n)
    assert tag[0]!='angle'
    w,v=np.linalg.eigh(z)
    keep=w>float(os.getenv('DROP','0'))
    y=v[:,keep]*np.sqrt(w[keep])
    y=np.linalg.qr(y.T,mode='r').T
    if y.size:
        U=np.rint(y*2**bits)
        assert np.max(abs(U),initial=0)<2**62
        a=U.astype(np.int64)
        factors.append(a[:,np.any(a,axis=0)].tolist())
    else:factors.append([])
opts=dict(level=int(os.getenv('LEVEL','0')),rich=os.getenv('RICH',''),local=os.getenv('LOCAL')=='1',patches=HSET,join=int(os.getenv("JOIN","2")),compounds=os.getenv("COMPOUND",""),endpoints=bool(os.getenv("ENDPTS")),sign=not os.getenv("NOSIGN"),rank=not os.getenv("NOD"))
with lzma.open(out,'wt',preset=3) as f:
    json.dump(dict(row=int(os.environ['ROW']),strong=os.getenv('SOLID')=='1',gates=int(os.getenv('GATES','0')),rims=int(os.getenv('RIMS','0')),profile=os.getenv('PROFILE','full'),D=B.D,bits=bits,factors=factors,angles=None,four=opts),f,separators=(',',':'))
print('Exported',Path(out).stat().st_size,"bytes")
