"""Numerical compression. Only check.py checks a proposed witness."""
import os,sys,json,lzma
from pathlib import Path
src,case,deg,bits,drop,out=sys.argv[1:]
os.environ.update(ROW=case,DF='4',STYLE='0')
from cases import Hybrid
from core import mat
import numpy as np
B=Hybrid(int(deg),10)
B.build()
Z=np.load(src+'.pol.npy')
assert len(Z)==len(B.entry)
bits=int(bits);drop=float(drop)
factors=[]

for n,i,tag,k in B.blocks:
    z=mat(Z[i:i+n*(n+1)//2],n)
    w,v=np.linalg.eigh(z)
    keep=w>drop
    y=v[:,keep]*np.sqrt(w[keep])
    y=np.linalg.qr(y.T,mode='r').T
    if y.size:
        U=np.rint(y*2**bits)
        assert np.max(abs(U),initial=0)<2**62
        factors.append(U.astype(np.int64).tolist())
    else:factors.append([])
with lzma.open(out,'wt',preset=5) as f:
    json.dump(dict(row=int(case),rims=int(os.environ.get("RIMS","0")),gates=int(os.environ.get("GATES","0")),profile=os.getenv("PROFILE","full"),D=int(deg),bits=bits,factors=factors,angles=None),f,separators=(',',':'))
print(Path(out).stat().st_size,"bytes")
