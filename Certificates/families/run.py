"""One exact inequality per mesh for the union of all nonempty weak-edge choices."""
import sys
import os
from pathlib import Path
import numpy as np, ctypes as C,time
from fractions import Fraction as Q
if not __debug__:raise RuntimeError("Enable assertions")
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'sieve'))
from table import table
from measure import solver
LIMIT=Q('185.28753615')
def domains():
    a,b,l=map(Q,('.475','.795','.334978'))
    res=[(a,b),(Q('.515'),b),(Q('.626'),b),(l,a)]
    for c in range(11):
        for h in range(c+1):
            u=c-h
            lo=Q(-1)
            if c:lo=max(2*u*a*a/(1+(u-1)*b)-1,2*(u*a+h*l)**2/(c*(1+(c-1)*b))-1)
            hi=Q('.115') if u==0 else Q('.435') if u==1 else a
            assert -1<=lo<hi
            res.append((lo,hi))
    assert len(res)==70
    return res
def build():
    t,rows=table(7,5,domains())
    Path('price.table').write_bytes(bytes(t))
    print(rows,len(t),flush=True)
def run(src,dst,rounds=(200,230,320),p=.24):
    tic=time.monotonic()
    t=np.fromfile('price.table',dtype=np.int64)
    assert t.size==70*512*8 and max(abs(t))<=2**28
    m=solver()
    chk=C.CDLL('./prices.so').verify
    chk.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_void_p,C.c_void_p]
    chk.restype=C.c_int64
    lines=Path(src).read_bytes()
    raw=np.frombuffer(lines,'u1').reshape(-1,41)
    assert np.all(raw[:,0]==85) and np.all(raw[:,-1]==10)
    data=raw[:,1:-1]
    assert data.min()>=63 and data.max()<=126
    bits=np.unpackbits((data-63)[:,:,None],axis=2)[:,:,2:].reshape(len(raw),-1)
    assert not np.any(bits[:,231:])
    G=np.zeros((len(raw),22,22),'u1')
    G[:,*np.tril_indices(22,-1)]=bits[:,:231]
    M=np.ascontiguousarray((G+G.transpose(0,2,1))[:,*np.triu_indices(22,1)])
    good=hit=0; residue=bytearray();low=Q(1000)
    for k,row in enumerate(M):
        F=np.zeros(36*22+354)
        z=m.mix(row.ctypes.data,F.ctypes.data,*rounds,p,44)
        if z>0:hit+=1
        if z>0 and np.all(np.isfinite(F)) and np.max(np.abs(F))<16:
            factors=np.rint(F[:792]*32768).clip(-32767,32767).astype(np.int16)
            price=np.rint(F[792:]*(1<<30)).astype(np.int64)
            if min(price[-3:])>=0:
                v=Q(chk(row.ctypes.data,t.ctypes.data,512,70,factors.ctypes.data,price.ctypes.data),1<<42)
                if v>LIMIT:
                    good+=1;low=min(low,v);continue
        residue.extend(lines[k*41:(k+1)*41])
    assert len(residue)==41*(len(M)-good)
    Path(dst).write_bytes(residue)
    print('tested',len(M),'sampled hits',hit,'proved',good,'remaining',len(M)-good,'least checked energy',low,'seconds',round(time.monotonic()-tic,2),flush=True)
if __name__=='__main__':
    if sys.argv[1]=='build':build()
    elif len(sys.argv)>3:run(*sys.argv[1:3],tuple(map(int,sys.argv[3:6])),float(sys.argv[6]))
    else:run(*sys.argv[1:3])
