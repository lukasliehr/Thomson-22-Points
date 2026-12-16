from pathlib import Path
from fractions import Fraction as Q
import ctypes as C,time,numpy as np,sys
if not __debug__:raise RuntimeError('Assertions required')
U=Q('185.28753615')
def pack(x):
 assert x.shape==(1888,) and np.all(np.isfinite(x)) and np.max(np.abs(x))<4
 factors=np.rint(x[:792]*32768).clip(-32767,32767).astype('<i2')
 prices=np.rint(x[792:]*(1<<30)).astype('<i8')
 return factors,prices
class Verifier:
 def __init__(self):
    data=dict(np.load('regions.npz'))
    def tab(k,shape,bit=28,dt=np.int64):
        y=data[k]
        assert y.shape==shape and y.dtype==dt and y.flags.c_contiguous
        assert np.min(y)>=-(1<<bit) and np.max(y)<=1<<bit
        return y
    num=data['aux'].size//640
    self.tables=[tab('angle',(1376,216,12)),tab('ranges',(1376,12,2)),tab('edge',(156,12)),int(data['pi']),tab('outer',(49*640*10,)),tab('ix',(2001*49,),16,np.int32),tab('aux',(num*640,),38),tab('edgep',(2001,156),38),tab('norms',(45*640*2,))]
    assert np.min(data['ix'])>=0 and np.max(data['ix'])<num and np.min(data['norms'])>=0
    assert np.max(abs(data['edge']))<=2**27
    self.args=[a.ctypes.data if hasattr(a,'ctypes') else a for a in self.tables]
    p=C.c_void_p
    self.lib=C.CDLL('./check.so').verify
    self.lib.argtypes=[p,p,p,C.c_int64,p,p,p,p,p,C.c_int,p,p,p,C.c_int64]
    self.lib.restype=C.c_int64
 def check(self,row,cert,wt=0,tol=1<<35):
    assert wt==0
    assert row.shape==(231,) and row.dtype==np.uint8 and row.flags.c_contiguous
    f,p=cert
    assert f.shape==(792,) and f.dtype==np.int16 and f.flags.c_contiguous
    assert p.shape==(1096,) and p.dtype==np.int64 and p.flags.c_contiguous
    return Q(self.lib(*self.args,wt,row.ctypes.data,f.ctypes.data,p.ctypes.data,tol),1<<42)
if __name__=='__main__':
    from chart import mesh
    V=Verifier();src=mesh()
    for w in [0,1,3]:
        t=time.time();done=n=0
        for f in sorted(Path('.').glob('tr1w%d-*.npy'%w)):
            i=int(f.stem.split('-')[-1])
            q=V.check(src[i],pack(np.load(f)),w)
            print(i,round(float(q-U),6),flush=True)
            n+=1;done+=q>U
        print('wt',w,done,n,time.time()-t,flush=True)
