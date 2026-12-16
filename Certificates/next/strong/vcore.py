import ctypes as C
import numpy as np
from angles import tables
from table import table
from fractions import Fraction as Q
import itertools,sys
if not __debug__: raise RuntimeError("Enable assertions")
if sys.byteorder!='little': raise RuntimeError("Use a little-endian host")
D=7; DEPTH=6; S=2**DEPTH
a,b,h,x,y=map(Q,['.475','.795','.470','.115','.435'])
domains=[(a,b),(-1,x)]+[(2*j*a*a/(1+(j-1)*b)-1,y if j==1 else h) for j in range(1,8)]
P=list(itertools.combinations(range(22),2))
U=Q(18528753615,10**8)
def reconstruct(row):
 assert len(row)==40 and row[0]==85
 bits=''.join(format(t-63,'06b') for t in row[1:])
 assert len(bits)==234 and bits[231:]=='000'
 G=[0]*22
 for (j,i),t in zip(((j,i) for i in range(22) for j in range(i)),bits):
    if t=='1': G[i]|=1<<j;G[j]|=1<<i
 z=np.array([0 if (G[i]>>j)&1 else 1+(G[i]&G[j]).bit_count() for i,j in P],dtype='uint8')
 assert min(z)>=0 and max(z)<len(domains)
 eids=np.flatnonzero(z==0)
 assert len(eids)==60
 off={p:i for i,p in enumerate(P)}
 faces=[]
 for v in itertools.combinations(range(22),3):
  es=[off[x] for x in reversed(list(itertools.combinations(v,2)))]
  if np.max(z[es])==0:
   faces.append([(i,int(eids.searchsorted(e)),e) for i,e in zip(v,es)])
 ff=np.array(faces,np.int32)
 assert ff.shape==(40,3,3) and np.all(np.bincount(ff[:,:,1].ravel())==2)
 cuts=np.tile(np.array([0,S],dtype=np.uint8),(231,1));cuts[z==0,1]=8
 return z,ff,cuts
ranks=[0,19,33,42,49,54,58,61]
NF=ranks[-1]*22
NBYTES=NF*2+(22+60*3)*4
class Verifier:
 def __init__(self,path):
    self.lib=lib=C.CDLL(path)
    lib.verify_bound.restype=C.c_int64
    p=C.c_void_p
    lib.verify_bound.argtypes=[p,p,p,C.c_int64,p,C.c_int,C.c_int,p,p,p,C.c_char_p,C.c_char_p,C.c_int64,C.c_char_p]
    a,b,self.pi=tables()
    self.angle,self.contact=a,b
    r=np.empty((8,8,8,3,2),np.int64)
    for k in range(3):
        q=np.transpose(a,[(i-k)%3 for i in range(3)])
        for v,f in enumerate((np.min,np.max)):
            r[:,:,:,k,v]=f(q.reshape(8,6,8,6,8,6),axis=(1,3,5))
    self.r=r
    self.tab,self.rows=table(D,DEPTH,domains)
 def check(self,z,ff,cuts,b,tol=200000000000):
    assert len(b)==NBYTES and cuts.shape==(231,2) and cuts.dtype==np.uint8 and cuts.flags.c_contiguous
    return self.lib.verify_bound(self.angle.ctypes.data,self.r.ctypes.data,self.contact.ctypes.data,self.pi,
               self.tab,self.rows,len(domains),z.ctypes.data,ff.ctypes.data,cuts.ctypes.data,b,b[2*NF:],tol,bytes(ranks))
