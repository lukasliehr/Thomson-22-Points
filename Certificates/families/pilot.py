"""Numerical proposal experiment on the undischarged meshes (no certification)."""
from pathlib import Path
import numpy as np,ctypes as C,sys
def sample(size):
 raw=np.frombuffer(Path('../finish/remaining.g6').read_bytes(),'u1').reshape(-1,41)
 selected=np.random.default_rng(20261216).choice(len(raw),size=size,replace=False)
 bits=np.unpackbits((raw[selected,1:-1]-63)[:,:,None],axis=2)[:,:,2:].reshape(size,-1)[:,:231]
 g=np.zeros((size,22,22),'i')
 g[:,*np.tril_indices(22,-1)]=bits
 return g+g.transpose(0,2,1)
def kernel():
 m=C.CDLL('../sieve/lib22_7_stable.so')
 m.minimize.restype=C.c_double
 m.minimize.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
 return m
def regions(G):
 a=.475;b=.795;l=.334978
 D=G.sum(1);m=G@G;i,j=np.triu_indices(22,1)
 act=np.minimum(D[:,None],D[None,:])<=4
 lo=np.where(act,a,l)*G
 # each path furnishes a Cauchy lower bound on both endpoint distances
 cg=(lo@G)*2
 c0=lo@G
 low=np.where(G,lo,np.maximum(-1,(c0+c0.T)**2/(2*np.maximum(m,1)*(1+(m-1)*b))-1))
 hi=np.where(G,b,np.where(m==0,.115,np.where(m==1,.435,.475)))
 return np.ascontiguousarray(np.c_[low[i,j],hi[i,j]])
def run(size):
 m=kernel()
 raw=sample(size)
 scores=[]
 for G in raw:
    M=regions(G)
    F=np.zeros((36,22))
    scores.append(m.minimize(M.ctypes.data,F.ctypes.data,90,120,125,.12,44))
 print('Grid-only proposal statistics, no checked exclusions', size, np.percentile(scores,[0,10,25,50,75,90,100]),sum(x>.002 for x in scores))
if __name__=='__main__':run(int(sys.argv[1]))
