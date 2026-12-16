from pathlib import Path
import numpy as np,ctypes as C,sys,time
sys.path.insert(0,str(Path('../global').resolve()))
from root import mesh,base,p,B
import functools
@functools.lru_cache(None)
def kernel(k):
 m=C.CDLL(f'./c{k}.so');m.mix.restype=C.c_double
 m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double]
 def solve(row,x,a,b,c,seed,wt,stop,price=.24):
    return m.mix(row.ctypes.data,x.ctypes.data,a,b,c,price,seed,p.ctypes.data,B,wt,stop)
 return solve
def trial():
 n,k,w,a,b,c=map(int,sys.argv[1:7]);price=float(sys.argv[7])
 ids=np.loadtxt('../global/indices.txt',dtype='i')
 src=mesh()
 t=time.time();done=0
 for i in [10157,11323]+list(np.random.default_rng(625).permutation(ids)[:n]):
    x=np.zeros(1888)
    x[:1146]=np.fromfile(f'../global/runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
    z=kernel(k)(src[i],x,a,b,c,0,w,.02,price)
    zz=kernel(17)(src[i],x,0,0,0,-1,w,.02,price)
    done+=zz>.003
    print(i,round(z,6),round(zz,6),np.round(np.linalg.norm(x[1468:1828]),4),round(time.time()-t,3),flush=True)
    np.save(f't{k}w{w}-{i}.npy',x)
 print('passed est',done)
if __name__=='__main__':trial()
