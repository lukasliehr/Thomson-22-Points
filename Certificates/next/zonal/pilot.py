import os,sys
from pathlib import Path
sys.path.insert(0,str(Path('../cells').resolve()))
from cuts import *
def solver():
    m=C.CDLL('./wide.so')
    m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double,mask,mask,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int]
    def solve(row,x,wt,Y,N,cuts,strong,b,c,a=0,seed=-1,stop=.0035):
        stats=np.zeros(60);g=np.zeros((231,3))
        z=m.mix(row.ctypes.data,x.ctypes.data,a,b,c,.24,seed,p.ctypes.data,B,wt,stop,Y,N,stats.ctypes.data,g.ctypes.data,cuts.ctypes.data,int(strong))
        return z,stats,g
    return solve
def trial():
    src=mesh();sol=solver();u=inputs();t=time.time()
    pool=sorted(set(map(int,Path('left.txt').read_text().split()))-{10157,11323})
    ids=[10157,11323]+list(np.random.default_rng(625).permutation(pool)[:30])
    for i in ids[int(sys.argv[1])::int(sys.argv[2])]:
        row=src[i];v=u[i];cc=cuts0()
        start=time.process_time()
        x=np.r_[v[:792],np.random.default_rng(50).normal(0,.002,22*21),v[792:]]
        z,s,g=sol(row,x,0,0,0,cc,False,1500,2400,480,stop=.007)
        np.save('wide/%05d.npy'%i,x)
        print(i,round(z,6),round(s.sum(),3),list(map(lambda t: float(round(t,6)),(x[792:1254].reshape(7,66)**2).sum(1))),round(time.process_time()-start,2),round(time.time()-t,2),flush=True)
if __name__=='__main__':trial()
