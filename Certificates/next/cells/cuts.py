"""Price and verify an exact closed product sub-box, with an optional partial marking."""
from task import *
import math,functools
from fractions import Fraction as Q
def make_ranges():
    out=np.zeros((45,67),'i8')
    from math import isqrt
    def chord(x):return isqrt(int((2-2*x)*10**18))
    a,b,l=map(Q,('.475','.795','.334978'))
    for c in range(9):
        for h in range(c+1):
            u=c-h
            lo=Q(-1)
            if c:lo=max(2*u*a*a/(1+(u-1)*b)-1,2*(u*a+h*l)**2/(c*(1+(c-1)*b))-1)
            hi=Q('.115') if u==0 else Q('.435') if u==1 else a
            L=Q(chord(hi),10**9);R=Q(chord(lo)+1,10**9)
            ix=c*(c+1)//2+h
            for j in range(32):
                z=lambda k:64*(2-(L+(R-L)*k/32)**2/2)
                out[ix,j*2]=math.floor(z(j+1))
                out[ix,j*2+1]=math.ceil(z(j))
            out[ix,66]=math.floor(64*(2*c*a*a/(1+(c-1)*b)))
    return out
class Exact(Verifier):
 def __init__(self):
    super().__init__()
    self.rg=make_ranges()
    self.args=self.args+[self.rg.ctypes.data]
    p=C.c_void_p
    self.lib=C.CDLL('./smartcheck.so').verify
    self.lib.argtypes=[p,p,p,C.c_int64,p,p,p,p,p,p,C.c_int,p,p,p,C.c_int64,mask,mask,p,C.c_int]
    self.lib.restype=C.c_int64
 def test(self,row,x,wt,Y,N,cuts,strong,tol=1<<35):
    assert row.shape==(231,) and row.dtype==np.uint8 and row.flags.c_contiguous
    f,p=pack(x)
    assert cuts.shape==(231,2) and cuts.dtype==np.uint8 and cuts.flags.c_contiguous
    return self.lib(*self.args,wt,row.ctypes.data,f.ctypes.data,p.ctypes.data,tol,Y,N,cuts.ctypes.data,int(strong))
def opt():
    m=C.CDLL('./smart.so');m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double,mask,mask,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int]
    def solve(row,x,wt,Y,N,cuts,strong,b,c,a=0,seed=-1,stop=.0035):
        stats=np.zeros(60);g=np.zeros((231,3))
        z=m.mix(row.ctypes.data,x.ctypes.data,a,b,c,.24,seed,p.ctypes.data,B,wt,stop,Y,N,stats.ctypes.data,g.ctypes.data,cuts.ctypes.data,int(strong))
        return z,stats,g
    return solve
def cuts0():return np.tile(np.array([0,128],'u1'),(231,1))
def trytop():
    src=mesh();sol=opt();V=Exact();u=inputs();t=time.time()
    for i in [10157,11323]:u[i]=np.load(f'../charts/tr1w0-{i}.npy')
    ids=[10157,11323]+sorted(u)[:50]
    for i in ids[int(sys.argv[1])::int(sys.argv[2])]:
        row=src[i];x=u[i].copy();cc=cuts0()
        z,s,g=sol(row,x,0,0,0,cc,False,420,1200,180)
        b0=V.test(row,x,0,0,0,cc,False)/2**42-float(U)
        score=g[:,2]-g[:,1]**2
        e=score.argmax();c=round(64*(1+g[e,1]))
        vals=[]
        for k in (0,1):
            h=x.copy();q=cc.copy();q[e,k]=c
            y,_,_=sol(row,h,0,0,0,q,False,90,200)
            vals+=[round(y,5),round(V.test(row,h,0,0,0,q,False)/2**42-float(U),5)]
        print(i,round(z,5),round(b0,5),int(e),int(c),round(score[e],4),*vals,round(time.time()-t,2),flush=True)
if __name__=='__main__':trytop()
