from run import *
import functools
mask=C.c_uint64
@functools.lru_cache(None)
def kernel():
    mix=C.CDLL('./del.so').mix
    mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double,mask,mask]
    mix.restype=C.c_double
    tab=np.fromfile('basis.bin',dtype=np.int64); idx=np.fromfile('index.bin',dtype=np.int32); q=np.fromfile('poly.bin',dtype=np.int64)
    assert tab.size==49*640*10 and np.max(np.abs(tab))<=2**28
    assert idx.size==2001*49 and q.size%640==0 and np.max(np.abs(q))<1<<45
    chk=C.CDLL('./dcheck.so').verify
    chk.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int,C.c_int,mask,mask]
    chk.restype=C.c_int64
    def solver(row,x,wt,yes,no,steps=(0,60,130),seed=0):
        z=mix(row.ctypes.data,x.ctypes.data,*steps,.24,seed,p.ctypes.data,B,wt,.0035,yes,no)
        return z
    def verify(row,F,wt,yes,no):
        assert np.all(np.isfinite(F)) and np.max(np.abs(F))<16
        factors=np.rint(F[:792]*32768).clip(-32767,32767).astype(np.int16)
        price=np.rint(F[792:]*(1<<30)).astype(np.int64)
        assert min(price[-4:])>=0
        price[351]=price[351]//256*256
        return chk(row.ctypes.data,tab.ctypes.data,640,49,factors.ctypes.data,price.ctypes.data,idx.ctypes.data,q.ctypes.data,q.size//640,wt,yes,no)
    return solver,verify
def base(i):
    return np.fromfile(f'runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
def trial():
    rng=np.random.default_rng(2026)
    src=mesh();sol,check=kernel()
    t=time.time()
    ids=sample(400)[:int(sys.argv[1])];start=int(sys.argv[2])
    for i in ids[start::int(sys.argv[3])]:
        row=src[i];v,c,d=graph(row)
        z=np.flatnonzero(row)
        eligible=np.flatnonzero(np.minimum(d[ii[z]],d[jj[z]])>4)
        w=float(sys.argv[4])
        x=np.load('runs/%05d.npy'%i)
        if w:xval=sol(row,x,w,0,0,(0,260,490))
        v=check(row,x,int(w),0,0)/2**42-float(U)
        if v>0:continue
        vals=[]
        for k in rng.choice(eligible,6,replace=False):
            y=x.copy(); flag=1<<int(k)
            val=sol(row,y,w,flag,0,(0,100,180))
            test=check(row,y,int(w),flag,0)/2**42-float(U)
            vals.append(test)
        print(i,round(v,5),*np.round(vals,5),sum(u>0 for u in vals),round(time.time()-t,1),flush=True)
if __name__=='__main__':trial()
