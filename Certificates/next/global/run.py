from gridtest import *
from fractions import Fraction as Q
import hashlib
if not __debug__:raise RuntimeError('Assertions required')
U=Q('185.28753615')
def constants():
    tab=np.fromfile('basis.bin',dtype=np.int64); idx=np.fromfile('index.bin',dtype=np.int32); q=np.fromfile('poly.bin',dtype=np.int64)
    assert tab.size==49*640*10 and np.max(np.abs(tab))<=2**28
    assert idx.size==2001*49 and q.size%640==0 and np.max(np.abs(q))<1<<45
    chk=C.CDLL('./proof.so').verify
    chk.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int,C.c_int]
    chk.restype=C.c_int64
    def verify(row,F,wt):
        if not (np.all(np.isfinite(F)) and np.max(np.abs(F))<16):return -1
        factors=np.rint(F[:792]*32768).clip(-32767,32767).astype(np.int16)
        price=np.rint(F[792:]*(1<<30)).astype(np.int64)
        if min(price[-3:])<0:return -1
        return chk(row.ctypes.data,tab.ctypes.data,640,49,factors.ctypes.data,price.ctypes.data,idx.ctypes.data,q.ctypes.data,q.size//640,wt)
    return verify
def trial():
    rng=solver(7,40);verify=constants(); src=mesh()
    start=time.time()
    for i in sample(400)[:50]:
        x=np.load('runs/%05d.npy'%i)
        z=rng.mix(src[i].ctypes.data,x.ctypes.data,0,200,440,.24,0,p.ctypes.data,B,3,.004)
        v=verify(src[i],x,3)
        print(i,round(z,6),round(v/2**42-float(U),6),flush=True)
def main(part,total,weight):
    rng=solver(7,40);verify=constants()
    raw=D/'weak-open.g6'
    assert hashlib.sha256(raw.read_bytes()).hexdigest()=='d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9'
    src=mesh(); start=time.time()
    target=int(U*(1<<42))
    with open(f'runs/{weight}-part{part:02}.bin','wb') as f:
        for i in range(part,len(src),total):
            x=np.zeros(1146)
            z=rng.mix(src[i].ctypes.data,x.ctypes.data,310,650,840,.24,44,p.ctypes.data,B,weight,.0037)
            v=verify(src[i],x,weight)
            print(i, 'Y' if v>target else 'N',v,round(z,6), round(time.time()-start,2),flush=True)
            f.write(x.tobytes())
if __name__=='__main__':
    if len(sys.argv)==1:trial()
    else:main(*map(int,sys.argv[1:]))
