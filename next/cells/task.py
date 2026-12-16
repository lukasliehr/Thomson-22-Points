from verify import *
import struct,itertools
sys.path.insert(0,str(Path('../global').resolve()))
from root import mesh,p,B
mask=C.c_uint64
def solver():
    m=C.CDLL('./active.so')
    m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double,mask,mask,C.c_void_p]
    def solve(row,x,wt,Y,N,b,c,a=0,seed=-1,stop=.0035):
        stats=np.zeros(60)
        z=m.mix(row.ctypes.data,x.ctypes.data,a,b,c,.24,seed,p.ctypes.data,B,wt,stop,Y,N,stats.ctypes.data)
        return z,stats
    return solve
def masks():
 m=C.CDLL('./smartcheck.so')
 m.masks.argtypes=[C.c_void_p,mask,mask,C.c_void_p];m.masks.restype=C.c_int
 def call(row,Y,N):
    o=np.zeros(2,dtype='u8')
    good=m.masks(row.ctypes.data,Y,N,o.ctypes.data)
    return bool(good),int(o[0]),int(o[1])
 return call
def inputs():
    u={}
    for file in sorted(Path('../charts/runs').glob('*.miss')):
        buf=file.read_bytes(); stride=4+1888*8
        for k in range(0,len(buf)-stride+1,stride):
            i,=struct.unpack_from('<I',buf,k)
            u[i]=np.frombuffer(buf[k+4:k+stride],'<f8').copy()
    return u
def main():
 t=time.time();src=mesh();sol=solver();ver=Verifier()
 u=inputs()
 for i in [10157,11323]:
    u[i]=np.load(f'../charts/tr1w0-{i}.npy')
 for i in ([10157,11323]+sorted(u)[:40])[int(sys.argv[1])::int(sys.argv[2])]:
    row=src[i];x=u[i].copy()
    z,s=sol(row,x,0,0,0,360,950)
    v=ver.check(row,pack(x));m=int(np.argmax(np.minimum(s,.8-s)))
    y=x.copy();r=x.copy()
    p1,_=sol(row,y,0,1<<m,0,80,265);p2,_=sol(row,r,0,0,1<<m,80,265)
    c1=ver.check(row,pack(y),0,1<<m,0);c2=ver.check(row,pack(r),0,0,1<<m)
    print(i,round(z,5),round(float(v-U),5),round(s.sum(),3),m,round(s[m],3),round(p1,5),round(p2,5),round(float(c1-U),5),round(float(c2-U),5),round(time.time()-t,3),flush=True)
if __name__=='__main__':main()
