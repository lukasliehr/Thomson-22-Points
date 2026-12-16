"""Generate one first-pass proposal for each mesh in an input partition."""
import sys,time,struct
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check import *

def solver(k):
    m=C.CDLL('./wt%d.so'%k)
    m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double]
    data=json.loads(source(GLOBAL/'poly.json'))
    poly=np.zeros((2000,16))
    for j,c in data['table'].items():poly[int(j),:len(c)]=list(map(Q,c))
    B=float(Q(data['base']))
    def solve(row,x,a,b,c,seed,wt,stop):
        return m.mix(row.ctypes.data,x.ctypes.data,a,b,c,.24,seed,poly.ctypes.data,B,wt,stop)
    return solve
def start(i):
    z=np.zeros(NF+NP)
    z[:1146]=np.fromfile(GLOBAL/f'runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
    return z
def pack(x):
    assert x.shape==(NF+NP,) and np.all(np.isfinite(x)) and np.max(np.abs(x))<4
    factors=np.rint(x[:NF]*32768).clip(-32767,32767).astype(np.int16)
    price=np.rint(x[NF:]*(1<<30)).astype(np.int64)
    return factors,price
def main(k,n):
    ids,G=load_graphs()
    V=Verifier(np.load('search-cache.npz'))
    m=solver(11)
    r=solver(17)
    chosen=ids[k::n]
    tic=time.monotonic()
    with open(f'angle/runs/{k}.ok','wb') as yes,open(f'angle/runs/{k}.miss','wb') as no:
        for i in chosen:
            x=start(i)
            p=m(G[i],x,60,510,1080,0,3,.0168)
            f,q=pack(x)
            val=V.check(G[i],f,np.pad(q,(0,EXTRA)),3*256)
            z=None
            if val<=U and val>U-Q(23,1000):
                z=r(G[i],x,0,25,365,-1,3,.0075)
                f,q=pack(x)
                val=V.check(G[i],f,np.pad(q,(0,EXTRA)),3*256)
            if val>U:
                yes.write(struct.pack('<IB',i,3)+f.tobytes()+q.tobytes())
            else:
                no.write(struct.pack('<I',i)+x.tobytes())
            print(i, 'Y' if val>U else 'N',round(float(val-U),8),round(p,6),'-' if z is None else round(z,6),round(time.monotonic()-tic,2),flush=True)
if __name__=='__main__':main(*map(int,sys.argv[1:]))
