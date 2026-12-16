"""One certified comparison for the entire weak case of a mesh."""
from chart import *
from verify import Verifier,U,pack
import struct
def row(i):
    x=np.zeros(1888)
    x[:1146]=np.fromfile(f'../global/runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
    return x
def run(a,n):
    if not __debug__:raise RuntimeError('Assertions required')
    source=mesh()
    check=Verifier()
    ids=list(map(int,Path('../global/indices.txt').read_text().split()))[a::n]
    start=time.monotonic(); cpu=time.process_time()
    with open(f'runs/{a}.hit','wb') as hits,open(f'runs/{a}.miss','wb') as misses:
        for i in ids:
            raw=source[i];x=row(i)
            z=kernel(9)(raw,x,110,550,850,0,0,.04)
            b=kernel(17)(raw,x,0,45,250,-1,0,.008)
            r=check.check(raw,pack(x),0)
            if r<=U and r>U-1/80:
                kernel(17)(raw,x,0,95,680,-1,0,.008)
                r=check.check(raw,pack(x),0)
            if r>U:
                F,q=pack(x);hits.write(struct.pack('<IB',i,0)+F.tobytes()+q.tobytes())
                out='Y'
            else:
                misses.write(struct.pack('<I',i)+x.tobytes())
                out='N'
            print(i,out,round(float(r-U),8),round(z,6),round(b,6),round(time.monotonic()-start,2),round(time.process_time()-cpu,2),flush=True)
if __name__=='__main__':run(*map(int,sys.argv[1:]))
