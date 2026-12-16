"""Find dyadic lower bounds even on meshes where strict exclusion failed."""
from run import *
import struct,itertools
def one(part,n):
    rng=solver(7,40);trial=constants(); src=mesh()
    ids=list(map(int,Path('../cells/weak.txt').read_text().split()))
    certs=Path('floor');certs.mkdir(exist_ok=True)
    for i in ids[part::n]:
        x=np.fromfile(f'runs/3-part{i%12:02}.bin','d',count=1146,offset=8*1146*(i//12))
        best=-1e30;t=None
        x[1144]=0 # no weak edge count lower bound
        for w in [3,1,6,12,25]:
            if w!=3:
                y=np.zeros(1146)
                z=rng.mix(src[i].ctypes.data,y.ctypes.data,350,800,860,.24,44,p.ctypes.data,B,w,.005)
                y[1144]=0
            else:y=x
            g=trial(src[i],y,w)/2**42
            v=(g+w*float(U))/(w+1)
            if v>best:best=v;t=(y.copy(),w)
            if best>185.261:break
        x,w=t
        F=np.rint(x[:792]*32768).clip(-32767,32767).astype('<i2')
        q=np.rint(x[792:]*(1<<30)).astype('<i8')
        (certs/f'{i}.bin').write_bytes(struct.pack('<HB',i,w)+F.tobytes()+q.tobytes())
        print(i,round(best,9),w,flush=True)
if __name__=='__main__':one(*map(int,sys.argv[1:]))
