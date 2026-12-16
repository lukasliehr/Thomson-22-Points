"""Generate Delaunay and star link certificates for unresolved meshes."""
import time,sys,json,struct
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check import *
def solver(k):
    m=C.CDLL('./flex%d.so'%k)
    m.mix.restype=C.c_double
    m.mix.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int,C.c_void_p,C.c_double,C.c_double,C.c_double]
    data=json.loads(source(GLOBAL/'poly.json'))
    poly=np.zeros((2000,16))
    for j,c in data['table'].items():poly[int(j),:len(c)]=list(map(Q,c))
    B=float(Q(data['base']))
    def solve(row,x,a,b,c,seed,wt,stop):
        return m.mix(row.ctypes.data,x.ctypes.data,a,b,c,.24,seed,poly.ctypes.data,B,wt,stop)
    return solve
def pack(x):
    assert x.shape==(NF+NP+EXTRA+1,) and np.all(np.isfinite(x))
    f=np.rint(x[:NF]*32768).clip(-32767,32767).astype(np.int16)
    p=np.rint(x[NF:-1]*(1<<30)).astype(np.int64)
    w=round(x[-1]*256)
    return f,p,w
def raw(data='angle/runs'):
    d={}
    for k in range(8):
        p=Path(data)/f'{k}.miss'
        if not p.exists():continue
        row=np.dtype([('i','<u4'),('x','<f8',(NF+NP,))])
        x=np.fromfile(p,dtype=row,count=p.stat().st_size//row.itemsize)
        for t in x:d[int(t['i'])]=t['x']
    return d
def quick():
    if Path('search-cache.npz').exists():return Verifier(np.load('search-cache.npz'))
    data=dict(np.load('angle/wtdata.npz'))
    data['contact']=data['edge']
    return Verifier(data)
def run(rows,d,steps=760,wt0=3.,verify_refine=230,path=None):
    G=load_graphs()[1];V=quick()
    m1=solver(11)
    m2=solver(17)
    tic=time.monotonic()
    out=open(path,'wb') if path is not None else None
    for i in rows:
        x=np.zeros(NF+NP+EXTRA+1)
        x[:NF+NP]=d[i]; x[-1]=3
        v0=V.check(G[i],*pack(x))
        p=m1(G[i],x,0,steps//4,steps,-1,wt0,.018) if v0<=U else float(v0-U)
        f,q,w=pack(x);v=V.check(G[i],f,q,w)
        z=None
        if verify_refine and v<=U and v>U-Q(24,1000):
            z=m2(G[i],x,0,10,verify_refine,-2,x[-1],.008)
            f,q,w=pack(x);v=V.check(G[i],f,q,w)
        if v>U and out is not None:
            out.write(struct.pack('<IH',i,w)+f.tobytes()+q.tobytes())
        print(i, 'Y' if v>U else 'N',round(float(v-U),8),round(float(v0-U),8),round(p,6),'-' if z is None else round(z,6), round(w/256,3),round(x[-61:-1].max(),5),round(time.monotonic()-tic,2),flush=True)
    if out is not None:out.close()
if __name__=='__main__':
    d=raw()
    if sys.argv[1]=='bench':
        n,steps,weight,refine=map(int,sys.argv[2:6]);chosen=np.random.default_rng(42).permutation(sorted(d))[:n]
        run(chosen,d,steps=steps,wt0=weight,verify_refine=refine)
    else:
        path=sys.argv[1]
        ids=list(map(int,Path(path).read_text().split()))
        run(ids,d,steps=int(sys.argv[2]),verify_refine=int(sys.argv[3]),path=path+'.ok')
