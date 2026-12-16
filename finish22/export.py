"""Pack only numerical proposals. The independent checker rebuilds every block."""
from model import *
import lzma
from transport import encode
from export_util import factor

def pack():
    d=int(os.environ['D']);bits=int(os.getenv("BITS","32"))
    name=os.environ['TAG']
    model=Sharp(d,10);model.build()
    raw=None if os.getenv("REFINE") else np.load(name+".pol.npy")
    if os.getenv('REFINE'):
        import polish
        from core import NT
        f=model.numerical()
        z=np.load(name+'.npy')
        raw=polish.improve(f,NT(f),z,int(os.getenv('REFINE','2')),float(os.getenv('RIDGE','1e-14')))
    assert len(raw)==len(model.entry)
    fac=[factor(raw[ix:ix+n*(n+1)//2],n,bits)for n,ix,kind,loc in model.blocks]
    data=dict(row=264,weak=sorted(W),cuts=sorted([*e,*box]for e,box in CUTS.items()),D=d,
              profile='spokes',bits=bits,factors=fac)
    dst=Path(name+'.qx')
    dst.write_bytes(lzma.compress(encode(data),preset=2))
    print('Packed',dst,d,bits,dst.stat().st_size)
if __name__=='__main__':pack()
