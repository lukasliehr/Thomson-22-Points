"""Rational verification of the face-angle comparison on weak families."""
import ctypes as C
from fractions import Fraction as Q
import hashlib, json, lzma, os, struct, sys
from pathlib import Path
import numpy as np
from domains import tables, edge_prices

if not __debug__:
    raise RuntimeError("Enable assertions")
U=Q(18528753615,100000000)
NF,NP,EXTRA=792,676,180
GLOBAL=Path('../global')
INPUT=Path('../../families/weak-open.g6')
DIGEST={
    'poly.json':'e039cf266f8bc713c1d842fd34d32a56c6ed41af66e6943182451741d0215510',
    'basis.bin':'994ee54919cf34ef9d823e8a05c3c7a20879a396490597ad0494813d6dc5f532',
    'index.bin':'1a60abd8e744c97621bd362e1f775ab72de7c7e7dcbcddf7630e4a45223e45ba',
    'poly.bin':'6e8a17a38f4ae9d6ced0e1af6c53c7a4a2d1585f143305911c4baffa9b1afaae',
    'indices.txt':'df0f3bc744cbd475096f0d9415f1994f1cfc5b1979265ec48c4999939b53a463',
    'weak-open.g6':'d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9',
}
def source(f):
    b=f.read_bytes()
    assert hashlib.sha256(b).hexdigest()==DIGEST[f.name],f
    return b

def load_graphs():
    raw=source(INPUT)
    lines=np.frombuffer(raw,'u1').reshape(16060,41)
    assert np.all(lines[:,0]==85) and np.all(lines[:,-1]==10)
    data=lines[:,1:-1]
    assert data.min()>=63 and data.max()<=126
    bits=np.unpackbits((data-63)[:,:,None],axis=2)[:,:,2:].reshape(len(lines),-1)
    assert not np.any(bits[:,231:])
    G=np.zeros((len(lines),22,22),'u1')
    G[:,*np.tril_indices(22,-1)]=bits[:,:231]
    M=np.ascontiguousarray((G+G.transpose(0,2,1))[:,*np.triu_indices(22,1)])
    ids=list(map(int,source(GLOBAL/'indices.txt').split()))
    assert ids==sorted(set(ids)) and len(ids)==5726 and ids[0]>=0 and ids[-1]<len(lines)
    return ids,M

def degree_five():
    from flint import arb,ctx
    ctx.prec=160
    a,b,r,s=map(Q,('.475','.795','.515','.626'))
    def cv(z):return arb(z.numerator)/z.denominator
    def theta(t,u,v):
        c=cv(t-u*v)/cv((1-u*u)*(1-v*v)).sqrt()
        assert c>-1 and c<1
        return c.acos()
    for u in (r,b):
        for v in (r,b):
            assert theta(b,u,v)+2*theta(a,r,s)+2*theta(a,s,s)>2*arb.pi()
    assert 5*theta(a,s,s)>2*arb.pi()
    print("PASS at most three quadrilaterals at contact degree five")

def build(folder):
    degree_five()
    ag,rg,pair,pi=tables()
    out=np.frombuffer(source(folder/'basis.bin'),'<i8')
    ix=np.frombuffer(source(folder/'index.bin'),'<i4')
    adj=np.frombuffer(source(folder/'poly.bin'),'<i8')
    ep=edge_prices(json.loads(source(folder/'poly.json')))
    return dict(angle=ag,ranges=rg,contact=pair,pi=pi,outer=out,ix=ix,aux=adj,edgep=ep)

class Verifier:
    def __init__(self,data):
        def tab(k,shape):
            y=data[k]
            assert y.shape==shape and y.dtype==np.int64 and y.flags.c_contiguous
            assert np.max(abs(y))<=1<<28
            return y
        self.tables=(tab('angle',(1376,216,3)),tab('ranges',(1376,3,2)),tab('contact',(156,12)))
        T=[data[k] for k in ('outer','ix','aux','edgep')]
        assert all(x.flags.c_contiguous for x in T)
        assert T[0].size==49*640*10 and T[0].dtype==np.int64 and np.max(abs(T[0]))<=2**28
        assert T[1].size==2001*49 and T[1].dtype==np.int32 and np.min(T[1])>=0
        assert T[2].size%640==0 and T[2].dtype==np.int64 and np.max(T[1])<T[2].size//640 and np.max(abs(T[2]))<=2**38
        assert T[3].shape==(2001,156) and T[3].dtype==np.int64 and np.max(abs(T[3]))<=2**38
        self.extra=T
        self.args=tuple(a.ctypes.data for a in self.tables)+(int(data['pi']),)+tuple(q.ctypes.data for q in T)
        p=C.c_void_p
        self.lib=C.CDLL('./certify.so').verify
        self.lib.argtypes=[p,p,p,C.c_int64,p,p,p,p,C.c_int,p,p,p,C.c_int64]
        self.lib.restype=C.c_int64
    def check(self,row,f,p,wt,tol=1<<35):
        assert row.shape==(231,) and row.dtype==np.uint8 and row.flags.c_contiguous
        assert f.shape==(NF,) and f.dtype==np.int16 and f.flags.c_contiguous
        assert p.shape==(NP+EXTRA,) and p.dtype==np.int64 and p.flags.c_contiguous
        assert 0<=wt<=1536
        return Q(self.lib(*self.args,wt,row.ctypes.data,f.ctypes.data,p.ctypes.data,tol),1<<42)

def proofs(path):
    with lzma.open(path,'rb') as s:
        while hdr:=s.read(5):
            i,wt,mode=struct.unpack('<HHB',hdr)
            assert mode in (0,1,2,3)
            f=np.frombuffer(s.read(NF*2),'<i2').copy()
            n=NP+EXTRA*(mode&1)
            p=np.zeros(NP+EXTRA,np.int64)
            v=np.frombuffer(s.read(n*(8 if mode&2 else 4)),'<i8' if mode&2 else '<i4')
            assert len(v)==n
            p[:n]=v
            yield i,wt,mode&1,f,p

def evaluate(item):
    i,wt,mode,f,p=item
    return i,mode,verifier.check(graphs[i],f,p,wt)

def results():
    workers=int(os.environ.get("N22_WORKERS","1"))
    assert workers>=1
    if workers==1:
        yield from map(evaluate,proofs('witnesses.xz'))
    else:
        from multiprocessing import get_context
        with get_context('fork').Pool(workers) as pool:
            yield from pool.imap(evaluate,proofs('witnesses.xz'),chunksize=12)

def check(folder):
    global graphs,verifier
    ids,graphs=load_graphs()
    verifier=Verifier(build(folder))
    print("PASS rebuilt tensor tables and matched stationary polynomial digests",flush=True)
    remaining=set(ids)
    initial=set(ids)
    count=[0,0]
    low=None
    for i,extended,b in results():
        assert i in remaining
        assert b>U,(i,b)
        remaining.remove(i)
        if not extended:initial.remove(i)
        count[extended]+=1
        low=b if low is None else min(low,b)
    assert sorted(remaining)==list(map(int,Path('left.txt').read_text().split()))
    if Path("angle/left.txt").is_file():
        assert sorted(initial)==list(map(int,Path("angle/left.txt").read_text().split()))
    assert low>U
    print("PASS input",len(ids),"excluded",sum(count),"first and extended",count,"remaining",len(remaining))
    print("Smallest checked comparison",low,"minimum margin",low-U)
    print("SHA256 left.txt",hashlib.sha256(Path('left.txt').read_bytes()).hexdigest())

if __name__=='__main__':
    check(Path(sys.argv[1]) if len(sys.argv)>1 else GLOBAL)
