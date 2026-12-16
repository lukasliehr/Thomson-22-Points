"""Write/read compact dyadic factors, independently of numerical convergence."""
from pathlib import Path
from fractions import Fraction as Q
import hashlib,sys,struct,ctypes as C,lzma
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
U=Q('185.28753615')
LIM=int(U*(1<<42))
def check_source(file,key):
    s=Path(file).read_bytes()
    assert hashlib.sha256(s).hexdigest()==key
    return s
def rows():
    raw=check_source('../../families/weak-open.g6','d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9')
    a=np.frombuffer(raw,'u1').reshape(16060,41)
    assert np.all(a[:,0]==85) and np.all(a[:,-1]==10)
    data=a[:,1:-1]
    assert data.min()>=63 and data.max()<=126
    bits=np.unpackbits((data-63)[:,:,None],axis=2)[:,:,2:].reshape(len(a),-1)
    assert not np.any(bits[:,231:])
    G=np.zeros((len(a),22,22),'u1')
    G[:,*np.tril_indices(22,-1)]=bits[:,:231]
    G+=G.transpose(0,2,1).copy()
    D=G.sum(1)
    assert np.all(D.sum(1)==120) and D.min()>=4 and D.max()<=8 and np.all((G@G)[G==1]==2)
    return raw,np.ascontiguousarray(G[:,*np.triu_indices(22,1)])
def build():
    tab=np.fromfile('basis.bin',dtype='<i8'); idx=np.fromfile('index.bin',dtype='<i4'); q=np.fromfile('poly.bin',dtype='<i8')
    assert tab.size==49*640*10 and tab.min()>=-2**28 and tab.max()<=2**28
    assert idx.size==2001*49 and q.size%640==0 and q.min()>-2**45 and q.max()<2**45
    chk=C.CDLL('./proof.so').verify
    chk.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_void_p,C.c_int,C.c_int]
    chk.restype=C.c_int64
    def verify(row,f,p,weight=3):
        assert f.dtype==np.int16 and p.dtype==np.int64 and f.size==792 and p.size==354
        assert row.flags.c_contiguous and f.flags.c_contiguous and p.flags.c_contiguous
        return chk(row.ctypes.data,tab.ctypes.data,640,49,f.ctypes.data,p.ctypes.data,idx.ctypes.data,q.ctypes.data,q.size//640,weight)
    return verify
def excluded():
    ids=list(map(int,Path('indices.txt').read_text().split()))
    assert sorted(set(ids))==ids and ids[0]>=0 and ids[-1]<16060
    return sorted(set(range(16060))-set(ids))
def save():
    files=[np.memmap(f'runs/3-part{t:02}.bin',dtype='<f8',mode='r').reshape(-1,1146) for t in range(12)]
    with lzma.open('witness.xz','wb',preset=3) as f:
        for i in excluded():
            x=files[i%12][i//12]
            F=np.rint(x[:792]*32768).clip(-32767,32767).astype('<i2')
            y=np.rint(x[792:]*(1<<30)).astype(np.int64)
            assert max(abs(y))<2**31
            f.write(F.tobytes()+y.astype('<i4').tobytes())
def audit():
    raw,G=rows()
    check=build()
    low=1<<61
    ids=excluded()
    assert len(ids)==10334
    with lzma.open('witness.xz','rb') as f:
        for i in ids:
            factors=np.frombuffer(f.read(1584),'<i2').copy()
            prices=np.frombuffer(f.read(1416),'<i4').astype(np.int64)
            v=check(G[i],factors,prices)
            assert v>LIM,(i,v)
            low=min(v,low)
        assert not f.read(1)
    rest=set(range(len(G)))-set(ids)
    assert b''.join(raw[41*i:41*(i+1)] for i in sorted(rest))==Path('rest.g6').read_bytes()
    print('PASS 16060 input, 10334 removed, 5726 open. Least lower bound',Q(low,1<<42))
    for f in ('indices.txt','rest.g6','witness.xz'):print(hashlib.sha256(Path(f).read_bytes()).hexdigest(),f)
if __name__=='__main__':
    if '--store' in sys.argv:save()
    audit()
