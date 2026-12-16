"""Lossless transport for lists of small integral Gram factors, independent of validation."""
import json,io,struct,lzma,hashlib,sys,os
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
HERE=Path(__file__).parent.resolve()
def canonical(w):
    return json.dumps(w,sort_keys=True,separators=(',',':')).encode()
def encode(w):
    meta=dict(w)
    blocks=meta.pop('factors')
    dims=[];a=[]
    for b in blocks:
        if not b:dims.append((0,0));continue
        n=len(b);m=len(b[0]);assert all(len(r)==m for r in b)
        dims.append((n,m))
        a.extend(z for r in b for z in r)
    x=np.array(a,dtype='<i8')
    y=x[x!=0]
    z=((y<<1)^(y>>63)).view('<u8')
    planes=z.view('u1').reshape(-1,8).T
    h=json.dumps(meta,separators=(',',':')).encode()
    return b'T22Q'+hashlib.sha256(canonical(w)).digest()+struct.pack('<II',len(h),len(dims))+h+np.asarray(dims,'<u2').tobytes()+np.packbits(x!=0).tobytes()+planes.tobytes()
def decode(raw):
    f=io.BytesIO(raw)
    def take(n):
        b=f.read(n);assert len(b)==n
        return b
    assert take(4)==b'T22Q';digest=take(32)
    l,k=struct.unpack('<II',take(8));assert l<10**6 and k<100000
    w=json.loads(take(l))
    shapes=np.frombuffer(take(4*k),'<u2').astype('i8').reshape(-1,2)
    n=int(shapes[:,0]@shapes[:,1]);assert 0<n<10**7
    mask=np.unpackbits(np.frombuffer(take((n+7)//8),'u1'))[:n].astype(bool)
    m=int(mask.sum())
    z=np.frombuffer(take(8*m),'u1').reshape(8,m).T.copy().view('<u8').ravel()
    assert not f.read(1)
    x=np.zeros(n,'<i8');x[mask]=((z>>1)^(-(z&1))).view('<i8')
    F=[];offset=0
    for a,b in shapes:
        F.append(x[offset:offset+a*b].reshape(a,b).tolist())
        offset+=a*b
    w['factors']=F
    assert hashlib.sha256(canonical(w)).digest()==digest
    return w
def pack(item):
    path,dest=item
    B=json.loads(lzma.decompress(path.read_bytes()))
    data=lzma.compress(encode(B),preset=2)
    assert B==decode(lzma.decompress(data))
    (dest/path.with_suffix('.qx').name).write_bytes(data)
    return path.stat().st_size,len(data)
def unpack(item):
    src,dest=item
    w=decode(lzma.decompress(src.read_bytes()))
    assert int(src.stem)==w['row']
    (dest/src.with_suffix('.xz').name).write_bytes(lzma.compress(canonical(w),preset=0))
    return src.stat().st_size,len(canonical(w))
def batch(source,dest,jobs,restore):
    import multiprocessing as mp
    dest.mkdir(parents=True,exist_ok=True)
    names=sorted(source.glob('*.qx' if restore else '*.xz'))
    assert names
    with mp.get_context('fork').Pool(jobs) as pool:
        x=pool.map(unpack if restore else pack,[(p,dest) for p in names])
    print('PASS lossless transport',len(x),'from',sum(a for a,b in x),'to',sum(b for a,b in x),flush=True)
if __name__=='__main__':
    batch(Path(sys.argv[1]),Path(sys.argv[2]),int(os.getenv('JOBS',4)),'--unpack' in sys.argv)
