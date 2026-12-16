"""Lossless representation used only for transporting the three forests."""
import struct,lzma,sys,io,hashlib
from pathlib import Path
import numpy as np
if not __debug__:raise RuntimeError('Assertions required')
files=['witness.xz','witness2.xz','slices.xz']
def records(b,load):
    f=io.BytesIO(b)
    def take(n):
        v=f.read(n);assert len(v)==n;return v
    def visit():
        tag=take(1);t=tag[0]
        if t==254:return tag
        if t in (252,255):return tag+take(1)+load(t,take)
        assert t<60 or t==253
        if t==253:tag+=take(2)
        return tag+visit()+visit()
    return b''.join(a+visit() for a in iter(lambda:f.read(2),b''))
def encode(data):
    vectors=[]
    def save(t,take):
        if t==252:return take(1584+8768)
        f=np.frombuffer(take(1584),'<i2')
        p=np.frombuffer(take(4384),'<i4')
        vectors.append(np.r_[f,p])
        return b''
    recipe=records(data,save)
    A=np.array(vectors,dtype=np.int32)
    A[1:]=A[1:]-A[:-1]
    B=((A<<1)^(A>>31)).astype('<u4')
    b=B.view('u1').reshape(len(B),-1,4).transpose(2,1,0).copy().tobytes()
    return struct.pack('<II',len(recipe),len(B))+recipe+b
def decode(file):
    n,m=struct.unpack('<II',file.read(8))
    assert 0<n<10**7 and 0<m<10000
    recipe=file.read(n)
    B=np.frombuffer(file.read(m*1888*4),'u1').reshape(4,1888,m).transpose(2,1,0).copy().view('<u4').reshape(m,1888)
    A=((B>>1)^(-(B&1))).view('<i4')
    A=np.cumsum(A,axis=0,dtype='<i4')
    rows=iter(A)
    def read(t,take):
        if t==252:return take(1584+8768)
        a=next(rows)
        assert a[:792].min()>=-32768 and a[:792].max()<32768
        return a[:792].astype('<i2').tobytes()+a[792:].astype('<i4').tobytes()
    v=records(recipe,read)
    assert next(rows,None) is None
    return v
if __name__=='__main__':
    pack='--pack' in sys.argv
    if pack:
        with lzma.open('small.xz','wb',preset=3) as f:
            for name in files:f.write(encode(lzma.decompress(Path(name).read_bytes())))
    with lzma.open('small.xz') as f:
        for name in files:
            blob=lzma.compress(decode(f),preset=3)
            key=hashlib.sha256(blob).hexdigest()
            if pack:assert Path(name).read_bytes()==blob
            else:
                log=Path(dict(zip(files,['direct.log','deep.log','slices.log']))[name]).read_text()
                assert key+' '+name in log
                Path(name).write_bytes(blob)
            print('PASS lossless unpacking',key,name,flush=True)
        assert not f.read(1)
