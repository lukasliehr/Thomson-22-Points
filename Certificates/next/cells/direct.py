"""Recheck the pre-order forests with exact prices and closed chord subintervals."""
import ctypes as C,struct,itertools,lzma,sys,hashlib,os,math
from pathlib import Path
import numpy as np
from fractions import Fraction as Q
if not __debug__:raise RuntimeError('Assertions required')
sys.path.insert(0,str(Path('../global').resolve()))
from stored import rows,LIM
from verify import Verifier,U,pack
mask=C.c_uint64
slices='--slices' in sys.argv
if slices:
    src,stream_in,batch=map(Path,('weak.txt','weak.g6','../slices/batch'))
    archive,stream_out,out='slices.xz','after.g6','after.txt'
elif '--deep' in sys.argv:
    src,stream_in,batch=map(Path,('left.txt','open.g6','deeper'))
    archive,stream_out,out='witness2.xz','weak.g6','weak.txt'
else:
    src,stream_in,batch=map(Path,('../charts/left.txt','../charts/open.g6','batch'))
    archive,stream_out,out='witness.xz','open.g6','left.txt'
def make_ranges():
    out=np.zeros((45,67),'i8')
    from math import isqrt
    def chord(x):return isqrt(int((2-2*x)*10**18))
    a,b,l=map(Q,('.475','.795','.334978'))
    for c in range(9):
        for h in range(c+1):
            u=c-h
            lo=Q(-1)
            if c:lo=max(2*u*a*a/(1+(u-1)*b)-1,2*(u*a+h*l)**2/(c*(1+(c-1)*b))-1)
            hi=Q('.115') if u==0 else Q('.435') if u==1 else a
            L=Q(chord(hi),10**9);R=Q(chord(lo)+1,10**9)
            ix=c*(c+1)//2+h
            for j in range(32):
                z=lambda k:64*(2-(L+(R-L)*k/32)**2/2)
                out[ix,j*2]=math.floor(z(j+1))
                out[ix,j*2+1]=math.ceil(z(j))
            out[ix,66]=math.floor(64*(2*c*a*a/(1+(c-1)*b)))
    return out
class Exact(Verifier):
 def __init__(self):
    super().__init__()
    self.rg=make_ranges()
    self.args=self.args+[self.rg.ctypes.data]
    p=C.c_void_p
    self.lib=C.CDLL('./smartcheck.so').verify
    self.lib.argtypes=[p,p,p,C.c_int64,p,p,p,p,p,p,C.c_int,p,p,p,C.c_int64,mask,mask,p,C.c_int]
    self.lib.restype=C.c_int64
 def test(self,row,x,wt,Y,N,cuts,strong,tol=1<<35):
    assert row.shape==(231,) and row.dtype==np.uint8 and row.flags.c_contiguous
    f,p=pack(x)
    assert cuts.shape==(231,2) and cuts.dtype==np.uint8 and cuts.flags.c_contiguous
    return self.lib(*self.args,wt,row.ctypes.data,f.ctypes.data,p.ctypes.data,tol,Y,N,cuts.ctypes.data,int(strong))
def take(f,n):
    b=f.read(n);assert len(b)==n
    return b
def build():
    ids=list(map(int,src.read_text().split()))
    files=sorted(batch.glob('p*.out'))
    if slices:files+=list(Path('../slices/probe').glob('p*.out'))
    control={}
    for file in files:
        for l in file.read_text().splitlines():
            i,ok,*_=l.split(); i=int(i)
            assert i not in control and ok in ('Y','N')
            control[i]=ok=='Y'
    assert sorted(control)==ids
    with lzma.open(archive,'wb',preset=3) as f:
        for i in ids:
            p=batch/f'{i}.bin'
            if slices and not p.is_file():p=Path('../slices/probe')/p.name
            assert control[i]==p.is_file()
            if p.exists():f.write(struct.pack('<H',i)+p.read_bytes())
def valid(row,file):
    c=np.tile(np.array([0,128],dtype='u1'),(231,1))
    info=[0,0,1<<61,0,0]
    def visit(Y,N):
        tag=take(file,1)[0]
        if tag==254:
            h=np.zeros(2,dtype='u8')
            if slices:
                N|=sum(1<<int(i) for i in np.flatnonzero(c[row>0,0]))
            assert (Y&N) or not allow(row.ctypes.data,Y,N,h.ctypes.data)
            info[1]+=1;return
        if tag in (252,255):
            wt=take(file,1)[0];assert wt==0
            f=np.frombuffer(take(file,1584),'<i2').copy()
            p=np.frombuffer(take(file,4384 if tag==255 else 8768),'<i4' if tag==255 else '<i8').astype(np.int64)
            score=V.lib(*V.args,wt,row.ctypes.data,f.ctypes.data,p.ctypes.data,1<<35,Y,N,c.ctypes.data,0)
            assert score>LIM,score
            if score==2**63-1:info[1]+=1
            else:
                info[0]+=1;info[2]=min(info[2],score)
            return
        if tag==253:
            e,k=take(file,2)
            assert e<231 and (row[e]==0 or (slices and 2<=k<=7))
            a,b=map(int,c[e]);assert a<k<b
            info[4]+=1
            c[e,1]=k;visit(Y,N)
            c[e]=[k,b];visit(Y,N)
            c[e]=[a,b];return
        assert tag<60
        bit=1<<tag;assert not ((Y|N)&bit)
        info[3]+=1;visit(Y|bit,N);visit(Y,N|bit)
    visit(0,0)
    assert info[0]+info[1]==info[3]+info[4]+1
    return info
def check():
    global V,allow
    V=Exact()
    m=C.CDLL('./smartcheck.so');allow=m.masks
    allow.argtypes=[C.c_void_p,mask,mask,C.c_void_p];allow.restype=C.c_int
    raw,G=rows()
    ids=list(map(int,src.read_text().split()))
    assert ids==sorted(set(ids))
    assert b''.join(raw[41*i:41*(i+1)] for i in ids)==stream_in.read_bytes()
    remaining=set(ids);info=[]
    with lzma.open(archive,'rb') as f:
        while h:=f.read(2):
            i,=struct.unpack('<H',h);assert i in remaining
            info.append(valid(G[i],f));remaining.remove(i)
    print('PASS input',len(ids),'excluded',len(info),'unresolved',len(remaining))
    print('energy leaves',sum(a[0] for a in info),'infeasible leaves',sum(a[1] for a in info),'minimum energy',Q(min(a[2] for a in info),1<<42))
    print('edge-status splits',sum(a[3] for a in info),'product splits',sum(a[4] for a in info))
    dest=b''.join(raw[41*i:41*(i+1)] for i in sorted(remaining))
    if '--store' in sys.argv:
        Path(stream_out).write_bytes(dest)
        Path(out).write_text(''.join(f'{i}\n' for i in sorted(remaining)))
    assert Path(stream_out).read_bytes()==dest
    assert list(map(int,Path(out).read_text().split()))==sorted(remaining)
    for name in (archive,stream_out,out):
        print(hashlib.sha256(Path(name).read_bytes()).hexdigest(),name)
if __name__=='__main__':
    if '--store' in sys.argv:build()
    check()
