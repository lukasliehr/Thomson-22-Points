"""Generate and verify one labelled Legendre lower bound per triangulation, or mark it unresolved."""
from fractions import Fraction as Q
import ctypes as C
from pathlib import Path
import math,sys,struct,time,itertools,collections,lzma
from table import table
if not __debug__: raise RuntimeError("Enable assertions")
N=22
U=Q(18528753615,10**8)
ps=list(itertools.combinations(range(N),2))
def decode(line):
 assert len(line)==40 and ord(line[0])==85
 bits=''.join(format(ord(x)-63,'06b') for x in line[1:])
 assert len(bits)==234 and bits[231:]=='000'
 G=[set() for i in range(N)]
 for b,(j,i) in zip(bits,((j,i) for i in range(N) for j in range(i))):
    if b=='1': G[i].add(j);G[j].add(i)
 assert sum(map(len,G))==120 and min(map(len,G))>=4
 assert all(len(G[i]&G[j])==2 for i,j in ps if i in G[j])
 return G
def calc(src,par,mode='make',file=None,d=7,depth=5):
 import numpy as np
 n=22
 a,b,h,x,y=[Q(p,1000) for p in par]
 t=[(a,b),(-1,x)]+[(2*j*a*a/(1+(j-1)*b)-1,y if j==1 else h) for j in range(1,8)]
 path='./lib22_%d_stable.so'%d
 m=C.CDLL(path)
 m.minimize.restype=C.c_double
 m.minimize.argtypes=[C.c_void_p,C.c_void_p,C.c_int,C.c_int,C.c_int,C.c_double,C.c_int]
 m.check_bound.restype=C.c_int64
 m.check_bound.argtypes=[C.c_int,C.c_int,C.c_int,C.c_void_p,C.c_void_p,C.c_void_p,C.c_char_p,C.c_void_p]
 tab,rows=table(d,depth,t)
 used=np.array(t,dtype=float)
 r=bytes([12,5,5,3,3,4,4]);assert d==7
 start=time.time()
 left=[]; tests=0;good=collections.Counter()
 if file: f=lzma.open(file,'rb' if mode=='check' else 'wb')
 for k,line in enumerate(Path(src).read_text().splitlines()):
    G=decode(line)
    tags=bytes([0 if j in G[i] else 1+len(G[i]&G[j]) for i,j in ps])
    bounds=used[list(tags)]
    flt=0.
    if mode=='check':
        flag=f.read(1);assert flag in (b'Y',b'N')
        packed=f.read(sum(r)*44) if flag==b'Y' else b''
        if flag==b'Y':assert len(packed)==sum(r)*44
    else:
        F=np.zeros((sum(r),n))
        it=(150,220,450) if mode=='tight' else (95,130,125)
        flt=m.minimize(bounds.ctypes.data,F.ctypes.data,*it,.12,44)
        packed=np.rint(F*32768).clip(-32767,32767).astype('<i2').tobytes()
    if packed:
        bound=Q(m.check_bound(d,rows,len(t),tab,tags,r,packed,None),1<<42)
        ok=bound>U
        if mode=='check':assert ok
    else:ok=False;bound=-999
    tests+=1
    if mode!='check' and file:f.write(b'Y'+packed if ok else b'N')
    if ok:good[sum(len(q)==4 for q in G)]+=1
    else:left.append((k,round(float(bound-U),6),round(flt,6)))
 if mode=='check':assert not f.read(1)
 if file:f.close()
 print(src,par,'checked',tests,'excluded',sum(good.values()),'by number of degree 4',sorted(good.items()),'need more',len(left),left[:12],round(time.time()-start,1),flush=True)
 return left
if __name__=='__main__':
 calc('../maps/'+sys.argv[1]+'.g6',list(map(int,sys.argv[2:7])),sys.argv[7],sys.argv[8] if len(sys.argv)>8 else None)
