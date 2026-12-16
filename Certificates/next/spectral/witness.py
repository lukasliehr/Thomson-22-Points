"""One exact integer lower bound for each saved oriented-family certificate."""
from utils import *
from fractions import Fraction as Q
import hashlib,struct,lzma
if not __debug__:raise RuntimeError('Assertions required')
S=792;D=1311;limit=Q('185.287536150')
HEADER=struct.Struct('<HI')
SIZE=HEADER.size+2*S+4*(D+3)
def digest(file,expected):
 b=Path(file).read_bytes()
 key=hashlib.sha256(b).hexdigest()
 assert key==expected,(file,key)
 return b
class Check:
 def __init__(self,src=Path('../global')):
  assert sys.byteorder=='little'
  m=ct.CDLL('./checkt.so');self.chk=m.verify
  self.chk.argtypes=[ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_void_p,ct.c_int,ct.c_int]
  self.chk.restype=ct.c_int64
  self.t=t=np.frombuffer(digest(src/'basis.bin','994ee54919cf34ef9d823e8a05c3c7a20879a396490597ad0494813d6dc5f532'),dtype=np.int64)
  self.idx=idx=np.frombuffer(digest(src/'index.bin','1a60abd8e744c97621bd362e1f775ab72de7c7e7dcbcddf7630e4a45223e45ba'),dtype=np.int32)
  self.q=q=np.frombuffer(digest(src/'poly.bin','6e8a17a38f4ae9d6ced0e1af6c53c7a4a2d1585f143305911c4baffa9b1afaae'),dtype=np.int64)
  assert t.size==49*640*10 and np.max(np.abs(t))<=2**28
  assert idx.size==2001*49 and q.size%640==0 and np.max(np.abs(q))<1<<45
 def apply(self,r,key,record):
  assert len(record)==SIZE
  ident,w=HEADER.unpack_from(record);assert key==ident and 0<=w<=32*(1<<16)
  factors=np.frombuffer(record,dtype='<i2',offset=HEADER.size,count=S)
  price=np.frombuffer(record,dtype='<i4',offset=HEADER.size+2*S,count=D+3).astype(np.int64)
  price[1011:D]*=512
  return self.chk(r.ctypes.data,self.t.ctypes.data,640,49,factors.ctypes.data,price.ctypes.data,self.idx.ctypes.data,self.q.ctypes.data,self.q.size//640,w)
def pack(k,F):
 weight=F[S+D+3]
 if not(0<=weight<=32 and np.all(np.isfinite(F)) and np.max(np.abs(F))<16):return None
 factors=np.rint(F[:S]*32768).clip(-32767,32767).astype('<i2')
 price=np.rint(F[S:S+D+3]*(1<<30)).astype(np.int64)
 price[1011:D]=np.rint(F[S+1011:S+D]*(1<<21)).astype(np.int64)
 if min(price[1011:])<0 or max(abs(price))>=1<<31:return None
 return HEADER.pack(k,round(weight*(1<<16)))+factors.tobytes()+price.astype('<i4').tobytes()
def inputs():
 digest(ROOT/'families/weak-open.g6','d367e47dfd9dc9f08ba18476baf21f608d2b01def741ed24d123edbee12001b9')
 b=digest('../global/indices.txt','df0f3bc744cbd475096f0d9415f1994f1cfc5b1979265ec48c4999939b53a463')
 ans=list(map(int,b.split()))
 assert len(ans)==5726 and sorted(set(ans))==ans
 return ans
def audit(file='proof.xz',out='left.txt',write=False):
 ids=inputs();_,G,M,_=read_graphs(count=ids)
 degree=G.sum(axis=1)
 common=G@G
 assert np.all(M.sum(axis=1)==60) and 4<=degree.min()<=degree.max()<=8
 assert np.all(common[G==1]==2) and common[:,ii,jj].max()<=4
 chk=Check()
 records=lzma.decompress(Path(file).read_bytes())
 assert len(records)%SIZE==0
 cursor=0;left=[];low=1<<61
 for i,r in zip(ids,M,strict=True):
  if cursor==len(records) or HEADER.unpack_from(records,cursor)[0]!=i:
   left.append(i);continue
  value=chk.apply(r,i,records[cursor:cursor+SIZE])
  assert Q(value,1<<42)>limit,(i,value)
  low=min(low,value);cursor+=SIZE
 assert cursor==len(records)
 result=''.join(f'{i}\n' for i in left)
 if write:Path(out).write_text(result)
 assert Path(out).read_text()==result
 print('verified',len(ids)-len(left),'of',len(ids),'open',len(left),'least bound numerator',low,'denominator',1<<42)
 print('residual SHA256',hashlib.sha256(result.encode()).hexdigest())
if __name__=='__main__':audit(*sys.argv[1:3],write='--record' in sys.argv[3:])
