"""Repack the direct angular witnesses and replay every weak case."""
from pathlib import Path
import numpy as np,ctypes as C,lzma,sys,struct,hashlib,time,os
from verify import Verifier,U
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parents[2]
sys.path.insert(0,str(root/'next/global'))
from stored import rows
LIM=int(U*(1<<42))
def input_ids():
 b=Path('../global/indices.txt').read_bytes()
 assert hashlib.sha256(b).hexdigest()=='df0f3bc744cbd475096f0d9415f1994f1cfc5b1979265ec48c4999939b53a463'
 return list(map(int,b.split()))
def compress():
 data={}
 for j in range(12):
    ids=input_ids()[j::12]
    l=Path(f'runs/{j}.log').read_text().splitlines()
    assert len(l)==len(ids)
    with open(f'runs/{j}.hit','rb') as f:
        for i,s in zip(ids,l,strict=True):
            k,stat,*_=s.split();assert i==int(k) and stat in ('Y','N')
            if stat=='Y':
                t,w=struct.unpack('<IB',f.read(5));assert t==i and w==0
                factors=f.read(1584)
                p=np.frombuffer(f.read(1096*8),'<i8')
                assert len(p)==1096 and np.max(np.abs(p))<2**31
                data[i]=factors+p.astype('<i4').tobytes()
        assert not f.read(1)
 with lzma.open('witness.xz','wb',preset=3) as f:
    for i,z in sorted(data.items()):f.write(struct.pack('<H',i)+z)
 print('Witness bytes',Path('witness.xz').stat().st_size,flush=True)
def apply(row):
 i,z=row
 f=np.frombuffer(z[:1584],'<i2').copy()
 p=np.frombuffer(z[1584:],'<i4').astype(np.int64)
 return i,ver.check(graphs[i],(f,p),0)
def stream():
 with lzma.open('witness.xz','rb') as f:
    while head:=f.read(2):
        i,=struct.unpack('<H',head)
        z=f.read(1584+1096*4)
        assert len(z)==5968
        yield i,z
def replay(record=False):
 global graphs,ver
 raw,graphs=rows()
 ver=Verifier();left=set(input_ids());low=1000
 from multiprocessing import get_context
 with get_context('fork').Pool(int(os.environ.get('JOBS',6))) as pool:
    for i,b in pool.imap(apply,stream(),chunksize=12):
        assert i in left and b>U,(i,b)
        left.remove(i);low=min(low,b)
 b=b''.join(raw[i*41:i*41+41] for i in sorted(left))
 if record:
    Path('open.g6').write_bytes(b)
    Path('left.txt').write_text(''.join(f'{i}\n' for i in sorted(left)))
 assert Path('open.g6').read_bytes()==b and list(map(int,Path('left.txt').read_text().split()))==sorted(left)
 print('PASS 5726 input',5726-len(left),'excluded',len(left),'open','minimum',low)
 for name in ['witness.xz','open.g6','left.txt']:
    print(hashlib.sha256(Path(name).read_bytes()).hexdigest(),name)
if __name__=='__main__':
 if '--store' in sys.argv:compress()
 replay('--store' in sys.argv)
