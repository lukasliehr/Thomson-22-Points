"""Pack the successful witnesses by original weak-family id."""
import lzma, struct, hashlib, sys
from pathlib import Path
sys.path.insert(0,str(Path(__file__).resolve().parents[1]))
from check import *

def read_file(path,extended):
    n=NP+extended*EXTRA
    fmt='<IH' if extended else '<IB'
    with path.open('rb') as s:
        while header:=s.read(struct.calcsize(fmt)):
            i,wt=struct.unpack(fmt,header)
            if not extended:wt*=256
            f=s.read(2*NF)
            assert len(f)==2*NF
            p=np.frombuffer(s.read(8*n),'<i8')
            assert len(p)==n
            large=int(min(p)<-2**31 or max(p)>=2**31)
            mode=extended+2*large
            yield i,struct.pack('<HHB',i,wt,mode)+f+p.astype('<i8' if large else '<i4').tobytes()

def collect():
    ids,_=load_graphs()
    ids=set(ids)
    proofs={}
    remaining=set()
    for path in sorted(Path('angle/runs').glob('*.ok')):
        ok={}
        for i,z in read_file(path,0):assert i not in ok;ok[i]=z
        assert not proofs.keys()&ok.keys()
        proofs.update(ok)
        for line in path.with_suffix('.log').read_text().splitlines():
            i,flag,*rest=line.split();i=int(i)
            assert flag in ('Y','N') and ((i in ok)==(flag=='Y'))
            if flag=='N':assert i not in remaining;remaining.add(i)
    assert ids==remaining|proofs.keys() and not remaining&proofs.keys()
    print("first",len(proofs),"remaining",len(remaining))
    n=len(proofs)
    addressed=set()
    for path in sorted(Path('second').glob('p*.ok')):
        ok={}
        for i,z in read_file(path,1):assert i not in ok;ok[i]=z
        assert not proofs.keys()&ok.keys()
        proofs.update(ok)
        for line in path.with_suffix('.log').read_text().splitlines():
            i,flag,*rest=line.split();i=int(i)
            assert flag in ('Y','N') and ((i in ok)==(flag=='Y'))
            assert i in remaining and i not in addressed
            addressed.add(i)
    print("extended",len(proofs)-n,"addressed",len(addressed),"of",len(remaining))
    assert proofs.keys()<=ids
    left=sorted(ids-proofs.keys())
    Path('left.txt').write_text(''.join(f'{i}\n' for i in left))
    with lzma.open("witnesses.xz","wb",preset=4) as dst:
        for i in sorted(proofs):dst.write(proofs[i])
    print("total",len(proofs),"remaining",len(left),"bytes",Path('witnesses.xz').stat().st_size)
    print("SHA256 left.txt",hashlib.sha256(Path('left.txt').read_bytes()).hexdigest())

if __name__=='__main__':collect()
